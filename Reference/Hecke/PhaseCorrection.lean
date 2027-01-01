import Reference.RowOperations.RowsRealize
import Reference.ExteriorPowers.MomentEstimates
import Reference.AlphabetCircuits.DensePair
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Arithmetic.ConditionalProbabilities
import Reference.SchurTransform.TrimmingCost
import Reference.Encodings.RectCreateRoute
import Reference.Hecke.InitialState
import Reference.Encodings.RectCorner
import Reference.Interactions.ApproximateDesigns
import Reference.SchurTransform.TrimmingCircuit
import Reference.Interactions.PhaseLogCalls
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Reference.Uniformity.LetterEncoding
import Reference.MainResults.TransformDefinitions
import Reference.QueryCircuits.QueryKeyCost
import Reference.QueryCircuits.QueryScanSort
import Reference.SchurTransform.MultisetShuffles

-- Query Segments Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The three-angle Hamiltonians of an actual bisection layer

Disjointness of the *rectangles* is used to commute full time-dependent fields,
which is stronger than commutation of the endpoint transports.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsWire
open Finset Filter Topology TwistSites TwistData TwistSignal SiteConnection MixedConnection
open HilbertConnection Transport QueryCapacity ModeDecomposition Connection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {A B : Finset S} {I J : Finset α}

def phase (J : Finset α) (t : ℝ) (u : α) : ℂ := if u ∈ J then cis (-t) else 1

def weighted (d : S → Bool) (A B : Finset S) (I J : Finset α) (t : ℝ) : Op (Space S α) :=
  ∑ i ∈ I, ∑ j ∈ I, (phase J t i * star (phase J t j)) • (block d A i j * block d B j i)

theorem rotated (d : S → Bool) (hab : Disjoint A B) (I J : Finset α) (t : ℝ) :
    turn (numberOp d B J) t (coupling d A B I) = weighted d A B I J t := by sorry

theorem field (d : S → Bool) (hab : Disjoint A B) (I J : Finset α) (h t : ℝ) :
    turn (numberOp d B J) t (pole d A B I h) = residue h (weighted d A B I J t) := by sorry

def cut (d : S → Bool) (h : ℝ) (g : Wire S α) : Finset α := by
  classical
  exact if hc : ∃ J, C d g.1.A g.1.B g.1.I J h g.2 then hc.choose else ∅

def current (d : S → Bool) (h : ℝ) (t : ℝ) (g : Wire S α) :=
  residue h (weighted d g.1.A g.1.B g.1.I (cut d h g) t)

theorem separate (d : S → Bool) (h s t : ℝ) {g z : Wire S α} (hgz : Apart g.1 z.1) :
    Commute (current d h s g) (current d h t z) := by sorry

def idle (R : Type*) [CStarAlgebra R] : Signal R :=
  ⟨0,0,0,by simp,by simp⟩

theorem idle_limit (R : Type*) [CStarAlgebra R] : (idle R).limit 1 := by sorry

variable {E : Finset S} {h : ℝ} {sizes : Finset ℕ} {xs : List (Wire S α)}

theorem wire {g : Wire S α} (hg : InBox d h E I g) :
    ∃ X : Signal (Op (Space S α)), X.limit g.2 ∧ ∀ t, X.wave t = current d h t g := by sorry

theorem commutes {g : Wire S α} (d : S → Bool) (h s t : ℝ)
    (hc : ∀ z ∈ xs, Apart g.1 z.1) :
    Commute (current d h s g) (xs.map (current d h t)).sum := by sorry

theorem batch (hx : Batch d h E I sizes xs) :
    ∃ X : Signal (Op (Space S α)), X.limit (xs.map Prod.snd).prod ∧
      ∀ t, X.wave t = (xs.map (current d h t)).sum := by sorry

end FourierSchur.QuerySegmentsWire

end
end

-- Two Groups Conclusion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemmas 6.3 and 6.4 on the defining and reversed dual combs

The operator is built from the regularized ODE limits. Its action on
the Hecke columns, including both geometric inputs to sector rigidity,
is a conclusion for any ordered balanced alphabet tree.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsConclusion
open Set Matrix TwistTree PrefixCoordinates TwoGroupsProduct TwoGroupsCount
open TwoGroupsSibling HeckeTensor HeckeEncoding PhaseLogHecke
open HolomorphicProduct HolomorphicPhase

variable {k d : ℕ} [Nonempty (Fin d)]
  {t : TwistTree.Tree (Finset.univ : Finset (Fin d))}

def S (k : ℕ) (t : TwistTree.Tree (Finset.univ : Finset (Fin d))) (h : ℝ) :
    Matrix (Register k d) (Register k d) ℂ :=
  (op k d).symm (eval Prod.fst h t (comb k))

theorem compiled (T : Realization k d) (ht : Ordered t) (hb : Balanced t) :
    ∃ P : Connections k d, P.length = (2*k+1)*(d-1) ∧
      (P.length:ℝ) ≤ budget k d ∧ (∀ F ∈ P, Factor (budget k d) F) ∧
      matrix P = S k t ∧ Carries T P := by sorry

theorem columns (T : Realization k d) (ht : Ordered t) (hb : Balanced t)
    {h : ℝ} (hh : h ∈ Icc (-1:ℝ) 0) (x : Labels k d) :
    ∃ r : ℝ, S k t h *ᵥ (fun i => atParameter T 0 i x) =
      Transport.cis r • (fun i => atParameter T h i x) := by sorry

theorem phase_path (T : Realization k d) (ht : Ordered t) (hb : Balanced t) :
    S k t 0 = 1 ∧ ∀ x : Labels k d, ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧ ContinuousOn φ (Icc (-1:ℝ) 0) ∧
      ∀ h ∈ Icc (-1:ℝ) 0, S k t h *ᵥ (fun i => atParameter T 0 i x) =
        Transport.cis (φ h) • (fun i => atParameter T h i x) := by sorry

theorem lemma_6_3 (T : Realization k d) :
    ∃ t : TwistTree.Tree (Finset.univ : Finset (Fin d)),
      Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 d ∧
      S k t 0 = 1 ∧ ∀ x : Labels k d, ∃ φ : ℝ → ℝ,
        φ 0 = 0 ∧ ContinuousOn φ (Icc (-1:ℝ) 0) ∧
        ∀ h ∈ Icc (-1:ℝ) 0, S k t h *ᵥ (fun i => atParameter T 0 i x) =
          Transport.cis (φ h) • (fun i => atParameter T h i x) := by sorry

omit [Nonempty (Fin d)] in
theorem exponential {L : ℝ} (hl : 1 ≤ L) (hk : (k:ℝ) ≤ Real.exp L)
    (hd : (d:ℝ) ≤ Real.exp L) : budget k d ≤ Real.exp (8*L) := by sorry

open PhaseLogCalls PhaseLogRetained PhaseLogComplete

theorem lemma_6_4 {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ k d : ℕ, ∀ [Nonempty (Fin d)],
      (k:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          PhaseLogResult.program n p h = (PhaseLogResult.program n p (-1)).map (scale (-h)) ∧
          Inside h (PhaseLogResult.program n p h) ∧ ((PhaseLogResult.program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ T : Realization k d, ∀ t : TwistTree.Tree (Finset.univ : Finset (Fin d)),
            Ordered t → Balanced t →
            (run (S k t) (PhaseLogResult.program n p h))ᴴ * run (S k t) (PhaseLogResult.program n p h) = 1 ∧
            Accurate T (run (S k t) (PhaseLogResult.program n p h)) h (Real.exp (-A*L)) := by sorry

end FourierSchur.TwoGroupsConclusion

end
end

-- Half Route Mark
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. A reversible tagged result for all inputs

The length of each word is retained. In the event of failure the full input is
retained alongside a true flag. On success the full-width spare register is
zero and the main registers occupy the smaller alphabet.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HalfRoute
open BitCircuit RoutingCircuit SchurFront
open GateBounds (bits)
variable {M j d : ℕ}

abbrev Result (M j d : ℕ) := Layout M j × Bool × Layout M d

def empty (M : ℕ) (hd : 2 ≤ d) : Layout M d :=
  ((0,fun _ => ⟨0,by omega⟩),(0,fun _ => ⟨0,by omega⟩))

def narrow (hj : 2 ≤ j) (x : Layout M d) : Layout M j :=
  ((x.1.1,fun i => clip hj (x.1.2 i)),(x.2.1,fun i => clip hj (x.2.2 i)))

def widen (h : j ≤ d) (x : Layout M j) : Layout M d :=
  ((x.1.1,fun i => Fin.castLE h (x.1.2 i)),(x.2.1,fun i => Fin.castLE h (x.2.2 i)))

def mark (hj : 2 ≤ j) (h : j ≤ d) (x : Layout M d) : Result M j d :=
  if bad j x then (empty M hj,true,x) else (narrow hj x,false,empty M (hj.trans h))

def recover (h : j ≤ d) (x : Result M j d) : Layout M d :=
  if x.2.1 then x.2.2 else widen h x.1

theorem recover_mark (hj : 2 ≤ j) (h : j ≤ d) (x : Layout M d) :
    recover h (mark hj h x) = x := by sorry

theorem widened (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M j) :
    data (hj.trans h) (extend h x) = widen h (data hj x) := by sorry

theorem mark_widen (hj : 2 ≤ j) (h : j ≤ d) (x : Layout M j) :
    mark hj h (widen h x) = (x,false,empty M (hj.trans h)) := by sorry

theorem success (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M j) :
    mark hj h (data (hj.trans h) (extend h x)) = (data hj x,false,empty M (hj.trans h)) := by sorry

theorem flag_zero (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M d) :
    bad j (data (hj.trans h) x) = false ↔
    (∀ i, (x.2.1 i).val < j) ∧ (∀ i, (x.2.2 i).val < j) := by sorry

theorem failure (hj : 2 ≤ j) (h : j ≤ d) (x : Ix M d)
    (e : (∃ i, j ≤ (x.2.1 i).val) ∨ ∃ i, j ≤ (x.2.2 i).val) :
    mark hj h (data (hj.trans h) x) = (empty M hj,true,data (hj.trans h) x) := by sorry

def forwardCost (M j d : ℕ) :=
  flagCost M d + ((2+(2+0))+(2*(M*(7*bits d+9))+(2+2))) + width (Result M j d)*3

def reverseCost (M d : ℕ) :=
  0+(0+2*(M*(bits d*2)))+width (Layout M d)*3

theorem mark_cost (hj : 2 ≤ j) (h : j ≤ d) :
    HasCost (mark (M:=M) hj h) (forwardCost M j d) := by sorry

theorem recover_cost (h : j ≤ d) : HasCost (recover (M:=M) h) (reverseCost M d) := by sorry

end FourierSchur.HalfRoute

end
end

-- Rect Create Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Reading and restoring the actual four-field records -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectCreate
open Tableaux RectRegisters RectSpec RectWire GateBounds FourierCode

variable {N d v : ℕ}

def field (p : Packet N) (j : Fin N) (z : Fin 4) :=
  p.data (finProdFinEquiv (j,z)).succ

theorem occupied (l : Fin (N+1)) (r : Shape l.val) (P Q : SYT r)
    (j : Fin N) (hj : j.val < l.val) (z : Fin 4) :
    (field (pkt ⟨l,r,P,Q⟩) j z).val = (coords ⟨r,P,Q⟩ ⟨j.val,hj⟩ z).val := by sorry

theorem blank (l : Fin (N+1)) (r : Shape l.val) (P Q : SYT r)
    (j : Fin N) (hj : l.val ≤ j.val) (z : Fin 4) :
    field (pkt ⟨l,r,P,Q⟩) j z = 0 := by sorry

theorem q_fields (i : Item N d v) (j : Fin N) :
    field (copy i) j 0 = field (initial i) j 2 ∧
    field (copy i) j 1 = field (initial i) j 3 ∧
    field (copy i) j 2 = field (initial i) j 2 ∧
    field (copy i) j 3 = field (initial i) j 3 := by sorry

theorem p_blank (i : Item N d v) (j : Fin N) (h : i.l.val ≤ j.val) (z : Fin 4) :
    field (initial i) j z = 0 := by sorry

theorem top_fields (i : Item N d v) (j : Fin N) :
    field (complete i) j 0 = field (header i).2.2 j 0 ∧
    field (complete i) j 1 = field (header i).2.2 j 1 := by sorry

theorem p_fields (i : Item N d v) (j : Fin N) (hj : j.val < i.l.val) :
    field (complete i) j 2 = field (initial i) j 0 ∧
    field (complete i) j 3 = field (initial i) j 1 := by sorry

theorem tail_fields (i : Item N d v) (j : Fin N) (hj : i.l.val ≤ j.val) :
    (field (complete i) j 2).val = (order i j).2.val ∧
    (field (complete i) j 3).val = (order i j).1.val := by sorry

end FourierSchur.RectCreate

end
end

-- Rect One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. The one-letter alphabet, including the empty tableau -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.RectOne
open Model NandCompiler RectRegisters RectWire RoutingCircuit BitCircuit
open Tableaux (SYT Word Shape row col height)
open FisherParallel (Raw)

variable {k N d v : ℕ}

def variableWord (_hd : 1 ≤ d) (l : Fin (N+1)) (x : Word l.val d) : Bits (A N d) :=
  if h : 2 ≤ d then SchurFront.variableWord h l x else join (code l) (zeros _)

def final (hd : 1 ≤ d) (i : Item N d v) : Space (A N d + A N d) :=
  ∑ x, ∑ y, RectTrace.W1 i.P i.Q i.hd x y •
    ket (join (variableWord hd i.l x) (variableWord hd i.l y))

theorem final_eq (hd : 2 ≤ d) (i : Item N d v) :
    final (by omega) i = i.final hd := by sorry

theorem amplitude {r : Shape k} (hd : height r ≤ 1) (P Q : SYT r)
    (x y : Word k 1) : RectTrace.W1 P Q hd x y = 1 := by sorry

theorem row_zero {r : Shape k} (hd : height r ≤ 1) (P : SYT r) (j : Fin k) :
    (row (P.val.symm j)).val = 0 := by sorry

theorem column_index {r : Shape k} (hd : height r ≤ 1) (P : SYT r) (j : Fin k) :
    col (P.val.symm j) = j := by sorry

def input (i : Item N 1 v) : Packet N := pkt ⟨i.l,i.r,i.P,i.Q⟩

def output (i : Item N 1 v) :=
  let blank : Raw (CosetCode.n N 1) := ⟨zeros _⟩
  ((i.l,blank),(i.l,blank))

theorem pair_code {X Y : Type} [Encoding X] [Encoding Y] (x : X) (y : Y) :
    code (x,y) = join (code x) (code y) := by sorry

theorem output_eq (i : Item N 1 v) : ket (code (output i)) = final (by decide) i := by sorry

def payload (j : Fin N) (z : Fin 4) : Fin (N+1) := ![0,j.castSucc,0,j.castSucc] z

theorem payload_eq (i : Item N 1 v) (j : Fin N) (z : Fin 4) (hj : j.val < i.l.val) :
    (input i).data (finProdFinEquiv (j,z)).succ = payload j z := by sorry

theorem forward : From (input (N:=N) (v:=v)) output 4 := by sorry

def recordFee (N : ℕ) := 12*(Nat.clog 2 (N+1)+1)

theorem inverse :
    From (output (N:=N) (v:=v)) input ((N*4+1)*recordFee N) := by sorry

def budget (N : ℕ) := 4000*(N*4+1)*(Nat.clog 2 (N+1)+1)

theorem input_eq (i : Item N 1 v) : code (input i) = i.input := by sorry

theorem reach (N v : ℕ) :
    Reach (fun i : Item N 1 v => ket i.input) (final (by decide)) (budget N) := by sorry

theorem budget_bound :
    ∃ C : ℕ, ∀ N, 1 ≤ N → budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.RectOne

end
end

-- Hodge Complement Math
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix D.3. Identifying the ordered complementary filling -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeComplement
open Tableaux HodgeCode
variable {N d v n k : ℕ}

abbrev Grid (N d v : ℕ) := Fin (v+N) × Fin (d+N)
abbrev Row (N d v : ℕ) := Bool ×ₗ (Fin (v+N) ×ₗ Fin (d+N))

def padded (hk : k ≤ N) (m : Word k v) (y : Word k d) : Fin N → Grid N d v :=
  fun i => (CosetPad.pad hk m i,CosetPad.pad hk y i)

def wide (N : ℕ) (x : Fin v × Fin d) : Grid N d v :=
  (Fin.castLE (Nat.le_add_right _ _) x.1,Fin.castLE (Nat.le_add_right _ _) x.2)

def slots (hN : N = d*v) : Fin N → Grid N d v :=
  wide N ∘ (Fintype.equivOfCardEq (α:=Fin N) (β:=Fin v × Fin d) (by simp [hN,mul_comm]))

def marked (x : Fin N → Grid N d v) (r : Grid N d v) : Bool :=
  decide (∃ i, x i = r)

def rows (hN : N = d*v) (x : Fin N → Grid N d v) : Fin N → Row N d v :=
  RectWire.ranked (marked x) ∘ slots hN

def extract (r : Row N d v) (i : Fin N) : Fin (d+N) :=
  if (ofLex r).1 then Fin.natAdd d i else (ofLex (ofLex r).2).2

variable {m : Word k v} {u : Word n v} {y : Word k d} {z : Word n d}

theorem split_cover (h : RectHodge.fills m u y z) :
    Function.Bijective (Fin.append (fun i => (m i,y i)) (fun j => (u j,z j))) := by sorry

theorem prefix_clear (hn : n ≤ N) (h : RectHodge.fills m u y z) (i : Fin k) :
    marked (padded hn u z) (wide N (m i,y i)) = false := by sorry

theorem suffix_marked (hn : n ≤ N) (u : Word n v) (z : Word n d) (j : Fin n) :
    marked (padded hn u z) (wide N (u j,z j)) = true := by sorry

theorem wide_order (N : ℕ) (hm : Monotone m) (hy : ordered m y) :
    StrictMono (toLex ∘ fun j => wide N (m j,y j)) := by sorry

def enumerate (hN : N = d*v) : Fin N ≃ Fin v × Fin d :=
  Fintype.equivOfCardEq (by simp [hN,mul_comm])

theorem permute (hN : N = d*v) (sz : k+n=N) (hf : RectHodge.fills m u y z) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, slots hN (σ i) =
      Fin.append (fun j => wide N (m j,y j)) (fun j => wide N (u j,z j)) (Fin.cast sz.symm i) := by sorry

theorem correct (hN : N = d*v) (hk : k ≤ N) (hn : n ≤ N) (sz : k+n=N)
    (m : Word k v) (u : Word n v) (y : Word k d) (z : Word n d)
    (hm : Monotone m) (hu : Monotone u) (hy : ordered m y) (hz : ordered u z)
    (hf : RectHodge.fills m u y z) :
    ∃ σ : Equiv.Perm (Fin N), StrictMono (rows hN (padded hn u z) ∘ σ) ∧
      ∀ i, extract (rows hN (padded hn u z) (σ i)) i = CosetPad.pad hk y i := by sorry

end FourierSchur.HodgeComplement

end
end

-- Rect Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Rebuilding the rectangular layout and its coherent controls from Q -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWire
open RectRegisters RoutingCircuit BitCircuit RoutingRecord
open GateBounds (bits)

variable {N d v : ℕ}

def sortFee (N : ℕ) := RectMark.budget N + (N*1+2) + sortBill N

theorem sorted_from (he : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (f : Bool → Bool) (y : Item N d v → Fin N → Fin v × Fin d)
    (hs : ∀ i, Function.Bijective (y i) ∧ StrictMono (ranked (f ∘ marked i) ∘ y i)) :
    From copy y (sortFee N) := by sorry

def padFee (N : ℕ) := N*(20*(bits (N+1)+1))

theorem pad_from {X : Type} (hd : d ≤ N)
    (l : X → Fin (N+1)) (u : ∀ i, Tableaux.Word (l i).val d)
    (x : X → Tableaux.Word N d) (hx : ∀ i (j : Fin N), ∀ hj : j.val < (l i).val,
      x i j = u i ⟨j.val,hj⟩) :
    From (fun i => (l i,x i)) (fun i => pad (l i) (u i)) (padFee N) := by sorry

def revFee (N : ℕ) := 13*bits (N+1)+8

def budget (N : ℕ) := 4*(revFee N+sortFee N+padFee N)

theorem ordered (he : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (copy (N:=N) (d:=d) (v:=v)) order (budget N) := by sorry

theorem short_from :
    From (copy (N:=N) (d:=d) (v:=v)) Item.short (revFee N) := by sorry

theorem pad_coord {e : ℕ} (he : e ≤ N) (l : Item N d v → Fin (N+1))
    (u : ∀ i, Tableaux.Word (l i).val e) (y : Item N d v → Fin N → Fin v × Fin d)
    (p : Fin v × Fin d → Fin e) (hp : HasCost p 0)
    (hx : ∀ i (j : Fin N), ∀ hj : j.val < (l i).val, p (y i j) = u i ⟨j.val,hj⟩)
    (hl : From copy l (revFee N)) (hy : From copy y (sortFee N)) :
    From copy (fun i => pad (l i) (u i)) (revFee N+sortFee N+padFee N) := by sorry

theorem metadata (he : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (copy (N:=N) (d:=d) (v:=v)) Item.metaData (budget N) := by sorry

theorem budget_bound :
    ∃ C : ℕ, ∀ N, 2 ≤ N → budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.RectWire

end
end

-- Cut Insert Times
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefix times before and after deleting a bottom row. Rows of a
residual are counted in the original clock, skipping retained letters. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

def tally (x : Fin k → Fin r ⊕ ℕ) (f i : ℕ) :=
  (univ.filter fun a => a.val < f ∧ x a = Sum.inr i).card

def slot (u : Mask k r m) (j : Fin m) : Fin k :=
  (u.property.full j).choose

theorem slot_spec (u : Mask k r m) (j : Fin m) : u.val (slot u j) = Sum.inr j := by sorry

theorem slot_order (u : Mask k r m) : StrictMono (slot u) := by sorry

theorem time_iff (f : ℕ) (u : Mask k r m) (j : Fin m) :
    j.val < time f u ↔ (slot u j).val < f := by sorry

theorem input_card (p : Labels k d) (b : Bool) (f i : ℕ) :
    input f b p i = (univ.filter fun a => a.val < f ∧ row p b a = i).card := by sorry

theorem tally_mask (u : Mask k r m) (w : Fin m → ℕ) (f i : ℕ) :
    (univ.filter fun a => a.val < time f u ∧ w a = i).card =
      tally (fun a => Sum.map id w (u.val a)) f i := by sorry

theorem output_tally (z : Residual k r d) (b : Bool) (f i : ℕ) :
    output f b z i = tally (flat z b) f i := by sorry

def trim (f : ℕ) (b : Bool) (p : Labels k (d+1)) := f - input f b p d

variable {p : Labels k (d+1)} {a : Labels m d} {e : Bool → Fin m → Fin k}

theorem trim_count (ha : Deletes d p a e) (f : ℕ) (b : Bool) :
    (univ.filter fun j => (e b j).val < f).card + input f b p d = min f k := by sorry

theorem trim_iff (ha : Deletes d p a e) (f : ℕ) (b : Bool) (j : Fin m) :
    j.val < trim f b p ↔ (e b j).val < f := by sorry

theorem input_trim (ha : Deletes d p a e) (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) :
    input (trim f b p) b a i = input f b p i := by sorry

theorem output_bottom {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) (f : ℕ) (b : Bool) :
    output f b y d = input f b p (r+d) := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Insert Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The bottom-step insertion matrix. Its coefficients are precisely those
of the smaller alphabet cut, selected by the reversible insertion relation. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

open CutRatioUnique

def packed (y : Residual k r d) : Paired k r d :=
  ⟨y.1, fun j => ⟨row y.2 false j,row_lt _ _ _⟩, fun j => ⟨row y.2 true j,row_lt _ _ _⟩⟩

theorem pack_eq (y : Residual k r d) (b : Bool) (i : Fin k) :
    ((if b then (mergePair (low r d) (packed y)).2 else (mergePair (low r d) (packed y)).1)
      i).val = Sum.elim Fin.val (r + ·) (flat y b i) := by sorry

theorem flat_ext {y z : Residual k r d} (h : ∀ b i, flat y b i = flat z b i) : y = z := by sorry

variable {p q : Labels k (r+d+1)} {y y' : Residual k r (d+1)}
  {a a' : Labels m (r+d)} {z z' : Residual m r d}

theorem same_pattern (hp : Aligned p y) (hq : Aligned q y) (b : Bool) (i : Fin k) :
    row p b i = r+d ↔ row q b i = r+d := by sorry

theorem flat_short {e : Bool → Fin m → Fin k} (ha : Deletes (r+d) p a e)
    (hy : Inserts p y a z) (b : Bool) (i : Fin m) : flat y b (e b i) = flat z b i := by sorry

theorem short_unique (h : Inserts p y a z) (h' : Inserts p y a' z') :
    a = a' ∧ z = z' := by sorry

theorem long_unique (h : Inserts p y a z) (h' : Inserts p y' a z) : y = y' := by sorry

abbrev Family (r d : ℕ) := ∀ m : ℕ, Matrix (Residual m r d) (Labels m (r+d)) ℂ

def Entry (A : Family r d) (p : Labels k (r+d+1)) (y : Residual k r (d+1)) (c : ℂ) : Prop :=
  ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d), Inserts p y a z ∧ A m z a = c

theorem entry_unique {A : Family r d} {x x' : ℂ} (h : Entry A p y x) (h' : Entry A p y x') : x = x' := by sorry

def V_of_A (k r d : ℕ) (A : Family r d) :
    Matrix (Residual k r (d+1)) (Labels k (r+d+1)) ℂ :=
  Matrix.of fun y p => if h : ∃ c, Entry A p y c then h.choose else 0

def V (k r d : ℕ) (t : ℝ) := V_of_A k r d (fun m => U (low r d) m t)

theorem V_of_A_apply (A : Family r d) (h : Inserts p y a z) : V_of_A k r d A y p = A m z a := by sorry

theorem V_of_A_witness {A : Family r d} (h : V_of_A k r d A y p ≠ 0) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
      Inserts p y a z ∧ A m z a ≠ 0 := by sorry

theorem V_apply (t : ℝ) (h : Inserts p y a z) : V k r d t y p = U (low r d) m t z a := by sorry

theorem V_witness (h : V k r d t y p ≠ 0) :
    ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d),
      Inserts p y a z ∧ U (low r d) m t z a ≠ 0 := by sorry

theorem V_aligned (h : V k r d t y p ≠ 0) : Aligned p y := by sorry

theorem V_short {e : Bool → Fin m → Fin k} (ha : Deletes (r+d) p a e)
    (h : V k r d t y p ≠ 0) :
    ∃ z : Residual m r d, Inserts p y a z ∧ U (low r d) m t z a ≠ 0 := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Ratio Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefix lengths determine the original times of all retained
row steps. The relative order of two rows determines their scalar. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioPrefix
open HeckeEncoding HeckeSplit CutRatioDelete CutRatioUnique CutRatioSmall
open PathMarginals (turn)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open AlphabetMask (Mask Tag)
open CutLaw (input output time)
open Finset

variable {k m n r c d i j f a b : ℕ} {t : ℝ}

def Matches (Δ : ℕ) (p : Labels k (r+d+1)) (y : Residual k r (d+1)) : Prop :=
  ∀ f, f ≤ k → ∀ b i, Δ ≤ i → i ≤ d → input f b p (r+i) = output f b y i

theorem before (u : Mask k r m) (x : Fin m) (f : ℕ) :
    x.val < time f u ↔ ∃ a : Fin k, a.val < f ∧ u.val a = Sum.inr x := by sorry

theorem time_last (u : Mask k r m) : time k u = m := by sorry

theorem before_iff (u : Mask k r m) {x : Fin m} {j : Fin k} (h : u.val j = Sum.inr x)
    (f : ℕ) : x.val < time f u ↔ j.val < f := by sorry

theorem time_surj (u : Mask k r m) (h : f ≤ m) : ∃ j ≤ k, time j u = f := by sorry

theorem time_bound (u : Mask k r m) (f : ℕ) : time f u ≤ m := by sorry

theorem input_rows (f : ℕ) (b : Bool) (p : Labels k c) (i : ℕ) :
    input f b p i = (univ.filter fun x : Fin k => x.val < f ∧ row p b x = i).card := by sorry

def occurs (y : Residual k r d) (b : Bool) (i : ℕ) (x : Fin k) : Prop :=
  ∃ j, (chosenMask b y.1).val x = Sum.inr j ∧ row y.2 b j = i

theorem output_rows (f : ℕ) (b : Bool) (y : Residual k r d) (i : ℕ) :
    output f b y i = (univ.filter fun x : Fin k => x.val < f ∧ occurs y b i x).card := by sorry

theorem prefix_iff (P Q : Fin k → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ f, f ≤ k →
      (univ.filter fun x : Fin k => x.val < f ∧ P x).card =
      (univ.filter fun x : Fin k => x.val < f ∧ Q x).card) (x : Fin k) : P x ↔ Q x := by sorry

theorem matched_rows {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (b : Bool) (i : ℕ) (h : ∀ f, f ≤ k → input f b p (r+i) = output f b y i)
    (x : Fin k) : row p b x = r+i ↔ occurs y b i x := by sorry

theorem aligned_of_matches {p : Labels k (r+d+1)} {y : Residual k r (d+1)} {Δ : ℕ}
    (hΔ : Δ ≤ d) (h : Matches Δ p y) : Aligned p y := by sorry

theorem lengths_equal {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (i : ℕ) (h : ∀ f, f ≤ k → input f false p (r+i) = output f false y i) :
    lengths p.1.val (r+i) = lengths y.2.1.val i := by sorry

theorem flags {p q : Labels k (d+1)}
    (h : ∀ b f, f ≤ k → input f b p d = input f b q d) :
    ∀ b i, row p b i = d ↔ row q b i = d := by sorry

theorem align_prefix {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) (f : ℕ) (b : Bool) : input f b p (r+d) = output f b y d := by sorry

theorem input_threshold (p : Labels k c) (s : Bool) (i a f : ℕ)
    (ha : a < lengths p.1.val i) :
    a < input f s p i ↔ BottomFactors.time (turn s p).2.1 i a < f := by sorry

end FourierSchur.CutRatioPrefix

end
end

-- Cut Law Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Testing a Schur expansion against an arbitrary shape observable

Applying a linear functional to a variable residual alphabet realizes
the conditional expectation recursively. Only the restriction of the
functional to the Schur span is used.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Branching (schur below)
open RowCut (pad trunc)
open ResidualLaw (weights)
open Finset

variable {d r c : ℕ} {q : ℝ}

abbrev Test (d : ℕ) := (Fin d → ℂ) → ℂ
abbrev Dom (d : ℕ) := {l : Fin d → ℕ // Antitone l}

def synth (d : ℕ) : (Dom d →₀ ℂ) →ₗ[ℂ] Test d :=
  Finsupp.linearCombination ℂ (fun m x => schur m.val x)

theorem independent (d : ℕ) : Function.Injective (synth d) := by sorry

def sample (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ) : Test d →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun m : Dom d =>
    ((RowCut.Z d q (pad m.val) * g (pad m.val) : ℝ) : ℂ))).comp (synth d).leftInverse

theorem sample_schur (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ)
    (l : Fin d → ℕ) (hl : Antitone l) :
    sample q d g (schur l) = ((RowCut.Z d q (pad l) * g (pad l) : ℝ) : ℂ) := by sorry

theorem schur_scale (n : ℕ) (m : Fin n → ℕ) (x : Fin n → ℂ) (a : ℂ) :
    schur m (fun i => a * x i) = a ^ (∑ i, m i) * schur m x := by sorry

/-- The variables for surviving letters come first. The removed
letters occur in descending order of their indices. -/
def alphabet (q : ℝ) (x : Fin d → ℂ) : (r : ℕ) → Fin (d+r) → ℂ
  | 0 => x
  | r+1 => Fin.snoc (fun i => (q : ℂ) * alphabet q x r i) 1

theorem branch_test (q : ℝ) (d r : ℕ) (l : Fin (d+r+1) → ℕ) :
    (fun x : Fin d → ℂ => schur l (alphabet q x (r+1))) =
    ∑ m ∈ below l, (q : ℂ) ^ (∑ i, m i) •
      (fun x : Fin d → ℂ => schur m (alphabet q x r)) := by sorry

theorem pad_sum (l : Fin d → ℕ) :
    ∑ i ∈ range d, pad l i = ∑ i, l i := by sorry

theorem sample_branch (hq : 0 < q) (hq' : q < 1) (d : ℕ)
    (g : RowCut.Shape → ℝ) (r : ℕ) (l : Fin (d+r) → ℕ) (hl : Antitone l) :
    sample q d g (fun x => schur l (alphabet q x r)) =
      ((RowCut.Z (d+r) q (pad l) * expect q d g r (pad l) : ℝ) : ℂ) := by sorry

end FourierSchur.CutLaw

/-! # Reordering variables for a low-interval cut -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open AlphabetMask (Cut)
open ResidualLaw (weights)
open ThresholdTrace (placed placed_left placed_right joinLetters)

variable {d r c : ℕ}

theorem cardinal (C : Cut r d c) : c = d+r := by sorry

theorem shift (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (i : Fin d) :
    (C.r i).val = r+i.val := by sorry

theorem weight_shift (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (q : ℝ) :
    weights q c ∘ C.r = fun i => (q:ℂ)^r * weights q d i := by sorry

theorem alphabet_apply (q : ℝ) (x : Fin d → ℂ) (r : ℕ) (i : Fin (d+r)) :
    alphabet q x r i = if hi : i.val < d then (q:ℂ)^r * x ⟨i.val,hi⟩
      else (q:ℂ)^(d+r-1-i.val) := by sorry

def index (d r : ℕ) (i : Fin (d+r)) : Fin (d+r) :=
  if hi : i.val < d then ⟨r+i.val,by omega⟩ else ⟨d+r-1-i.val,by omega⟩

def shuffle (d r : ℕ) : Equiv.Perm (Fin (d+r)) :=
  Equiv.ofBijective (index d r) (Finite.injective_iff_bijective.mp (by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    unfold index at h
    split at h <;> split at h <;> simp only at h <;> omega))

theorem placed_shuffle (C : Cut r d (d+r)) (hC : ∀ i j, C.l i < C.r j)
    (q : ℝ) (x : Fin d → ℂ) :
    placed C (fun i => (q:ℂ)^r * x i) (weights q (d+r) ∘ C.l) ∘ shuffle d r =
      alphabet q x r := by sorry

end FourierSchur.CutLaw

/-! # Arbitrary shape observables on the compressed density matrix -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open AlphabetMask (Cut)
open ResidualLaw (weights schur_weight Supported)
open ThresholdTrace
open HeckeTensor HeckeCharacter
open ResidualTrace (Good trace_select schur_perm)
open HighestWeight (shapeWeight shapeWeight_antitone)
open Tableaux (Shape height)
open RowCut (pad)
open Branching (schur)
open Finset
variable {k c d r : ℕ} {q t : ℝ}

theorem sample_expand (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 0 < t) (hq : 0 < q) (hq' : q < 1) (A : Blocks k) (g : RowCut.Shape → ℝ) :
    sample q d g (fun x =>
      (D k (placed C (fun i => (q:ℂ)^r * x i) (weights q c ∘ C.l)) * lift k c t A).trace) =
      ∑ i : Index k r d, (g (pad (label i)) : ℂ) *
        (coeff C ht A (weights q c ∘ C.l) i * schur (label i) (weights q c ∘ C.r)) := by sorry

theorem sum_measure (C : Cut r d c) (ht : 0 < t) (A : Blocks k) (g : RowCut.Shape → ℝ)
    (w : Fin c → ℂ) (S : Finset (Fin d → ℕ))
    (hS : ∀ i : Index k r d, label i ∈ S) :
    ∑ a ∈ S, (g (pad a) : ℂ) * measure C t a (D k w * lift k c t A) =
      ∑ i : Index k r d, (g (pad (label i)) : ℂ) *
        (coeff C ht A (w ∘ C.l) i * schur (label i) (w ∘ C.r)) := by sorry

theorem trace_law (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 0 < t) (hq : 0 < q) (hq' : q < 1) (s : Shape k) (hs : height s ≤ c)
    (M : Mat k c) (hM : Supported t (shapeWeight s c) (weights q c) M)
    (g : RowCut.Shape → ℝ) (S : Finset (Fin d → ℕ))
    (hS : ∀ i : Index k r d, label i ∈ S) :
    ∑ a ∈ S, (g (pad a) : ℂ) * measure C t a M =
      M.trace * (expect q d g r (pad (shapeWeight s c)) : ℂ) := by sorry

end FourierSchur.CutLaw

/-! # The full iterated law for residual prefix lengths on both paths -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open AlphabetMask (Cut low)
open ResidualLaw (weights)
open ThresholdTrace
open ThresholdProject (projection chosenMask)
open ThresholdPullback (through_split)
open PathMarginals (prefixPath marginal marginal_trace prefix_height marginal_supported)
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open HeckeFactor (U)
open AlphabetRestriction (lengths)
open Matrix
open RowCut (pad)

variable {k c d r : ℕ} {t : ℝ}

def shortened (k n : ℕ) (b : Bool) (z : Residual (k+n) r d) : Fin d → ℕ :=
  ThresholdBasis.shape (MaskPrefix.size_le k n (chosenMask b z.1)) b z.2

theorem sum_projection (k n : ℕ) (b : Bool) (g : RowCut.Shape → ℝ)
    (S : Finset (Fin d → ℕ)) (hS : ∀ z : Residual (k+n) r d, shortened k n b z ∈ S) :
    diagonal (fun z : Residual (k+n) r d => (g (output k b z):ℂ)) =
      ∑ a ∈ S, (g (pad a):ℂ) • projection k n r b a := by sorry

theorem prefix_law_aux (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (ht : 1 < t)
    (g : RowCut.Shape → ℝ) (k n : ℕ) (b : Bool) :
    (U C (k+n) t)ᴴ * diagonal (fun z => (g (output k b z):ℂ)) * U C (k+n) t =
      diagonal (fun p => (expect (t⁻¹^2) d g r (input k b p):ℂ)) := by sorry

theorem total (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (g : RowCut.Shape → ℝ) (k : ℕ) :
    (U C k t)ᴴ * diagonal (fun z => (g (lengths z.2.1.val):ℂ)) * U C k t =
      diagonal (fun p => (expect (t⁻¹^2) d g r (lengths p.1.val):ℂ)) := by sorry

theorem prefixLaw (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (g : RowCut.Shape → ℝ) (k f : ℕ) (b : Bool) :
    (U C k t)ᴴ * diagonal (fun z => (g (output f b z):ℂ)) * U C k t =
      diagonal (fun p => (expect (t⁻¹^2) d g r (input f b p):ℂ)) := by sorry

theorem low_order (r d : ℕ) : ∀ i j, (low r d).l i < (low r d).r j := by sorry

theorem sum_diag {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : Matrix Y X ℂ) (g : Y → ℝ) (x : X) :
    (Aᴴ * diagonal (fun y => (g y:ℂ)) * A) x x =
      ((∑ y, g y * ‖A y x‖^2:ℝ) : ℂ) := by sorry

theorem support_general (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (ht : 1 < t)
    (f : ℕ) (b : Bool) (p : Labels k c) (y : Residual k r d)
    (h : U C k t y p ≠ 0) (i : ℕ) :
    input f b p (r+i) ≤ output f b y i ∧ output f b y i ≤ input f b p i := by sorry

theorem support (ht : 1 < t) (f : ℕ) (b : Bool) (i : ℕ) (_hi : i < d)
    (p : Labels k (r+d)) (y : Residual k r d) (h : U (low r d) k t y p ≠ 0) :
    input f b p (r+i) ≤ output f b y i := by sorry

end FourierSchur.CutLaw

end
end
end
end
end

-- Cut Law Filters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Match filters for matrices with diagonal pullback -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open RowCut (Words filters oneFilter)
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {k : ℕ} {e : ℝ}

abbrev act (A : Matrix Y X ℂ) : Words X →L[ℂ] Words Y :=
  A.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq Y] in
theorem act_apply (A : Matrix Y X ℂ) (ψ : Words X) (y : Y) :
    act A ψ y = ∑ x, A y x * ψ x := by sorry

omit [DecidableEq Y] in
theorem act_sub (A B : Matrix Y X ℂ) : act (A-B) = act A - act B := by sorry

omit [DecidableEq Y] in
theorem act_contract (A : Matrix Y X ℂ) (hA : Aᴴ * A = 1) : ‖act A‖ ≤ 1 := by sorry

/-- A diagonal law for each output length together with its tail against
the prescribed input length. -/
def Bound (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) (e : ℝ) : Prop :=
  ∀ p, ∃ F : (ℕ → ℝ) → ℝ, (∀ (g : ℕ → ℝ) u,
    (Aᴴ * diagonal (fun y => (g (b y).val : ℂ)) * A) p u =
      if p = u then (F g : ℂ) else 0) ∧
    F (fun i => if i = (a p).val then 0 else 1) ≤ e

omit [Fintype X] in
theorem bound_eq (A : Matrix Y X ℂ) (hA : Aᴴ * A = 1)
    (a : X → Fin (k+1)) (b : Y → Fin (k+1)) (he : 0 ≤ e)
    (h : ∀ y p, A y p ≠ 0 → b y = a p) : Bound A a b e := by sorry

def dropped (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) :
    Matrix Y X ℂ :=
  Matrix.of fun y x => if b y = a x then 0 else A y x

omit [DecidableEq Y] in
theorem dropped_eq (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) :
    act (dropped A a b) = act A - oneFilter a b (act A) := by sorry

theorem dropped_bound (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1))
    (he : 0 ≤ e) (h : Bound A a b e) : ‖act (dropped A a b)‖^2 ≤ e := by sorry

theorem filter_step (A : Matrix Y X ℂ) (a : ℕ → X → Fin (k+1))
    (b : ℕ → Y → Fin (k+1)) (n : ℕ) (he : 0 ≤ e) (h : Bound A (a n) (b n) e) :
    ‖filters a b n (act A) - filters a b (n+1) (act A)‖^2 ≤ e := by sorry

omit [DecidableEq Y] in
theorem filter_formula (A : Matrix Y X ℂ) (a : ℕ → X → Fin (k+1))
    (b : ℕ → Y → Fin (k+1)) (n : ℕ) (ψ : Words X) (y : Y) :
    filters a b n (act A) ψ y = ∑ x, if ∀ i < n, a i x = b i y then A y x * ψ x else 0 := by sorry

omit [DecidableEq Y] in
theorem filter_relation (A B : Matrix Y X ℂ) (a : ℕ → X → Fin (k+1))
    (b : ℕ → Y → Fin (k+1)) (n : ℕ) (s : X → ℝ) (v : Y → ℝ)
    (h : ∀ p y, (∀ i < n, a i p = b i y) → v y • A y p = s p • B y p) (ψ : Words X) :
    RowCut.diagonal v (filters a b n (act A) ψ) =
      filters a b n (act B) (RowCut.diagonal s ψ) := by sorry

omit [DecidableEq X] [DecidableEq Y] in
theorem single_error {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {d r K N : ℕ}
    {A B : Words X →L[ℂ] Words Y} (h : RowCut.Comparison q d r K N A B) :
    ‖A-B‖ ≤ (2*K*((r:ℝ)+1)+4*N)*Real.sqrt (q^d/(1-q)) := by sorry

end FourierSchur.CutLaw

end
end

-- Cut Width Parts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The excess and capped diagrams in the width argument, and their
normalized first-block marginal. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthParts
open Tableaux HeckeTensor HeckeCharacter HeckePrefix HeckeEncoding Matrix
open HeckeInitialTrace (density density_trace traceSuffix_apply)
open CutWidthJoint
open HighestWeight (shapeWeight shapeWeight_antitone)
open AlphabetRestriction (lengths includeWord)
variable {d m k n : ℕ} {t : ℝ}

/-- Decompose every allowed partition, including an empty excess or
an empty capped part. The two components have a joint summand of the
original type at every positive deformation parameter. -/
theorem excess_copy (s : Shape m) (hs : height s ≤ d) (v : ℕ) :
    ∃ k n : ℕ, k+n = m ∧
      ∃ (a : Shape k) (b : Shape n) (c : Shape (k+n)), height a ≤ d ∧ height b ≤ d ∧
      height c ≤ d ∧ lengths c = lengths s ∧
      (∀ i, lengths a i = lengths s i - v) ∧
      (∀ i, lengths b i = min v (lengths s i)) ∧ width b ≤ v ∧
      ∀ (t : ℝ), 0 < t → ∀ P : SYT a, ∀ Q : SYT b, joint d t P Q c ≠ 0 := by sorry

open ThresholdPullback (appendWords)
open HeckeInitialTrace (traceSuffix_star character_eq)
open PrefixContents (traceSuffix_trace)
open ResidualTrace (select)

theorem parallel_pull_entry (X : Mat k d) (Y : Mat (k+n) d) (x : Word k d)
    (z : Word n d) (w : Word (k+n) d) :
    (parallel X (1 : Mat n d) * Y) (Fin.append x z) w =
      ∑ i : Word k d, X x i * Y (Fin.append i z) w := by sorry

theorem parallel_pull (X : Mat k d) (Y : Mat (k+n) d) :
    traceSuffix k n (parallel X (1 : Mat n d) * Y) = X * traceSuffix k n Y := by sorry

variable {a : Shape k} {b : Shape n} {s : Shape (k+n)}

def weighted (d : ℕ) (t : ℝ) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) : Mat (k+n) d :=
  D (k+n) (powers t) * joint d t P Q s

theorem joint_lift (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    ∃ A : Blocks (k+n), lift (k+n) d t A = joint d t P Q s := by sorry

theorem weighted_star (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    (weighted d t P Q s)ᴴ = weighted d t P Q s := by sorry

theorem prefix_action (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    lift k d t (unit P P) * traceSuffix k n (weighted d t P Q s) =
      traceSuffix k n (weighted d t P Q s) := by sorry

theorem marginal_scalar (d : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    ∃ z : ℂ, traceSuffix k n (weighted d t P Q s) = z • density d t P := by sorry

theorem weighted_trace (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) :
    (weighted d t P Q s).trace = (Z s (principal t d) : ℂ) := by sorry

/-- The whole reduced density matrix of the first block, normalized by the
partition function of the joint summand. -/
theorem normalized_marginal (ht : 0 < t) (ha : height a ≤ d) (hb : height b ≤ d)
    (hs : height s ≤ d) (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (P : SYT a) (Q : SYT b) :
    (Z s (principal t d) : ℂ)⁻¹ • traceSuffix k n (weighted d t P Q s) =
      (Z a (principal t d) : ℂ)⁻¹ • density d t P := by sorry

theorem restrict_density {r : ℕ} (hr : r ≤ d) (ht : 0 < t) (P : SYT a) (x y : Word k r) :
    density d t P (includeWord (Fin.castLE hr) x) (includeWord (Fin.castLE hr) y) =
      density r t P x y := by sorry

/-- The probability that every first-block symbol is in the low alphabet
is the ratio in (5.8), also when the block is empty. -/
theorem low_probability {r : ℕ} (hr : r ≤ d) (ht : 0 < t)
    (ha : height a ≤ d) (hb : height b ≤ d) (hs : height s ≤ d)
    (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d) (P : SYT a) (Q : SYT b) :
    let X := (Z s (principal t d) : ℂ)⁻¹ • traceSuffix k n (weighted d t P Q s)
    (X.submatrix (includeWord (Fin.castLE hr)) (includeWord (Fin.castLE hr))).trace =
      ((Z a (principal t r) / Z a (principal t d) : ℝ) : ℂ) := by sorry

open AlphabetRestriction (lengths_mono lengths_zero Z_principal)
open CutWidthProjection (size_eq width_first)

/-- The actual excess tableau has the required height bound. -/
theorem excess_short {M v : ℕ} (hpos : 0 < d) (hs : height s ≤ d) (hm : k+n ≤ M)
    (hv : width s ≤ v ∨ 2*M ≤ d*v) (he : ∀ i, lengths a i = lengths s i - v) :
    2 * height a < d := by sorry

/-- Failure of low support in the first block, for the normalized
density of the actual joint projection. -/
theorem exception {r M v : ℕ} (hr : r ≤ d) (hlarge : 3*d ≤ 4*r)
    (hpos : 0 < d) (ht : 1 < t) (ha : height a ≤ d) (hb : height b ≤ d) (hs : height s ≤ d)
    (hsum : shapeWeight s d = shapeWeight a d + shapeWeight b d)
    (hm : k+n ≤ M) (hv : width s ≤ v ∨ 2*M ≤ d*v) (he : ∀ i, lengths a i = lengths s i - v)
    (P : SYT a) (Q : SYT b) :
    let X := (Z s (principal t d) : ℂ)⁻¹ • traceSuffix k n (weighted d t P Q s)
    1 - ((X.submatrix (includeWord (Fin.castLE hr)) (includeWord (Fin.castLE hr))).trace).re ≤
      (M:ℝ) * (t⁻¹^2)^((d+3)/4) := by sorry

end FourierSchur.CutWidthParts

end
end

-- Init Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.3. The squared norm of a difference from its positive diagonal overlap -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitNorm
open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
variable {A B : Matrix Y X ℂ} {c : X → ℝ}

omit [Fintype X] in
theorem gram (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (h : Aᴴ * B = Matrix.diagonal fun x => (c x : ℂ)) :
    (A - B)ᴴ * (A - B) = Matrix.diagonal fun x => ((2*(1-c x):ℝ) : ℂ) := by sorry

theorem estimate (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (h : Aᴴ * B = Matrix.diagonal fun x => (c x : ℂ))
    {δ : ℝ} (hd : 0 ≤ δ) (hc : ∀ i, 1 - δ ≤ c i) :
    ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ 2 * δ := by sorry

theorem right_isometry {Z : Type} [Fintype Z] [DecidableEq Z] (A : Matrix Y X ℂ)
    (U : Matrix X Z ℂ) (hu : Uᴴ * U = 1) :
    ‖(A * U).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by sorry

end FourierSchur.InitNorm

end
end

-- Shear End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3 with physical preparation, vacuum and decoding

One fixed circuit works on every promised control and arbitrary finite
references. Its input and target are vectors in the full physical space.
The occupied slots and the vacuum slots share one array encoder.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.ShearEnd

open Model Matrix
open ShearGatesWords (Block)
open ShearGatesReference ShearGatesNumbers ShearGatesPhysical
open ShearGatesDecode (lift sandwich)
open ShearGatesHorner ShearGatesAccuracy ShearGatesBudget
open ShearEndAction ShearEndWires ShearEndAggregate ShearEndEncoder ShearEndRegister
open ShearEndCircuit ShearEndBudget
open scoped Matrix.Norms.L2Operator

variable {n p κ l d : ℕ} {A c L K τ : ℝ}

/-- Physical inputs include all zero registers. The two conclusions
compare the forward and reversed gate lists to the two ideal states. -/
def Implements (κ l : ℕ) (promise : Block n p → Mat n → Prop)
    (cost ε : ℝ) : Prop :=
  ∃ t a : ℕ, ((widthAll n p κ t + a : ℕ):ℝ) ≤ cost ∧
    ∃ C : Circuit (widthAll n p κ t + a),
      (C.length:ℝ) ≤ cost ∧ ((dagger C).length:ℝ) ≤ cost ∧
    ∀ (U : Block n p → Mat n) (R : Type) [Fintype R] (μ : R → Block n p → ℂ),
      (∑ r, ∑ h, ‖μ r h‖^2 = 1) → (∀ r h, μ r h ≠ 0 → promise h (U h)) →
    ∀ x : R → Block n p → Coeff n,
      (∀ r h, μ r h ≠ 0 → ∑ j ∈ cutoff n l, ‖x r h j‖^2 = 1) →
      let v := registered κ t a (cutoff n l) μ x
      let w := registered κ t a (cutoff n l) μ (output l U x)
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖lift C v - w‖ ≤ ε ∧ ‖lift (dagger C) w - v‖ ≤ ε

theorem reverse {R : Type} [Fintype R] {m : ℕ}
    (C : Circuit m) (v w : ShearGatesTensor.Joint R m) :
    ‖lift (dagger C) w - v‖ = ‖lift C v - w‖ := by sorry

theorem compose (hτ : Rank.omega < τ) (hK : 0 < K)
    (hn : 1 ≤ n) (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hk : threshold A c * L ≤ (κ:ℝ))
    {F : Block n p → Mat n} {promise : Block n p → Mat n → Prop}
    (hF : Physical (2*κ) F (budget K τ n p κ))
    (hU : ∀ h V, promise h V → V ∈ unitaryGroup (Fin n) ℂ ∧
      ‖F h - V‖ ≤ Grid.spacing (2^(2*κ)) ^ 2) :
    Implements κ l promise (bound (constant K) τ n p κ) (Real.exp (-A*L)) := by sorry

theorem supplied (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Implements (n:=n) (p:=p) κ l (ShearGates.Supplied κ d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by sorry

theorem lemma_E_3 (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Implements (n:=n) (p:=p) κ l (ShearGates.Hamiltonian d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by sorry

end FourierSchur.ShearEnd

end
end

-- C Build Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Select the three coefficient blocks of each row under quantum
bit and unknown-site controls, with clean reversible workspace. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildCoherent
open CBuildBase CBuild CBuildLists COneLaw BitCircuit RoutingCircuit
open CTwoSystem (precision)
open Model NandCompiler FanInTwo
variable {m L : ℕ}

abbrev Flags (m : ℕ) := (Fin m → Bool) × (Fin m → Bool)
abbrev Input (m L : ℕ) := RawInput m L × Flags m
abbrev Table (m L : ℕ) := CTwoPack.Output m L × Flags m
abbrev Block (L : ℕ) := CTwoRound.M (Lane L) (precision L)
abbrev Output (m L : ℕ) := Fin m → Block L × Block L × Block L

def row (i : Fin m) (x : Table m L) : Block L × Block L × Block L :=
  let u := x.1 i
  (if x.2.2 i then u.1 else if x.2.1 i then u.2.2.1 else u.2.1,u.2.2.2)

def generate (m L : ℕ) (x : Input m L) : Output m L :=
  fun i => row i (packed m L x.1,x.2)

theorem row_cost (i : Fin m) (L : ℕ) :
    HasCost (fun x : Table m L => row i x) (width (Block L)*3 + width (Block L)*3) := by sorry

def blockBits : Polynomial ℕ :=
  let r : Polynomial ℕ := 3+2*((Polynomial.X+1)*3+1)*(100*Polynomial.X+1)
  r*(r*(400000*Polynomial.X^2+4))

def budget : Polynomial ℕ := packedBudget + (blockBits*3 + blockBits*3)

theorem width_eq (L : ℕ) : width (Block L) = blockBits.eval L := by sorry

theorem input_width (m L : ℕ) : width (Input m L) = m * (2*(L+2)+4) := by sorry

theorem output_width (m L : ℕ) : width (Output m L) = m * (3*blockBits.eval L) := by sorry

theorem generate_cost (m L : ℕ) :
    HasCost (generate m L) (m * budget.eval L) := by sorry

theorem generated {n : ℕ} (s : Lists m n) (L : ℕ) (p : Fin m → Bool)
    (U : Finset (Fin m)) (i : Fin m) :
    let A := CTwoBase.band (packed m L (encoded s L))
    let z := generate m L (encoded s L,p,fun j => decide (j ∈ U)) i
    CTwoRound.decode z.1 = CTwoSystem.diagonal A p U i ∧
      CTwoRound.decode z.2.1 = A.lo i ∧ CTwoRound.decode z.2.2 = A.hi i := by sorry

theorem coherent (m L : ℕ) :
    ∃ g : Bits (width (Input m L)) → Bits (width (Output m L)),
      (∀ x, g (code x) = code (generate m L x)) ∧
      ∃ u, u ≤ 16*(m*budget.eval L) ∧
      ∃ c : Circuit (width (Input m L)+width (Output m L)+u),
        c.length ≤ 192*(m*budget.eval L) + width (Output m L) ∧
        Bennett.BothWays c (xorPerm g) ∧
        ∀ C : Submodule ℂ (Space (width (Input m L)+width (Output m L))),
          CleanImplements c C ((quantum (xorPerm g)).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by sorry

end FourierSchur.CBuildCoherent

end
end

-- C Build Theorem
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. End-to-end statement for the computed coefficients, with
restriction to any individual list, blank padding, and coherent evaluation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildTheorem
open CBuild CBuildBase CBuildLists CBuildBand CBuildValues CBuildBlank
open Interpolation COneLaw CFourSystem CFourPrincipal CFourRoute
open CFourSlots CFourCoeff CFourTransfer CFourKernel
open Matrix Finset
variable {m n L : ℕ} (s : Lists m n)

def system (L : ℕ) := CTwoBase.band (packed m L (encoded s L))

theorem update (L : ℕ) (p q : Bits m) (U V : Finset (Fin m)) (k : Fin m)
    (h : ∀ i ≠ k, p i = q i ∧ (i ∈ U ↔ i ∈ V)) (i j : Fin m) (hij : i ≠ k ∨ j ≠ k) :
    CTwoSystem.entry (system s L) p U i j = CTwoSystem.entry (system s L) q V i j := by sorry

theorem width (m L : ℕ) :
    BitCircuit.width (CTwoPack.Output m L) =
    m * (5 * (CFour.width L * (CFour.width L * (400000*L^2+4)))) := by sorry

def embed (L : ℕ) (b : Fin s.count) (J : Finset (Fin (s.len b))) :
    CFour.Vars J L → Fin m × Lane L :=
  fun x => let y := (fiber J).symm x; (s.ix ⟨b,y.1.val⟩,y.2)

theorem block (hN : 32*n ≤ 2^L) (p : Bits m) (U : Finset (Fin m))
    (b : Fin s.count) (J : Finset (Fin (s.len b))) :
    (original (system s L) p U).submatrix (embed s L b J) (embed s L b J) =
      CBuildModel.matrix (sites s hN b) (weights (slice s L b)) J (s.read p b) (cut s U b) := by sorry

def approx (hN : 32*n ≤ 2^L) (b : Fin s.count) : Output (s.len b) :=
  CBuildModel.output (sites s hN b) (weights (slice s L b))

theorem error (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    EuclideanLE (approx s hN b - E (s.nodes b) (shiftScale (size L))) (1/size L^80) := by sorry

theorem equations (hN : 32*n ≤ 2^L) (p : Bits m) (U : Finset (Fin m))
    (b : Fin s.count) (J : Finset (Fin (s.len b))) (hJ : Interval J) :
    (original (system s L) p U).submatrix (embed s L b J) (embed s L b J) *
      fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (approx s hN b))
        (CFourRoute.P (plan (sites s hN b) (Deg L)) J * inject (sites s hN b) J)) =
      fromRows (restricted (selected (s.read p b) (cut s U b) (approx s hN b)) J) 0 := by sorry

theorem pad (hN : 32*n ≤ 2^L) {k : ℕ} (e : Fin m → Fin k) (he : StrictMono e)
    (p : Bits m) (U : Finset (Fin m)) (J : Finset (Fin k)) (hJ : Interval J) :
    Bounds (restrict (enlarged e (original (system s L) p U)) J) (CTwoSystem.scale L) := by sorry

theorem lemma_C_4 (hN : 32*n ≤ 2^L) :
    BitCircuit.HasCost (packed m L) (m * packedBudget.eval L) ∧
    Fintype.card (Lane L) = CFour.width L ∧
    BitCircuit.width (CTwoPack.Output m L) =
      m * (5 * (CFour.width L * (CFour.width L * (400000*L^2+4)))) ∧
    (∀ p U, Tridiagonal (original (system s L) p U)) ∧
    (∀ p U J, Interval J →
      Bounds (CTwoSystem.full (system s L) p U J) ((2:ℝ)^(7500*L^2))) ∧
    (∀ b, EuclideanLE (approx s hN b - E (s.nodes b) (shiftScale (size L))) (1/size L^80)) ∧
    (∀ p U b (J : Finset (Fin (s.len b))), Interval J →
      (original (system s L) p U).submatrix (embed s L b J) (embed s L b J) *
        fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (approx s hN b))
          (CFourRoute.P (plan (sites s hN b) (Deg L)) J * inject (sites s hN b) J)) =
        fromRows (restricted (selected (s.read p b) (cut s U b) (approx s hN b)) J) 0) := by sorry

end FourierSchur.CBuildTheorem

end
end

-- C Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma C.2. A fixed Boolean computation of the conditional probabilities

The site count and bit widths fix the circuit. List lengths, all boundary flags
and the input coordinates are data. The current output is produced before the
next bit is read. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace FourierSchur.CTwo
open COneLaw BitCircuit RoutingCircuit

def budget : Polynomial ℕ := CBuild.packedBudget + CTwoComplexity.budget

theorem polynomial : ElementarySize.IsPolynomial (fun L => budget.eval L) := by sorry

theorem lemma_C_2 {m n L : ℕ} (hN : 32*n ≤ 2^L) :
    CTwoResult (fun x : Lists m n => CBuildLists.encoded x L)
      (fun x => COneLaw.cond x (2^L)) L (budget.eval L) := by sorry

end FourierSchur.CTwo

end
end

-- Small Probability Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Compile the full table in batches of one output column. The
multiplication history for one addable corner is erased before computing
the next. Thus gate count is quadratic and workspace linear in the
corner capacity, up to polynomial factors in bit lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallProbability
open SmallCornersBits BitCircuit RoutingCircuit ElementaryBits
open scoped Classical
variable {k p : ℕ}

def divPrice (k p : ℕ) :=
  deltaPrice k + deltaPrice k + ElementaryRatio.divCharge (width k) p + (p+1)*2

def termPrice (k p : ℕ) := divPrice k p + 2 + (p+1)*3
def scorePrice (k p : ℕ) := 2 + cap k * (termPrice k p + multPrice p) + 2 + (p+1)*3

theorem quotient_cost (p : ℕ) (i j : Fin (cap k)) :
    HasCost (fun z : Data k => quotient p (z.1 i) (z.2 j) (z.1 (skip i j)))
      (divPrice k p) := by sorry

theorem term_cost (p : ℕ) (i j : Fin (cap k)) :
    HasCost (fun z : Data k => term p z i j) (termPrice k p) := by sorry

theorem fold_cost (p : ℕ) (i : Fin (cap k)) (l : List (Fin (cap k))) :
    HasCost (fun z : Data k => fold p (term p z i) l)
      (2 + l.length * (termPrice k p + multPrice p)) := by sorry

theorem score_cost (p : ℕ) (i : Fin (cap k)) :
    HasCost (fun z : Data k => out k p z i) (scorePrice k p) := by sorry

theorem table (k p : ℕ) :
    SmallBatch.Realizes (out k p) (16 * scorePrice k p)
      (cap k * (192 * scorePrice k p + (p+1))) := by sorry

end FourierSchur.SmallProbability

end
end

-- Rect FJ Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. One width-restricted Fourier call on all retained lengths -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable
open RectRegisters (Branch)
variable {n d v : ℕ} {g η : ℝ}

theorem joint (hη : 0 ≤ η) (hf : (narrow Main.data n v).has g η) :
    Routed (fun a : UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) g η := by sorry

theorem execute (hη : 0 ≤ η) (hf : (narrow Main.data n v).has g η) (d : ℕ) :
    Routed (fun a : UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) g η := by sorry

end FourierSchur.RectFJ

end
end

-- Small Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The two physical codes for one induction step. Surjectivity
onto all valid labels is essential for reflecting about the code. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl Model Control BitCircuit
open SmallValid (label Label)
open scoped Classical InnerProductSpace
variable {k : ℕ}

abbrev Vec (k : ℕ) := EuclideanSpace ℂ (Perm k)
abbrev before (k : ℕ) := registers k + width (Label k)
abbrev after (k : ℕ) := width (Label (k+1))

theorem source_onto (z : Digit k → FourierLabel k → ℂ) :
    ∃ x : Vec (k+1), source x = z := by sorry

theorem sum_transform (x y : Perm k → ℂ) :
    transform (x+y) = transform x + transform y := by sorry

theorem scale_transform (c : ℂ) (x : Perm k → ℂ) :
    transform (c • x) = c • transform x := by sorry

def fourier (k : ℕ) : Vec k →ₗᵢ[ℂ] Space (width (Label k)) where
  toFun x := input (transform x)
  map_add' x y := by
    change input (transform (x.ofLp + y.ofLp)) = _
    simp only [sum_transform,input,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    change input (transform (c • x.ofLp)) = c • input (transform x)
    simp only [scale_transform,input,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  norm_map' x := by
    change ‖input (transform x)‖ = ‖x‖
    rw [input_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact transform_norm _

def layerInput (k : ℕ) (x : Vec (k+1)) : Space (before k) :=
  SchurControl.store off (fun d => input (source x d))

theorem first_add (k : ℕ) (x y : Vec (k+1)) :
    layerInput k (x+y) = layerInput k x + layerInput k y := by sorry

theorem first_smul (k : ℕ) (c : ℂ) (x : Vec (k+1)) :
    layerInput k (c • x) = c • layerInput k x := by sorry

theorem first_norm (k : ℕ) (x : Vec (k+1)) : ‖layerInput k x‖ = ‖x‖ := by sorry

def first (k : ℕ) : Vec (k+1) →ₗᵢ[ℂ] Space (before k) where
  toFun := layerInput k
  map_add' := first_add k
  map_smul' := first_smul k
  norm_map' := first_norm k

theorem first_eq (x : Vec (k+1)) :
    first k x = ∑ d, tagged (off d) (input (source x d)) := by sorry

theorem fourier_eq (x : Vec k) : fourier k x = input (transform x) := by sorry

end FourierSchur.SmallLayer

end
end

-- Tensor Bill Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Identification with the actual two-shuffle circuit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorBill
open GateBounds (bits)
open TensorCall (Header)

theorem compression_eq (l a : ℕ) (δ : ℝ) :
    compression l a δ = TensorCompress.cost (Header l) l a δ := by sorry

theorem pass_eq (l a : ℕ) (δ : ℝ) :
    pass l a δ =
      100000*l*(bits a+1) + TensorCompress.cost (Header l) l a δ +
        2000000000000*a^2*(bits a+1)^3 + 600*TensorRows.budget a := by sorry

theorem fee_eq (l a : ℕ) (δ : ℝ) :
    fee l a δ =
      2*(100000*l*(bits a+1) + TensorCompress.cost (Header l) l a δ +
        2000000000000*a^2*(bits a+1)^3 + 600*TensorRows.budget a) := by sorry

end FourierSchur.TensorBill

end
end

-- Tensor Encode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. One physical encoder from symmetric words to count registers -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TensorPayload
open Model BitCircuit NandCompiler TensorPad GateBounds
open TensorCall (header)
open SchurFront (VariableInput)
open scoped Classical
variable {l a : ℕ} [NeZero l] [NeZero a] {δ : ℝ}

def key (t : T l a) := header t.val

theorem header_inj : Function.Injective (@key l a _) := by sorry

theorem trim (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (TensorTwo.target (key (l:=l)) (tag ha) f) (registers ha)
      (2000000000000*a^2*(bits a+1)^3) := by sorry

theorem encode (ha : 2 ≤ a) (hl : l ≤ a^2) (he : 0 < δ) (he' : δ ≤ 1/10) :
    RoutedBoth (TensorCall.encoded (l:=l) ha) (numbers ha) (TensorBill.pass l a δ) (δ+δ) := by sorry

end FourierSchur.TensorPayload

end
end
