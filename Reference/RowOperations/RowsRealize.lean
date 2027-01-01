import Reference.AlphabetCircuits.DensePair
import Reference.SchurTransform.LabelConversion
import Reference.Uniformity.LetterEncoding
import Reference.Foundations.GateBounds
import Reference.QueryCircuits.QueryKeyCost
import Reference.Hecke.InitialState
import Reference.QueryCircuits.QueryScanSort
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Encodings.RectCorner
import Reference.Fourier.CosetCircuits
import Reference.CircuitPrimitives.SmallAmplify
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.RepresentationTheory.YoungClassification
import Reference.Discretization.GridGroverInput
import Reference.MainResults.TransformDefinitions
import Reference.RepresentationTheory.SchurEncoding
import Reference.CircuitPrimitives.CapacityInput
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.Interactions.ApproximateDesigns
import Reference.Arithmetic.ConditionalProbabilities
import Reference.SchurTransform.MultisetShuffles
import Mathlib.Data.Nat.Factorial.BigOperators
import Reference.Interactions.PhaseLogarithm
import Reference.SchurTransform.TrimmingCost
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.DyadicFlag

-- Rows Realize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Recovering both standard tableaux from the two row words in Lemma 5.6

The column of a step is the number of earlier visits to its row.
Prefix monotonicity ensures that the resulting order respects the
partial order of the cells. Row and column numbers start at zero.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RowsRealize
open Tableaux HeckeEncoding
open BottomSort (rowAt)
open PathMarginals (turn)
open AlphabetRestriction (lengths)
open Finset

variable {k d : ℕ} {s : Shape k}

def count (w : Fin k → ℕ) (f i : ℕ) : ℕ :=
  (univ.filter fun j => j.val < f ∧ w j = i).card

def row (p : Labels k d) (b : Bool) (i : Fin k) : ℕ :=
  rowAt (turn b p).2.1 i

theorem row_lt (p : Labels k d) (b : Bool) (j : Fin k) : row p b j < d := by sorry

theorem count_eq (p : Labels k d) (b : Bool) (f i : ℕ) :
    count (row p b) f i = CutLaw.input f b p i := by sorry

theorem count_full (T : SYT s) : count (rowAt T) k = lengths s := by sorry

theorem rowAt_injective : Function.Injective (rowAt (s := s)) := by sorry

theorem ext {p q : Labels k d} (h : row p = row q) : p = q := by sorry

/-- The n-th occurrence in a row is assigned the next free column there. -/
theorem count_step (w : Fin k → ℕ) (i : Fin k) {f : ℕ} (h : i.val < f) :
    count w i.val (w i) < count w f (w i) := by sorry

theorem shape_for (w : Fin k → ℕ) (hd : ∀ j, w j < d) (ho : Antitone (count w k)) :
    ∃ s : Shape k, height s ≤ d ∧ ∀ i : Fin d, HighestWeight.shapeWeight s d i = count w k i := by sorry

theorem realize_one (w : Fin k → ℕ) (hd : ∀ j, w j < d)
    (ho : ∀ f, Antitone (count w f))
    (hs : ∀ i : Fin d, HighestWeight.shapeWeight s d i = count w k i) :
    ∃ T : SYT s, rowAt T = w := by sorry

/-- Yamanouchi words with matching final counts describe tableau pairs. -/
theorem realize (w : Bool → Fin k → ℕ) (hd : ∀ b j, w b j < d)
    (ho : ∀ b f, Antitone (count (w b) f)) (he : count (w false) k = count (w true) k) :
    ∃ p : Labels k d, row p = w := by sorry

theorem count_antitone (p : Labels k d) (b : Bool) (f : ℕ) :
    Antitone (count (row p b) f) := by sorry

theorem count_final (p : Labels k d) (b : Bool) : count (row p b) k = lengths p.1.val := by sorry

theorem characterization (w : Bool → Fin k → ℕ) :
    (∃! p : Labels k d, row p = w) ↔
      (∀ b j, w b j < d) ∧ (∀ b f, Antitone (count (w b) f)) ∧
      count (w false) k = count (w true) k := by sorry

end FourierSchur.RowsRealize

end
end

-- Row Halving Scale Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A routed implementation with charges on the **same** circuit.
The error is measured after embedding both vectors in the full physical
space, including any clean ancillary registers. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical
variable {X : Type} {n m k R : ℕ} {δ ε B C : ℝ} {lib : Library} {l u : List ℕ}
  {x : X → Space n} {y : X → Space m} {z : X → Space k}

def Trace (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (l : List ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
    Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

structure TracedMove (lib : Library) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (l : List ℕ) : Prop where
  iso : ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
    ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖
  circuit : ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
    Billed (Extended lib) c g l ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
      ‖run c (ReachPad hn (∑ i, a i • x (f i))) - ReachPad hm (∑ i, a i • y (f i))‖ ≤
        δ * ‖∑ i, a i • x (f i)‖

theorem TracedMove.move (h : TracedMove lib x y B δ l) (hr : Priced lib R) :
    RectShift.Move x y (B + ((squares l*R:ℕ):ℝ)) δ := by sorry

namespace Trace

theorem local_gates (lib : Library) (h : Routed x y B δ) : Trace lib x y B δ [] := by sorry

theorem mono (h : Trace lib x y B δ l) (hB : B ≤ C) (he : δ ≤ ε) :
    Trace lib x y C ε l := by sorry

theorem both (h : Trace lib x y B δ l) :
    ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
      Billed (Extended lib) c g l ∧ Billed (Extended lib) (dagger c) g l.reverse ∧
      (∀ R, Priced lib R → c.length ≤ g+squares l*R ∧
        (dagger c).length ≤ g+squares l.reverse*R) ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
        ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ := by sorry

theorem symm (h : Trace lib x y B δ l) : Trace lib y x B δ l.reverse := by sorry

theorem trans (h : Trace lib x y B δ l) (h' : Trace lib y z C ε u) :
    Trace lib x z (B+C) (δ+ε) (l++u) := by sorry

end Trace
end FourierSchur.RowHalvingScale

end
end

-- Shear End Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, normalized inputs and coherent occupation preparation

The controlled preparation only acts on the occupation wires and its
workspace. The reference and Hamiltonian index each label an orthogonal
block. No factor depending on either dimension enters the error.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ShearEndRegister

open Model Control GridFlagAux Finset BitCircuit CountLayout
open ExactThree (zeroBits ket ket_norm)
open ShearGatesWords (Block)
open ShearGatesReference ShearGatesNumbers ShearGatesPhysical
open ShearEndWires ShearEndLayout ShearEndAggregate ShearEndEncoder
open ShearGatesTensor (Joint)
open ShearGatesDecode (lift)
open LinearOccupationArray (N B)
open scoped Classical

variable {R : Type} [Fintype R] {n p κ t a : ℕ} {δ : ℝ}

theorem start_norm (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) :
    ‖start κ t s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 := by sorry

def registered (κ t a : ℕ) (s : Finset (Levels n))
    (μ : R → Block n p → ℂ) (x : R → Block n p → Levels n → ℂ) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => clean _ a (register κ t s (μ r) (x r)))

theorem norm_one (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖registered κ t a s μ x‖ = 1 := by sorry

def activeLayout (n p κ t a : ℕ) :
    Layout (widthAll n p κ t + a) (size n p (2*κ)) (t + B (modes n) + a) :=
  logical (d:=N (modes n) κ) (w:=controlWidth n p) (arrange n p (2*κ)) t (B (modes n)) a

def staged (n p κ t a : ℕ) (v : R → Space (size n p (2*κ))) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => embed (activeLayout n p κ t a) (v r))

def prepareGate (n p κ t a : ℕ) (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t + a) :=
  insert (d:=N (modes n) κ) (t:=t) (b:=B (modes n)) (controlWidth n p) a J

theorem prepare_cost (J : Circuit (SumWidth n κ t)) :
    (prepareGate n p κ t a J).length = J.length := by sorry

theorem preparation (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (J : Circuit (SumWidth n κ t)) (hJ : Tested (κ:=κ) (t:=t) s δ J) (hδ : 0 ≤ δ)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖lift (prepareGate n p κ t a J) (registered κ t a s μ x) -
      staged n p κ t a (prepared (2*κ) s μ x)‖ ≤ δ := by sorry

end FourierSchur.ShearEndRegister

end
end

-- Tensor Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. A single precision schedule for all four calls and the shear -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAccuracy
open GateBounds ShearEndEncoder

theorem restrict {D : GateBounds.Data} {l a : ℕ} {g e : ℝ}
    (h : (full D l).has g e) : (short D l a).has g e := by sorry

theorem ratio {A b L : ℝ} (hb : 0 ≤ b) (hl : 1 ≤ L) :
    (b+1)*Real.exp (-(A+b)*L) ≤ Real.exp (-A*L) := by sorry

theorem precision {A L : ℝ} (hA : 0 < A) (hl : 1 ≤ L) :
    let δ := Real.exp (-(A+10)*L)
    0 < δ ∧ δ ≤ 1/10 ∧ Real.exp (-(A+12)*L) ≤ δ/3 ∧
    4*δ+(2*(δ+δ)+δ) ≤ Real.exp (-A*L) := by sorry

theorem scale (A c : ℝ) {L : ℝ} (hl : 1 ≤ L) :
    ∃ κ : ℕ, threshold A c * L ≤ κ ∧ (κ:ℝ) ≤ (threshold A c+1)*L := by sorry

end FourierSchur.TensorAccuracy

end
end

-- C Build Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Boolean composition of the two scans, site evaluators and
exact precision promotion to the elimination circuit. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.CBuild
open COneLaw CBuildBase CBuildLists CBuildBlocks BitCircuit
variable {m L : ℕ}

def compute (m L : ℕ) (q : Option Bool) (x : RawInput m L) : Band m L :=
  fun i => blocks L q (contexts m L x i)

def budget : Polynomial ℕ := CBuildLists.budget + CBuildBlocks.budget

theorem compute_cost (m L : ℕ) (q : Option Bool) :
    HasCost (compute m L q) (m * budget.eval L) := by sorry

def streams (m L : ℕ) (x : RawInput m L) : CTwoPack.Input m L :=
  (compute m L none x,compute m L (some false) x,compute m L (some true) x)

def packed (m L : ℕ) (x : RawInput m L) : CTwoPack.Output m L :=
  CTwoPack.pack (streams m L x)

def packedBudget : Polynomial ℕ := (budget + (budget + budget)) + CTwoPack.budget

theorem packed_cost (m L : ℕ) :
    HasCost (packed m L) (m * packedBudget.eval L) := by sorry

theorem choice (x : RawInput m L) (q : Option Bool) :
    CTwoPack.choose (streams m L x) q = compute m L q x := by sorry

end FourierSchur.CBuild

end
end

-- Small Probability Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Every entry of the actual integer score table is a directed
approximation. This includes all padding entries and diagrams with a
single possible extension. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallProbability
open Tableaux SmallFourier SmallCorner SmallCornersBits Finset
open SmallPrepare (Estimate precision)
open scoped Classical
variable {k p L : ℕ} {s : Shape k}

theorem term_lower (i : Up s) (j : Fin (cap k)) :
    Lower (term p (book s) (up s i) j) (model i j) 1 := by sorry

theorem fold_lower (i : Up s) (l : List (Fin (cap k))) :
    Lower (fold p (term p (book s) (up s i)) l) (l.map (model i)).prod
      (2*l.length) := by sorry

theorem table_lower (s : Shape k) (i : Fin (cap k)) :
    Lower (out k p (book s) i) (prob s i) (2*cap k) := by sorry

theorem estimate (s : Shape k) :
    Estimate (L:=L) (out k (precision L) (book s)) (prob s) := by sorry

theorem prepare (k L : ℕ) (h : cap k ≤ 2^L) :
    let a := fun s : Shape k => out k (precision L) (book s)
    ∃ t, t ≤ SmallPrepare.price (cap k) L ∧
      ∃ c : Model.Circuit (BitCircuit.width (SmallPrepare.Scores (cap k) L) +
        SmallPrepare.digits (cap k) + t),
      c.length ≤ SmallPrepare.price (cap k) L ∧
        ∃ f : Shape k → SmallPrepare.Addr (cap k) → ℂ,
        COneCost.Column a f t c ∧
          ∀ s, ∑ z, ‖f s z - (Real.sqrt (SmallPrepare.spread (prob s) z) : ℂ)‖^2 ≤
            (5*(cap k:ℝ)*COneError.scale L)^2 := by sorry

end FourierSchur.SmallProbability

end
end

-- Query Capacity Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. End-to-end clean routing from the original alphabet

These circuits prepare and erase the entire capacity input, including
all metadata used to route the modified payloads back. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit RoutingRecord LabelRankBits Model NandCompiler QueryPhysical
variable {n d w t K : ℕ}

def size (n d w : ℕ) := w+Nat.clog 2 d+Nat.clog 2 (2*n+1)+1
def fee (n d w K : ℕ) := rawFee n d w K (n*QueryScan.rate n w)

theorem coherent {X I : Type} [Fintype I] (hd : 0 < d)
    {key : Seq n d → QueryScan.Input n w} (hk : From (fun u => u) key K)
    (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (fun x => ∑ i, β x i • ket (join (time x i) (code (u x i))))
      (packedState (fun x i => records key (time x i) (u x i)) β) (fee n d w K) := by sorry

theorem erase {X I : Type} [Fintype I] (hd : 0 < d)
    {key : Seq n d → QueryScan.Input n w} (hk : From (fun u => u) key K)
    (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (packedState (fun x i => records key (time x i) (u x i)) β)
      (fun x => ∑ i, β x i • ket (join (time x i) (code (u x i)))) (fee n d w K) := by sorry

theorem join_bound {b : ℕ} (hn : 0 < n) (hb : b ≤ 2*size n d w) :
    joinCost n b ≤ n*(2000000*(size n d w)^3) := by sorry

theorem fee_bound (hn : 0 < n) (d w K : ℕ) :
    fee n d w K ≤ 192*K+n*(2000000000000*(size n d w)^3) := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Small Rows Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Three lookups per diagram return the row number plus one,
and the two row lengths at a drop. The extra key k is reserved for
rows with no drop and has payload zero. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup
open LabelConversion (idx digits Index)
open SmallValid (spanSize)
open SmallBatch (Realizes of_cost)
open scoped Classical
variable {k : ℕ}

def field (a : Option Bool) (x : Profile k) (j : Fin k) : Index k :=
  match a with
  | none => idx k (j.val+1)
  | some b => readRow x (if b then j.val+1 else j.val)

def stream (a : Option Bool) (x : Profile k) : Table (digits k) k :=
  indexed x (field a x)

def get (hk : 0 < k) (a : Option Bool) (x : Profile k) :=
  query hk (keys k) (stream a x)

theorem get_correct (hk : 0 < k) (a : Option Bool) (s : Shape k) :
    get hk a (profile s) = lookupValue s (field a (profile s)) := by sorry

def perRow (k : ℕ) :=
  2+2+(4*digits k+5) + (2+2) + (digits k+digits k)*3
def streamPrice (k : ℕ) := 2+k*rankStep k + k*perRow k
abbrev State (k : ℕ) := Profile k × (Fin (k+1) → Index k)

theorem field_cost (a : Option Bool) (j : Fin k) :
    HasCost (fun x : Profile k => field a x j) 2 := by sorry

theorem stream_cost (a : Option Bool) (k : ℕ) : HasCost (stream (k:=k) a) (streamPrice k) := by sorry

def fieldRoom (k : ℕ) := width (Table (digits k) k) +
  (16*streamPrice k + scratch k (digits k) (cap k))
def fieldPrice (k : ℕ) := 2*(192*streamPrice k+width (Table (digits k) k)) +
  price k (digits k) (cap k)

theorem get_cost (hk : 0 < k) (a : Option Bool) :
    Realizes (get hk a) (fieldRoom k) (fieldPrice k) := by sorry

end FourierSchur.SmallRows

end
end

-- Hodge Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (D.6). Signed complement on a normalized wedge

The column words need only give a valid rectangle. For the conventional
orientation use the increasing reference filling in each full column.
For the standard order-sum basis use increasing words on both halves.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeBasis
open RectSpec RectHodge Tableaux HodgeData
variable {k n v d : ℕ} {m : Word k v} {u : Word n v} {a y : Word k d} {b z : Word n d}
  {E : Type} [AddCommMonoid E] [Module ℂ E]

def column (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (G : Word k d → E) (z : Word n d) :=
  ∑ x, (kernel m u a b x z / (factor m u : ℂ)) • G x

theorem synthesize (m : Word k v) (u : Word n v) (a : Word k d) (b : Word n d)
    (G : Word k d → E) (f : Word n d → ℂ) :
    ∑ z, f z • column m u a b G z = ∑ x, hodge m u a b f x • G x := by sorry

theorem signed_column (hf : fills m u a b) (hz : fills m u y z)
    (G : Word k d → E) (p : Stab u) :
    sign p.val • column m u a b G (z ∘ p.val) =
      (kernel m u a b y z / scale u) • wedge m y G := by sorry

theorem D6 (hf : fills m u a b) (hz : fills m u y z) (G : Word k d → E) :
    wedge u z (column m u a b G) = kernel m u a b y z • wedge m y G := by sorry

end FourierSchur.HodgeBasis

end
end

-- Schur Wiring
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. One coherent coset front end for all lengths through n -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit GateBounds
open Coset (Sorted Perm fullJ)
open Tableaux (Word)
open CosetPad (pad sorted perm)
open scoped Classical

variable {n d : ℕ}

theorem keep_ket {a : ℕ} (k : Fin (n+1)) (y : Bits a) :
    keep k (ket y) = ket (join (code k) y) := by sorry

theorem start_eq (a : VariableInput n d) :
    wireStart a = ∑ k : Fin (n+1), ∑ x, a.val k x • ket (join (code k)
      ((SchurCode.code n (d+n)).input (pad (Nat.le_of_lt_succ k.isLt) x))) := by sorry

theorem end_eq (a : VariableInput n d) :
    wireEnd a = ∑ k : Fin (n+1), ∑ μ : Sorted k.val (Fin d), ∑ g : Perm k.val,
      fullJ (a.val k) μ g • ket (join (code k)
        (join (code (sorted (Nat.le_of_lt_succ k.isLt) μ).val)
          ((FourierCode.code n).input ⟨Fin.last n,perm (Nat.le_of_lt_succ k.isLt) g⟩))) := by sorry

theorem start (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (variableSource (n:=n) hd) wireStart (10000*overhead n d) := by sorry

def variableTarget (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k.val (Fin d), ∑ g : Perm k.val, fullJ (a.val k) μ g •
    ket (variableFrame k (sorted (Nat.le_of_lt_succ k.isLt) μ).val g)

theorem finish (n d : ℕ) (hn : 2 ≤ n) :
    Reach (wireEnd (n:=n) (d:=d)) variableTarget (90000*overhead n d) := by sorry

def wiringBudget (n d : ℕ) (δ : ℝ) :=
  budget n (d+n) δ + 100000*n*(Nat.clog 2 (d+n)+Nat.clog 2 (n+1)+1)

theorem wiring (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (variableSource hd) (fun a : VariableInput n d =>
      ∑ k : Fin (n+1), ∑ μ : Sorted k.val (Fin d), ∑ g : Perm k.val, fullJ (a.val k) μ g •
        ket (variableFrame k (sorted (Nat.le_of_lt_succ k.isLt) μ).val g))
      (wiringBudget n d δ) δ := by sorry

end FourierSchur.SchurFront

end
end

-- Rect FJ State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Coherent Schur synthesis and the padded input words -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds SchurFront RectRegisters
open scoped Classical
variable {n d v : ℕ}

abbrev UnitVec (n d v : ℕ) := {α : Branch n d v → ℂ // ∑ i, ‖α i‖^2 = 1}
abbrev All (n d : ℕ) := Σ k : Fin (n+1), SchurLabel k.val d

def regular (α : Branch n d v → ℂ) (l : All n d) : ℂ :=
  if h : width l.2.1 ≤ v then α ⟨l,h⟩ else 0

def amplitudes (α : Branch n d v → ℂ) (k : Fin (n+1)) (l : SchurLabel k.val d) :=
  regular α ⟨k,l⟩

theorem support (α : Branch n d v → ℂ) (k : Fin (n+1)) (l : SchurLabel k.val d)
    (h : ¬width l.1 ≤ v) : amplitudes α k l = 0 := by sorry

theorem expand {m : ℕ} (α : Branch n d v → ℂ) (p : ∀ k : Fin (n+1), SchurLabel k.val d → Space m) :
    (∑ i, α i • p i.val.1 i.val.2) = ∑ k, ∑ l, amplitudes α k l • p k l := by sorry

def words (α : Branch n d v → ℂ) (k : Fin (n+1)) := synthesis (amplitudes α k)

theorem words_norm (α : Branch n d v → ℂ) :
    ∑ k, ∑ x, ‖words α k x‖^2 = ∑ i, ‖α i‖^2 := by sorry

def input (α : UnitVec n d v) : VariableInput n d :=
  ⟨words α.val,(words_norm α.val).trans α.property⟩

theorem expand_src (hd : 2 ≤ d) (α : Branch n d v → ℂ) :
    (∑ i, α i • src hd i) = ∑ k, ∑ x, words α k x • ket (variableWord hd k x) := by sorry

theorem word_injective (hd : 2 ≤ d) :
    Function.Injective (fun i : VarWord n d => variableWord hd i.1 i.2) := by sorry

theorem norm_src (hd : 2 ≤ d) (α : Branch n d v → ℂ) :
    ‖∑ i, α i • src hd i‖^2 = ∑ i, ‖α i‖^2 := by sorry

def contents (n d : ℕ) : SchurVariable.R n d :=
  fun k μ => pad k μ.val

theorem contents_injective (k : Fin (n+1)) : Function.Injective (contents n d k) := by sorry

theorem contents_eq (k : Fin (n+1)) (μ : Coset.Sorted k.val (Fin d)) :
    contents n d k μ = (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val := by sorry

end FourierSchur.RectFJ

end
end

-- Small Cycle Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The controlled coset cycle. The gate count accumulates over the
k adjacent transpositions, the size of the scratch bank does not. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallCycleControl
open Tableaux SmallFourier SmallYoung Model Control BitCircuit
open scoped Classical
variable {k n B : ℕ} {X : Type}

theorem bank {x y : X → Space n} (h : Reach x y B) :
    ∃ c : Circuit (n+B), c.length ≤ B ∧ ∀ i, run c (clean n B (x i)) = clean n B (y i) := by sorry

abbrev Amps (k : ℕ) := Digit k → FourierLabel (k+1) → ℂ
abbrev wires (k : ℕ) := registers k + width (SmallValid.Label (k+1))
def budget (k p : ℕ) := charge k (fee (k+1) p)

def joint (z : Amps k) : Space (wires k) :=
  SchurControl.store off (fun d => input (z d))

def partialAction (i : Digit k) (z : Amps k) : Amps k :=
  fun d => action (partialCycle i d) (z d)

theorem energy (z : Amps k) :
    ‖joint z‖^2 = ∑ d, ‖input (z d)‖^2 := by sorry

theorem energy_eq (z : Amps k) : ‖joint z‖^2 = ∑ d, ∑ L, ‖z d L‖^2 := by sorry

theorem partial_norm (i : Digit k) (z : Amps k) :
    ‖joint (partialAction i z)‖ = ‖joint z‖ := by sorry

theorem start_action (z : Amps k) : partialAction (Fin.last k) z = z := by sorry

theorem finish_action (z : Amps k) : partialAction 0 z = fun d => action (cycle d) (z d) := by sorry

def updated (i : Fin k) (z : Amps k) : Amps k :=
  fun d => if d < i.succ then action (Equiv.swap i.castSucc i.succ) (z d) else z d

theorem advance_action (i : Fin k) (z : Amps k) :
    updated i (partialAction i.succ z) = partialAction i.castSucc z := by sorry

def edited (i : Fin k) (c s : BitVec (w (k+1)) → ℝ) (z : Amps k) (d : Digit k) :=
  if d < i.succ then image i.castSucc i.succ c s (z d) else input (z d)

theorem approximate {p : ℕ} {c s : BitVec (w (k+1)) → ℝ}
    (hr : Reflection (k:=k+1) c s (YoungRotation.B.eval (w (k+1)+(p+1)))) (i : Fin k) :
    Reach joint (fun z => SchurControl.store off (edited i c s z)) (budget k p) := by sorry

theorem edit_error (i : Fin k) (p : ℕ) (c s : BitVec (w (k+1)) → ℝ)
    (hc : ∀ x, |c x - YoungRotation.cosine x| ≤ ((2:ℝ)^(p+1))⁻¹)
    (hs : ∀ x, |s x - YoungRotation.sine x| ≤ ((2:ℝ)^(p+1))⁻¹)
    (z : Amps k) :
    ‖SchurControl.store off (edited i c s z) - joint (updated i z)‖ ≤
      ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by sorry

theorem single (i : Fin k) (p : ℕ) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ budget k p ∧
      ∀ z : Amps k, ‖run c (clean _ _ (joint z)) - clean _ _ (joint (updated i z))‖ ≤
        ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by sorry

end FourierSchur.SmallCycleControl

end
end

-- Small Erase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Exact success row with a binary padded digit. The extra bit is
also the scratch flag used by the controlled cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallErase
open Model NandCompiler Control GridAmplification Real
open SmallCycleControl (Digit bits registers off)
open SKTwoRotation (lo hi lo_ne_hi)
open UniformDigitCoin (join_eq)
open scoped Classical
variable {m k : ℕ}

def rounds (m : ℕ) := ⌈Real.sqrt ((2^m : ℕ) : ℝ)⌉₊
def amplitude (m : ℕ) := sin (angle (rounds m)) * (Real.sqrt 2)^m

theorem length_scale (m : ℕ) :
    Real.sqrt ((2^m : ℕ) : ℝ) = (Real.sqrt 2)^m := by sorry

theorem scale (m : ℕ) :
    1 ≤ rounds m ∧ (rounds m:ℝ) ≤ 2 * Real.sqrt ((2^m : ℕ):ℝ) ∧
      amplitude m ∈ Set.Icc (0:ℝ) 1 := by sorry

def tilt (m : ℕ) : Gate (m+1) :=
  ⟨1,.inl rfl,m,last m,COneRotation.rotate (arccos (amplitude m))⟩

theorem tilt_row (x : Bits m) :
    split (flat m 1) ((tilt m).act (ket (join x (zeros 1)))) (zeros 1) =
      (amplitude m : ℂ) • ket x := by sorry

theorem number_empty (m : ℕ) : BinaryQFT.number (zeros m) = 0 := by sorry

def digit (m : ℕ) : Circuit (m+1) :=
  [tilt m] ++ place (flat m 1) (BinaryQFT.transform m)

theorem digit_cost (m : ℕ) : (digit m).length ≤ 1 + (m^2+m) := by sorry

theorem digit_row (x : Bits m) :
    run (digit m) (ket (join x (zeros 1))) (join (zeros m) (zeros 1)) =
      (sin (angle (rounds m)) : ℂ) := by sorry

def blank (k : ℕ) : Bits (registers k) := join (zeros (bits k)) (zeros 1)

theorem row (d : Digit k) :
    run (digit (bits k)) (ket (off d)) (blank k) =
        (sin (angle (rounds (bits k))) : ℂ) := by sorry

end FourierSchur.SmallErase

end
end

-- Tensor Two
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Physical shuffles on the row and paired alphabets -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.TensorTwo
open Coset NandCompiler BitCircuit Model TensorBundle
open ShuffleRow TensorFiber
open scoped Classical
variable {X I A : Type} [Fintype I] [Encoding A] {l a d : ℕ} {δ : ℝ}

theorem runShuffle (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (q : I → A) (hq : Function.Injective q) (ψ : X → I → Row l d)
    (hn : ∀ x, ∑ i, ‖ψ x i‖^2 ≤ 1) :
    Routed (fun x => ∑ i, ∑ μ, ψ x i μ • ket (code (q i, μ.val)))
      (fun x => ∑ i, ∑ z, symmetric l (Fin d) (ψ x i) z • ket (code (q i,z)))
      (MultisetShuffle.budget l d δ) δ := by sorry

variable (q : I → A) (m : I → Tags l a) (f : X → I → Data l a → ℂ)

def start (x : X) :=
  ∑ i, ∑ y, f x i y • ket (code ((q i,y),(m i).val))

def middle (x : X) :=
  ∑ i, ∑ y, ∑ w, symmetric l (Fin (a+1)) (basis (m i) (f x i y)) w •
    ket (code ((q i,y),w))

def rotated (x : X) :=
  ∑ i, ∑ y, ∑ w, symmetric l (Fin (a+1)) (basis (m i) (f x i y)) w •
    ket (code (q i,scatter y w))

def target (x : X) :=
  ∑ i, ∑ μ, compress row val (m i) (f x i) μ • ket (code (q i,μ.val))

theorem first (hq : Function.Injective q) (ha : 2 ≤ a) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hn : ∀ x, ∑ i, ∑ y, ‖f x i y‖^2 ≤ 1) :
    Routed (start q m f) (middle q m f) (MultisetShuffle.budget l (a+1) δ) δ := by sorry

theorem second (hq : Function.Injective q) (ha : 2 ≤ a) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hn : ∀ x, ∑ i, ∑ y, ‖f x i y‖^2 ≤ 1) (hf : ∀ x i, TensorFiber.Fixed (m i) (f x i)) :
    Routed (rotated q m f) (target q m f) (MultisetShuffle.budget l ((a+1)*a) δ) δ := by sorry

end FourierSchur.TensorTwo

end
end

-- Schur Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equation (2.6) in the physical input layout of the Schur decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurBack
open Model NandCompiler BitCircuit Tableaux GateBounds
variable {n d K B : ℕ} {δ : ℝ}

abbrev UnitInput (n d : ℕ) :=
  {x : Word n d → ℂ // ‖load (SchurCode.code n d).input x‖ = 1}

abbrev Spectra (n d : ℕ) := Coset.Sorted n (Fin d) → Coset.Spectrum (SYT (k:=n))

def physical (μ : Coset.Sorted n (Fin d)) (L : FourierLabel n) :
    Space (BitCircuit.width (DecodeBridge.Input n d)) :=
  ket (join (BitCircuit.code μ.val) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

def assemble (n d : ℕ) : Spectra n d →ₗ[ℂ] Space (BitCircuit.width (DecodeBridge.Input n d)) where
  toFun x := ∑ μ : Coset.Sorted n (Fin d), ∑ L : FourierLabel n,
    x μ L.1 L.2.1 L.2.2 • physical μ L
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L _ => add_smul _ _ _
  map_smul' z x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply,smul_assoc]

def src (a : UnitInput n d) : Space (BitCircuit.width (DecodeBridge.Input n d)) :=
  ∑ μ : Coset.Sorted n (Fin d), ∑ L : FourierLabel n,
    CosetJoint.image a.val μ L.1 L.2.1 L.2.2 •
      ket (join (BitCircuit.code μ.val) ((FourierCode.code n).output ⟨Fin.last n,L⟩))

def dst (a : UnitInput n d) : Space (SchurCode.code n d).wires :=
  load (SchurCode.code n d).output (Canonical.transform a.val)

theorem column (l : SchurLabel n d) :
    assemble n d (CosetJoint.joint l) =
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
        physical (SchurBasis.μ l.2.1) ⟨l.1,T,l.2.2⟩ := by sorry

theorem src_image (a : UnitInput n d) :
    src a = ∑ l, Canonical.transform a.val l • assemble n d (CosetJoint.joint l) := by sorry

theorem norm_transform (a : UnitInput n d) :
    ‖WithLp.toLp 2 (Canonical.transform a.val)‖ = 1 := by sorry

/-! The decoder's final padding is precisely the leading-wire inclusion
of the Schur output register. -/

theorem width_eq (n d : ℕ) :
    (SchurCode.code n d).wires + DecodeBridge.gap n d =
      BitCircuit.width (DecodeBridge.Input n d) := by sorry

theorem fits (n d : ℕ) :
    (SchurCode.code n d).wires ≤ BitCircuit.width (DecodeBridge.Input n d) := by sorry

theorem padded_zeros {m k : ℕ} (e : m+k = BitCircuit.width (DecodeBridge.Input n d))
    (x : Bits m) :
    DecodeBridge.padded (n:=n) (d:=d) e x = Reach.leading (BitCircuit.width (DecodeBridge.Input n d)) x := by sorry

theorem padded_dst (a : UnitInput n d) :
    ReachPad (fits n d) (dst a) =
      ∑ l, Canonical.transform a.val l • ket (DecodeBridge.endCode l) := by sorry

theorem drop_padding (n d : ℕ) :
    Reach (fun a : UnitInput n d => ∑ l, Canonical.transform a.val l • ket (DecodeBridge.endCode l))
      dst (DecodeBridge.gap n d) := by sorry

/-! Section 3.1. The decoder acts on the whole joint Fourier image.
Its error is measured on normalized inputs to the Schur transform. -/

theorem src_expansion (a : UnitInput n d) :
    src a = ∑ l, Canonical.transform a.val l • DecodePhysical.src l := by sorry

theorem decoded (h : DecodePhysical.Decoded n d B δ) :
    Close (@src n d)
      (fun a => ∑ l, Canonical.transform a.val l • DecodePhysical.dst l) B δ := by sorry

def budget (n d K : ℕ) := DecodePhysical.budget n d K + DecodeBridge.gap n d

theorem back (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ) (hp : RefineCode.Prepared n d K δ) :
    Close (@src n d) dst (budget n d K) δ := by sorry

theorem gap_le (hn : 2 ≤ n) (d : ℕ) : DecodeBridge.gap n d ≤ CosetCode.sortCost n d := by sorry

theorem budget_le (hn : 2 ≤ n) (hd : 2 ≤ d) (K : ℕ) :
    budget n d K ≤ 5000000000*n*(Nat.clog 2 d)*(Nat.clog 2 n + 1)^3 + 4*K := by sorry

end FourierSchur.SchurBack

end
end

-- TM Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Polynomial-time numerical evaluation of every allowed word

The input is the requested precision, represented by the length of a bit
string, and a tagged list of library letters with their wire layouts.
The output encoding is the matrix of integer pairs used by the compiler.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation Library EffectiveLibraryBits SKEvaluateCore

theorem fast_initial (n : ℕ) :
    Fast (fun q : List Bool => initial n q.length) := by sorry

theorem fast_eval (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : SKCompiler.Access) (hy : SKCompiler.Reliable G Y) (hp : SKInput.Supplied G Y) :
    Fast (fun z : List Bool × TMList.Rows (TMLetter.Letter G n) =>
      SKCompiler.source Y n (z.2.vals.map TMLetter.Letter.g) z.1.length) := by sorry

theorem fast_and_accurate (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : SKCompiler.Access) (hy : SKCompiler.Reliable G Y) (hp : SKInput.Supplied G Y) :
    let f := fun z : Input G n =>
      SKCompiler.source Y n (z.2.vals.map TMLetter.Letter.g) z.1.length
    Fast f ∧ ∀ z : Input G n, Accurate (run (z.2.vals.map TMLetter.Letter.g)) (f z) z.1.length := by sorry

end FourierSchur.TMEval

end
end

-- TM Adjoint Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Definition 2.1, taking the adjoint of a gate description

The input is exactly one gate record, with no width tag or other advice.
After extracting the addresses, the arity bit selects a matrix of size
two or four. Unused branches of the typed machine receive a zero matrix.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMAdjointGate
open Computability Model Model.Generation EffectiveLibraryBits
open EffectiveLibraryOutput (heading)
open TMPlaceCore (cat fast_unsigned)

theorem fast_adjoint (k : ℕ) : Fast (adjoint (k:=k)) := by sorry

/-- Only the actual record is on the tape. In particular its ambient width
and the exact unitary are not additional inputs to the machine. -/
structure Entry where
  width : ℕ
  g : Gate width
  A : Numerators g.active

instance : Data Entry := ⟨fun e => record e.g e.A⟩

def large (e : Entry) := decide (e.g.active = 2)
def raw (e : Entry) := (large e,TMParse.wire e.g 0,TMParse.wire e.g 1,code e.A)

theorem fast_raw : Fast raw := by sorry

def one (e : Entry) : Numerators 1 :=
  if h : e.g.active = 1 then h ▸ e.A else 0

def two (e : Entry) : Numerators 2 :=
  if h : e.g.active = 2 then h ▸ e.A else 0

theorem fast_one : Fast one := by sorry

theorem fast_two : Fast two := by sorry

theorem fast_body : Fast (fun e : Entry => code (adjoint e.A)) := by sorry

theorem fast_header : Fast (fun e : Entry => heading e.g) := by sorry

def output (e : Entry) := record e.g.dagger (adjoint e.A)

theorem output_eq (e : Entry) : output e = heading e.g ++ code (adjoint e.A) ++ [Γ'.ket] := by sorry

theorem fast_output : Fast output := by sorry

end FourierSchur.TMAdjointGate

end
end

-- TM Request Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A.6. Querying the target generator throughout the precision range

The very same machine that supplies the target descriptions is invoked on
every precision, with every occurrence in its original position. The cost
is charged to the enlarged circuit, which is at least as long as the target.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.TMRequestTable
open Computability Model Model.Generation EffectiveLibrary EffectiveLibraryTime
open EffectiveLibraryScan EffectiveLibraryLoop EffectiveLibraryBits TMList SKInput
open Polynomial

variable {ι σ : Type} {params : Encoding ι Bool} {width : ι → ℕ}
  {C : ∀ i, Circuit (width i)}
  {D : ∀ t : ι × ℕ, Circuit (width t.1+1)}
  {w : σ → ℕ} {x : σ → Tape} {i : σ → ι} {p k : σ → ℕ}

theorem row (L : ∀ i, List (Slot (width i)))
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hi : Writes w x (fun j => (params.encode (i j)).map Γ'.bit))
    (hp : Writes w x (fun j => unary (p j)))
    (hc : ∀ j, (C (i j)).length ≤ w j) :
    Writes w x (fun j => description (L (i j)) (p j)) := by sorry

theorem rows (L : ∀ i, List (Slot (width i)))
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hi : Writes w x (fun j => (params.encode (i j)).map Γ'.bit))
    (hk : Writes w x (fun j => unary (k j)))
    (hc : ∀ j, (C (i j)).length ≤ w j) :
    Writes w x (fun j => code (Rows.mk ((List.range (k j)).map (description (L (i j)))))) := by sorry

theorem length (L : ∀ i, List (Slot (width i)))
    (hL : ∀ i, (L i).map Slot.g = C i)
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hi : Writes w x (fun j => (params.encode (i j)).map Γ'.bit))
    (hc : ∀ j, (C (i j)).length ≤ w j) :
    Writes w x (fun j => code (C (i j)).length) := by sorry

/-- All precisions from zero through the logarithmic budget plus 32.
There is no upper bound on the binary reciprocal r. -/
theorem table (L : ∀ i, List (Slot (width i)))
    (hL : ∀ i, (L i).map Slot.g = C i)
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2))
    (hD : ∀ t, (C t.1).length ≤ (D t).length) :
    Writes (charge (requests params) D) (query (requests params))
      (fun t => unary (Nat.log 2 ((C t.1.1).length*(t.1.2+3)))) ∧
    Writes (charge (requests params) D) (query (requests params))
      (fun t => code (Rows.mk ((List.range (Nat.log 2 ((C t.1.1).length*(t.1.2+3))+33)).map
        (description (L t.1.1))))) := by sorry

end FourierSchur.TMRequestTable

end
end

-- TM Transpose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Transposing precision-indexed descriptions to gate streams
Every stage, including the loop over gate indices, operates on a fixed
data type with no dependence on the input arity, length or precision.
On malformed tapes an absent record is read as the empty tape. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMTranspose
open Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits TMList SKInput
open TMParse (wire)

variable {n : ℕ}

abbrev Record := Bool × ℕ × ℕ × Rows Tape

def headTape (x : Rows Tape) : Tape := x.vals[0]?.getD []

theorem headTape_fast : Fast headTape := by sorry

def nthSlot (z : List Bool × Tape) :=
  TMParse.extract ((TMParse.split z.2).2.vals[z.1.length]?.getD [])

theorem nthSlot_fast : Fast nthSlot := by sorry

def row (z : Rows Tape × List Bool) : Record :=
  let r := nthSlot (z.2,headTape z.1)
  (r.1,r.2.1,r.2.2.1,Rows.mk (z.1.vals.map (fun t => (nthSlot (z.2,t)).2.2.2)))

theorem row_fast : Fast row := by sorry

def transpose (x : Rows Tape) : Rows Record :=
  Rows.mk ((positions (gateCount (headTape x)).length).vals.map (fun i => row (x,i)))

set_option maxHeartbeats 800000 in
theorem transpose_fast : Fast transpose := by sorry

def atPrecisions (ps : List ℕ) (s : Slot n) : Record :=
  (decide (s.g.active = 2),wire s.g 0,wire s.g 1,Rows.mk (ps.map (fun p => code (s.read p))))

def entry (k : ℕ) (s : Slot n) : Record := atPrecisions (List.range (k+33)) s

theorem nthSlot_description (L : List (Slot n)) (i : ℕ) (hi : i < L.length) (p : ℕ) :
    nthSlot (tick i,description L p) =
      (decide (L[i].g.active = 2),wire L[i].g 0,wire L[i].g 1,code (L[i].read p)) := by sorry

theorem row_description (L : List (Slot n)) (i : ℕ) (hi : i < L.length)
    (p : ℕ) (ps : List ℕ) :
    row (Rows.mk ((p::ps).map (description L)),tick i) = atPrecisions (p::ps) L[i] := by sorry

theorem transpose_all (L : List (Slot n)) (ps : List ℕ) (hne : ps ≠ []) :
    transpose (Rows.mk (ps.map (description L))) = Rows.mk (L.map (atPrecisions ps)) := by sorry

theorem transpose_description (L : List (Slot n)) (k : ℕ) :
    transpose (Rows.mk ((List.range (k+33)).map (fun p => description L p))) =
      Rows.mk (L.map (entry k)) := by sorry

theorem transpose_writes {ι : Type} {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (Slot (N i))) (k : ι → ℕ)
    (h : Writes w x (fun i => code (Rows.mk ((List.range (k i+33)).map (description (L i)))))) :
    Writes w x (fun i => code (Rows.mk ((L i).map (entry (k i))))) := by sorry

end FourierSchur.TMTranspose

end
end

-- TM Advance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Running one stage on a polynomial-time finite-stack machine -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TMAdvance
open Model Generation Library EffectiveLibraryBits TMIndex TMStage TMList TMNet SKSelect
variable {G : Alphabet} {n : ℕ} {M : Read n}

def Checks (G : Alphabet) (M : Read n) : Prop :=
  (∀ t, Fast (fun z : List Bool × Numerators n × Book G n =>
    TMNet.find M z.1.length t z.2.1 z.2.2)) ∧
  Fast (fun z : List Bool × Book G n => squeeze M z.1.length z.2)

theorem update (hc : Closed G) (hm : Checks G M) (T : Book G n) :
    Fast (fresh hc M T) := by sorry

abbrev S (G : Alphabet) (n : ℕ) := Input n × State G n

theorem step (hc : Closed G) (hm : Checks G M) (T : Book G n) :
    Fast (fun z : S G n => advance hc M T z.1 z.2) := by sorry

end FourierSchur.TMAdvance

end
end

-- A2 TM Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Polynomial-time exact fractions with variable-length sums and products -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary Finset

def Represents (r : Pair) (v : ℝ) : Prop := 0 < r.2 ∧ v = (r.1:ℝ)/r.2

theorem Represents.add {r s : Pair} {x y : ℝ} (hr : Represents r x) (hs : Represents s y) :
    Represents (plus r s) (x+y) := by sorry

theorem Represents.mul {r s : Pair} {x y : ℝ} (hr : Represents r x) (hs : Represents s y) :
    Represents (times r s) (x*y) := by sorry

variable {α β : Type} [Data α] [Data β] {f g : α → ℝ} {n : α → ℕ}

def Exact (f : α → ℝ) : Prop := ∃ r : α → Pair, Fast r ∧ ∀ a, Represents (r a) (f a)

theorem Exact.comp {h : β → α} (hf : Exact f) (hh : Fast h) :
    Exact (fun b => f (h b)) := by sorry

theorem Exact.integer {f : α → ℤ} (hf : Fast f) : Exact (fun a => (f a:ℝ)) := by sorry

theorem Small.exact (hn : Small n) : Exact (fun a => (n a:ℝ)) := by sorry

theorem Exact.zero : Exact (fun _ : α => (0:ℝ)) := by sorry

theorem Exact.one : Exact (fun _ : α => (1:ℝ)) := by sorry

theorem Exact.two : Exact (fun _ : α => (2:ℝ)) := by sorry

theorem Exact.add (hf : Exact f) (hg : Exact g) : Exact (fun a => f a + g a) := by sorry

theorem Exact.mul (hf : Exact f) (hg : Exact g) : Exact (fun a => f a * g a) := by sorry

theorem Exact.neg (hf : Exact f) : Exact (fun a => -f a) := by sorry

theorem Exact.sub (hf : Exact f) (hg : Exact g) : Exact (fun a => f a - g a) := by sorry

theorem Exact.branch {p : α → Prop} [DecidablePred p] (hp : Fast (fun a => decide (p a)))
    (hf : Exact f) (hg : Exact g) : Exact (fun a => if p a then f a else g a) := by sorry

theorem Exact.inv (hf : Exact f) : Exact (fun a => (f a)⁻¹) := by sorry

theorem Exact.div (hf : Exact f) (hg : Exact g) : Exact (fun a => f a / g a) := by sorry

theorem Exact.sum (hn : Small n) (f : α → ℕ → ℝ)
    (hf : Exact (fun p : α × Ix => f p.1 p.2.val)) :
    Exact (fun a => ∑ i ∈ range (n a), f a i) := by sorry

theorem Exact.prod (hn : Small n) (f : α → ℕ → ℝ)
    (hf : Exact (fun p : α × Ix => f p.1 p.2.val)) :
    Exact (fun a => ∏ i ∈ range (n a), f a i) := by sorry

theorem Exact.pow (hf : Exact f) (hn : Small n) :
    Exact (fun a => f a ^ (n a)) := by sorry

theorem Small.factorial (hn : Small n) : Exact (fun a => ((n a).factorial:ℝ)) := by sorry

theorem Small.choose {k : α → ℕ} (hn : Small n) (hk : Small k) :
    Exact (fun a => ((n a).choose (k a):ℝ)) := by sorry

end FourierSchur.A2TM

end
end

-- Query Capacity Track
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Bisection layers with their exact site and letter supports

Commutativity by itself would not imply that letters are used only once.
A track keeps the rectangles, their connection matrices and the permitted
alphabet sizes for each layer. Its interpretation is the exact product.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {h : ℝ} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

abbrev Wire (S α : Type*) [Fintype S] [Fintype α] [DecidableEq S] :=
  Rect S α × Op (Space S α)

def InBox (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) (g : Wire S α) : Prop :=
  Disjoint g.1.A g.1.B ∧ g.1.sites ⊆ E ∧ g.1.I ⊆ I ∧
    ∃ J, C d g.1.A g.1.B g.1.I J h g.2

def Batch (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) (B : Finset ℕ)
    (xs : List (Wire S α)) : Prop :=
  (∀ g ∈ xs, InBox d h E I g ∧ g.1.I.card ∈ B) ∧
    xs.Pairwise (fun g g' => Apart g.1 g'.1)

variable {g z : Wire S α} {xs ys : List (Wire S α)}

theorem InBox.mono (hg : InBox d h E I g) (hs : E ⊆ T) (ht : I ⊆ K) : InBox d h T K g := by sorry

theorem InBox.apart (hg : InBox d h E I g) (hz : InBox d h F J z)
    (hd : Disjoint E F ∨ Disjoint I J) : Apart g.1 z.1 := by sorry

theorem InBox.commutes (hg : InBox d h E I g) (hz : InBox d h F J z)
    (hd : Apart g.1 z.1) : Commute g.2 z.2 := by sorry

theorem InBox.slice (hg : InBox d h E I g) : Slice d h E I g.2 := by sorry

theorem Batch.pulse (hx : Batch d h E I B xs) :
    Pulse (fun i => (xs.get i).1) := by sorry

theorem Batch.combine (hx : Batch d h E I B xs) (hy : Batch d h F J B ys)
    (hd : Disjoint E F ∨ Disjoint I J) (he : E ⊆ T) (hf : F ⊆ T)
    (hi : I ⊆ K) (hj : J ⊆ K) : Batch d h T K B (xs ++ ys) := by sorry

def Track (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) :
    List (Finset ℕ) → Op (Space S α) → Prop
  | [], X => X = 1
  | B :: bs, X => ∃ xs Y, Batch d h E I B xs ∧ Track d h E I bs Y ∧
      X = Y * (xs.map Prod.snd).prod

variable {bs cs : List (Finset ℕ)} {X Y : Op (Space S α)}

theorem idle (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α)
    (bs : List (Finset ℕ)) : Track d h E I bs 1 := by sorry

theorem Track.commutes (hx : Track d h E I bs X) (hz : InBox d h F J z)
    (hd : Disjoint E F ∨ Disjoint I J) : Commute X z.2 := by sorry

theorem Track.par (hx : Track d h E I bs X) (hy : Track d h F J bs Y)
    (hd : Disjoint E F ∨ Disjoint I J) (he : E ⊆ T) (hf : F ⊆ T)
    (hi : I ⊆ K) (hj : J ⊆ K) : Track d h T K bs (X*Y) := by sorry

theorem Track.seq (hx : Track d h E I bs X) (hy : Track d h E I cs Y) :
    Track d h E I (bs ++ cs) (Y*X) := by sorry

theorem Track.rows (hx : Track d h E I bs X) :
    ∃ ls : List (List (Wire S α)), List.Forall₂ (Batch d h E I) bs ls ∧
      (ls.map fun xs => (xs.map Prod.snd).prod).reverse.prod = X := by sorry

end FourierSchur.QueryCapacity
end

/-! # The rooted site and alphabet schedules -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {h : ℝ} {A B : Finset S} {I : Finset α}

theorem alphabet {t : TwistTree.Tree I} {X : Op (Space S α)}
    (hab : Disjoint A B) (hu : Product d A B h t X) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    Track d h (A ∪ B) I bs X := by sorry

def agenda {I : Finset α} (t : TwistTree.Tree I) := (List.range (depth t)).map (widths t)

def plan {I : Finset α} (t : TwistTree.Tree I) (n : ℕ) := (List.replicate n (agenda t)).flatten

omit [Fintype α] in
theorem plan_length (t : TwistTree.Tree I) (n : ℕ) : (plan t n).length = n * depth t := by sorry

omit [Fintype α] in
theorem plan_width {t : TwistTree.Tree I} (ht : Balanced t) (n : ℕ) :
    ∀ B ∈ plan t n, B.card ≤ 2 := by sorry

theorem sites [Nonempty α] (d : S → Bool) (h : ℝ) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (n : ℕ) (hn : height s ≤ n) :
    Track d h s.support I (plan t n) (eval d h t s) := by sorry

end FourierSchur.QueryCapacity

end
end

-- Seed Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. The principal vector lies in the transported image for every site tree -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedTree

open PrefixCoordinates SeedFrame SeedClassical HeckeTensor PhaseLogHecke PhaseLogImage
open TwistTree TwoGroupsSibling TwoGroupsWeights Matrix

variable {k d : ℕ} {h : ℝ} {I : Finset (Sites k)} {W : O k d}

theorem motion (T : Realization k d)
    (hw : Motion Prod.fst Finset.univ h I W) : Commute W (P T) := by sorry

variable [Nonempty (Fin d)] {t : TwistTree.Tree (Finset.univ : Finset (Fin d))}

theorem equality (T : Realization k d) (h : ℝ) (t : TwistTree.Tree (Finset.univ : Finset (Fin d)))
    {s r : Site (Sites k)} (hs : s.Valid) (he : s.leaves = r.leaves) :
    eval Prod.fst h t s * P T * star (eval Prod.fst h t s) =
    eval Prod.fst h t r * P T * star (eval Prod.fst h t r) := by sorry

theorem seed (T : Realization k d) (h : ℝ) (ht : Ordered t) {s : Site (Sites k)}
    (hs : s.leaves = (List.finRange k).map (Prod.mk false) ++
      (List.finRange k).reverse.map (Prod.mk true)) :
    Seed (Real.exp (-Real.pi*h)) ((op k d).symm (eval Prod.fst h t s) * atParameter T 0) := by sorry

end FourierSchur.SeedTree

end
end

-- Half Route Gates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Computing the out-of-alphabet bit and changing letter widths -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HalfRoute
open BitCircuit RoutingCircuit SchurFront
open GateBounds (bits)
variable {M j d : ℕ}

def clip (hj : 2 ≤ j) (z : Fin d) : Fin j :=
  if e : z.val < j then ⟨z.val,e⟩ else ⟨0,by omega⟩

theorem clip_cost (hj : 2 ≤ j) (h : j ≤ d) :
    HasCost (clip (d:=d) hj) (7*bits d+9) := by sorry

def high (j : ℕ) (z : Fin d) := decide (j ≤ z.val)

theorem high_cost (h : j ≤ d) :
    HasCost (high (d:=d) j) (4*bits d+10) := by sorry

def scan : {m : ℕ} → (Fin m → Bool) → Bool
  | 0, _ => false
  | _+1, f => f 0 || scan (fun i => f i.succ)

theorem scan_cost (m : ℕ) : HasCost (scan (m:=m)) (m+2) := by sorry

theorem scan_false {m : ℕ} (f : Fin m → Bool) : scan f = false ↔ ∀ i, f i = false := by sorry

def bad (j : ℕ) (x : Layout M d) : Bool :=
  scan (fun i => high j (x.1.2 i)) || scan (fun i => high j (x.2.2 i))

theorem bad_false (x : Layout M d) : bad j x = false ↔
    (∀ i, (x.1.2 i).val < j) ∧ (∀ i, (x.2.2 i).val < j) := by sorry

def flagCost (M d : ℕ) := 2*(M*(4*bits d+10)+(M+2))+1

theorem bad_cost (h : j ≤ d) : HasCost (bad (M:=M) (d:=d) j) (flagCost M d) := by sorry

theorem map_cost {s : ℕ} {f : Fin d → Fin j} (hf : HasCost f s) :
    HasCost (fun z : Layout M d =>
      ((z.1.1, fun i => f (z.1.2 i)),(z.2.1,fun i => f (z.2.2 i)))) (2*(M*s)) := by sorry

end FourierSchur.HalfRoute

end
end

-- Rect Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Splitting the completed word and routing the complement controls -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RectCut
open Model NandCompiler BitCircuit RoutingCircuit RectRegisters RectSlide
open Tableaux (Word)
open SchurFront (zeroWord variableWord)
open HodgeCode (Control)
open FisherParallel (Raw)
variable {N d v : ℕ}

abbrev Key (N d v : ℕ) :=
  Σ i : Item N d v, Word i.l.val d × Word i.n d

abbrev Buf (N d : ℕ) := Fin (N+1) × Word N d
abbrev Start (N d v : ℕ) := (Raw (W N) × Control N d v) × Buf N d
abbrev Cut (N d v : ℕ) := (Raw (W N) × Buf N d) × Control N d v × Buf N d

def before (hd : 2 ≤ d) (q : Key N d v) : Start N d v :=
  let i := q.1
  ((⟨i.copyQ⟩,i.metaData),i.last,zeroWord hd i.last (Fin.append q.2.1 q.2.2))

def after (hd : 2 ≤ d) (q : Key N d v) : Cut N d v :=
  let i := q.1
  ((⟨i.copyQ⟩,i.l,zeroWord hd i.l q.2.1),i.metaData,i.short,zeroWord hd i.short q.2.2)

def z (hd : 2 ≤ d) : Fin d := ⟨0,by omega⟩

theorem front (hd : 2 ≤ d) (i : Item N d v) (x : Word i.l.val d) (y : Word i.n d) :
    splice i.l (zeroWord hd i.last (Fin.append x y)) (fun _ => z hd) =
      zeroWord hd i.l x := by sorry

theorem rear (hd : 2 ≤ d) (i : Item N d v) (x : Word i.l.val d) (y : Word i.n d) :
    slide (z hd) true i.l.val (zeroWord hd i.last (Fin.append x y)) =
      zeroWord hd i.short y := by sorry

theorem rev_eq (i : Item N d v) : Fin.rev i.l = i.short := by sorry

theorem fuse_eq (hd : 2 ≤ d) (i : Item N d v) (x : Word i.l.val d) (y : Word i.n d) :
    fuse (z hd) i.l (zeroWord hd i.l x) (zeroWord hd i.short y) =
      zeroWord hd i.last (Fin.append x y) := by sorry

theorem split_from (hd : 2 ≤ d) :
    From (before (N:=N) (v:=v) hd) (after hd) (splitBill N d) := by sorry

theorem join_from (hd : 2 ≤ d) :
    From (after (N:=N) (v:=v) hd) (before hd) (2+splitBill N d) := by sorry

abbrev Final (N d v : ℕ) := (Raw (W N) × Control N d v) × Buf N d × Buf N d

def flat (a : Cut N d v) : Final N d v := ((a.1.1,a.2.1),a.1.2,a.2.2)

theorem switch (N d v : ℕ) :
    Reach (fun a : Cut N d v => ket (code a)) (fun a => ket (code (flat a)))
      (3*(width (Cut N d v)+width (Final N d v))) := by sorry

theorem code_before (hd : 2 ≤ d) (q : Key N d v) :
    code (before hd q) = join q.1.tag (variableWord hd q.1.last (Fin.append q.2.1 q.2.2)) := by sorry

theorem code_after (hd : 2 ≤ d) (q : Key N d v) :
    code (after hd q) = join (join q.1.copyQ (variableWord hd q.1.l q.2.1))
      (join (code q.1.metaData) (variableWord hd q.1.short q.2.2)) := by sorry

theorem code_flat (hd : 2 ≤ d) (i : Item N d v) (x y : Word i.l.val d) :
    code (flat (N:=N) (d:=d) (v:=v)
      ((⟨i.copyQ⟩,i.l,zeroWord hd i.l x),i.metaData,i.l,zeroWord hd i.l y)) =
      join i.tag (join (variableWord hd i.l x) (variableWord hd i.l y)) := by sorry

end FourierSchur.RectCut

end
end

-- Interaction Layer Width Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Loading both masks for an entire range of lengths. Each site needs
one comparison against a fixed cutoff and two choices of fixed labels. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open RoutingCircuit BitCircuit RoutingRecord
variable {X A : Type} [Encoding A] {M w n : ℕ} {x : X → A}

def bounded (M v : ℕ) : Fin (M+1) := ⟨min v M,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem boundary (k : Fin (M+1)) (v : ℕ) : bounded M v < k ↔ v < k.val := by sorry

def chooseKeys (limit : Fin n → ℕ) (u v : QueryScan.Input n w)
    (enabled : Bool) (k : Fin (M+1)) : QueryScan.Input n w :=
  fun s => if limit s < k.val then (if enabled then u s else v s) else v s

def keyFee (M n w : ℕ) :=
  n * (RectSlide.compareBill M + ((0 + (2 + 2) + width (Word w × Bool) * 3) + 2) +
    width (Word w × Bool) * 3)

theorem keys_from {k : X → Fin (M+1)} {en : X → Bool} (hk : From x k 0)
    (ha : From x en 0) (limit : Fin n → ℕ) (u v : QueryScan.Input n w) :
    From x (fun a => chooseKeys limit u v (en a) (k a)) (keyFee M n w) := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Rect Create Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Fixed data and prefix cells of the rectangular completion -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.RectCreate
open Tableaux RectRegisters RectSpec RectWire GateBounds

variable {N d v : ℕ}

def initial (i : Item N d v) : Packet N := pkt ⟨i.l,i.r,i.P,i.Q⟩

def complete (i : Item N d v) : Packet N :=
  pkt ⟨i.last,i.L.R,standardize i.top,i.L.S⟩

def headBlock (l : Fin (N+1)) (R : Shape l.val) (hr : height R ≤ d) :=
  let G := HighestWeight.highest R hr
  (l,pad l (SchurBasis.μ G).val,pkt ⟨l,R,standardize G,standardize G⟩)

def header (i : Item N d v) := headBlock i.last i.L.R i.L.hr

theorem full_frame {r : Shape N} (he : N = d*v)
    (hr : height r ≤ d) (hc : width r ≤ v) :
    r.val = RectLayout.frame d v N := by sorry

theorem head_eq {l l' : Fin (N+1)} {r : Shape l.val} {r' : Shape l'.val}
    (hr : height r ≤ d) (hc : width r ≤ v) (hr' : height r' ≤ d) (hc' : width r' ≤ v)
    (he : l.val = d*v) (he' : l'.val = d*v) :
    headBlock l r hr = headBlock l' r' hr' := by sorry

theorem header_eq (he : N = d*v) (i j : Item N d v) : header i = header j := by sorry

theorem front (i : Item N d v) (j : Fin i.l.val) :
    (row (i.L.S.val.symm (Fin.castAdd i.n j))).val = (row (i.P.val.symm j)).val ∧
    (col (i.L.S.val.symm (Fin.castAdd i.n j))).val = (col (i.P.val.symm j)).val := by sorry

end FourierSchur.RectCreate

end
end
