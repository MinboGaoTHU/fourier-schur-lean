import Reference.Hecke.PhaseCorrection
import Reference.RowOperations.LastRow
import Reference.Uniformity.LetterEncoding
import Reference.Hecke.InitialState
import Reference.Fourier.RestrictedTransform
import Reference.CircuitPrimitives.WidthSubset
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.RowOperations.RowsRealize
import Reference.SchurTransform.Padding
import Reference.Encodings.RectCreateRoute
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.AlphabetCircuits.DensePair
import Reference.QueryCircuits.QueryKeyBase
import Reference.QueryCircuits.QueryScanSort
import Reference.Interactions.CommutatorIdentity
import Reference.Foundations.CircuitModel
import Reference.Interactions.QueryCapacity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

-- C Build Padding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Place independent lists at fixed positions on a larger
register. Identity blanks between, before or after lists cost at most
six extra Boolean gates per destination site. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildPadding
open CBuildBase CBuild CBuildLists CBuildBlank CBuildCoherent COneLaw BitCircuit
open CTwoSystem (precision)
open CTwoRound (decode)
open Matrix Finset
variable {m n k L : ℕ} (e : Fin m → Fin k)

def unity (L : ℕ) : Block L :=
  fun x y => if x = y then BitVec.ofInt _ (2^precision L) else 0

theorem unity_eq (L : ℕ) : decode (unity L) = 1 := by sorry

def activeBlock (z : Output m L) (i j : Fin m) : Block L :=
  if i = j then (z i).1 else if j.val+1 = i.val then (z i).2.1 else
    if i.val+1 = j.val then (z i).2.2 else 0

def paddedBlock (z : Output m L) (i j : Fin k) : Block L :=
  match locate e i,locate e j with
  | some a,some b => activeBlock z a b
  | none,none => if i = j then unity L else 0
  | _,_ => 0

def place (L : ℕ) (z : Output m L) : Output k L :=
  fun i => (paddedBlock e z i i,
    if h : 0 < i.val then paddedBlock e z i ⟨i.val - 1,by omega⟩ else 0,
    if h : i.val+1 < k then paddedBlock e z i ⟨i.val+1,h⟩ else 0)

theorem active_cost (m L : ℕ) (i j : Fin m) :
    HasCost (fun z : Output m L => activeBlock z i j) 2 := by sorry

theorem padded_cost (L : ℕ) (i j : Fin k) :
    HasCost (fun z : Output m L => paddedBlock e z i j) 2 := by sorry

theorem place_cost (L : ℕ) : HasCost (place e L) (k*6) := by sorry

def program (L : ℕ) (x : Input m L) : Output k L :=
  place e L (generate m L x)

theorem program_cost (L : ℕ) :
    HasCost (program e L) (m*CBuildCoherent.budget.eval L + k*6) := by sorry

theorem zero_eq (L : ℕ) : decode (0 : Block L) = 0 := by sorry

def read (z : Output m L) : Matrix (Fin m × Lane L) (Fin m × Lane L) ℝ :=
  of fun i j => decode (activeBlock z i.1 j.1) i.2 j.2

theorem padded_eq (z : Output m L) (i j : Fin k) (a b : Lane L) :
    decode (paddedBlock e z i j) a b = enlarged e (read z) (i,a) (j,b) := by sorry

theorem place_eq (z : Output m L) (h : Tridiagonal (enlarged e (read z))) :
    read (place e L z) = enlarged e (read z) := by sorry

end FourierSchur.CBuildPadding

end
end

-- C One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma C.1. Coherent binary partition for all retained lists -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COne
open COneLaw
open CBuildLists (encoded)

theorem polynomial :
    ElementarySize.IsPolynomial (fun L => overhead (CTwo.budget.eval L) L) := by sorry

def fee : Polynomial ℕ := polynomial.choose

theorem fee_eq (L : ℕ) : fee.eval L = overhead (CTwo.budget.eval L) L := by sorry

theorem lemma_C_1 {m n L : ℕ} (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    Prepared (fun x : Lists m n => encoded x L) P (fun _ _ => true)
      (epsilon n L) (n*fee.eval L) := by sorry

theorem lemma_C_1_masked {m n L : ℕ} (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    Prepared (fun x : Packed m n => (encoded x.1 L,sites x))
      (fun x => COneMaskLaw.P x.1 x.2) sites (epsilon n L) (n*fee.eval L) := by sorry

end FourierSchur.COne

end
end

-- C Two Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm C.1 on the actual site data
This version keeps the full final precision requested on line 6. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace FourierSchur.CTwoAlgorithm
open Model COneFlow COneLaw CBuildBase BitCircuit RoutingCircuit
open CTwoSystem CTwoBase CTwoAssemble CTwoComplexity
open Interpolation (EuclideanLE)
open CBuildBand (u v)
variable {m n L : ℕ}

def data (L : ℕ) (x : Lists m n) := CBuild.packed m L (CBuildLists.encoded x L)

def answers (L : ℕ) (x : Lists m n) (p : Bits m) :=
  guess (Kernel L) (data L x) p (CTwoHigh.digits L) (u false) v

def charge : Polynomial ℕ := CTwo.budget + CTwoHigh.step_polynomial.choose

theorem plan (m n L : ℕ) :
    ∃ s t, s ≤ (m+1)*charge.eval L ∧ t ≤ charge.eval L ∧ Nonempty
      (Plan (fun x : Lists m n => CBuildLists.encoded x L) (answers L) s t
        (CTwoFlow.Base m (Lane L) (precision L)) (CTwoRound.M (Lane L) (precision L))) := by sorry

theorem algorithm_C_1 (hN : 32*n ≤ 2^L) (x : Lists m n) (p : Bits m) (i : Fin m) :
    let T := data L x
    let K := Kernel L
    let B := scale L ^ 2
    let a := u false
    let y := val (answers L x p i)
    let q := COneLaw.cond x (2^L) p i
    (∀ d, EuclideanLE (CTwoSweep.debt K T p d i) (1/B^6) ∧
      EuclideanLE (CTwoRound.decode (corr K T p d i)) (2*B^3+1)) ∧
    (∀ p' : Bits m, (∀ j, j < i → p j = p' j) → answers L x p i = answers L x p' i) ∧
    |(CTwoExact.center T p i)⁻¹ a v / 2 - q| ≤ 1/((2:ℝ)^L)^20 ∧
    |y - min 1 (max 0 ((CTwoOutput.center K T p i)⁻¹ a v / 2))| ≤ 1/B^6 ∧
    |y - q| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by sorry

end FourierSchur.CTwoAlgorithm

end
end

-- C Two Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The all-outputs Boolean circuit in Lemma C.2 -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CTwoFixed
open Model COneLaw COneFlow CBuildBase BitCircuit CTwo

theorem fixed {m n L : ℕ} (hn : 0 < n) (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    ∃ f : (RawInput m L × Bits m) → Fin m → Prob L,
      HasCost f (n*(6*budget.eval L)) ∧
      (∀ x : Lists m n, ∀ (z z' : Bits m) (i : Fin m), (∀ j, j < i → z j = z' j) →
        f (CBuildLists.encoded x L,z) i = f (CBuildLists.encoded x L,z') i) ∧
      ∀ x : Lists m n, ∀ z i,
        |val (f (CBuildLists.encoded x L,z) i) - COneLaw.cond x (2^L) z i| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by sorry

end FourierSchur.CTwoFixed

end
end

-- Small Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Implement a conditional column after a clean computation of its
input. The temporary output of that computation shares space with other
layers and is erased even for a superposition of control indices. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallColumn
open Model Control NandCompiler GridFlagAux BitCircuit ShuffleLift COneCost
open scoped Classical
variable {m n b w t G : ℕ} {A B X : Type} [Encoding A] [Encoding B]

def order (n m b w : ℕ) : Layout (n+m+(b+w)) (b+m+w) n :=
  let e := turn (promote (flat (n+m) (b+w)) (turn (flat b w)))
  let h := turn (promote (turn (flat (n+m) w)) (flat n m))
  promote (promote e h) (flat w n)

theorem order_pack (x : Bits n) (y : Bits m) (z : Bits b) (v : Bits w) :
    pack (order n m b w) x (join (join z y) v) = join (join x y) (join z v) := by sorry

theorem lift (a : X → A) (d : X → B) (f : X → Bits m → ℂ)
    (c : Circuit (width B+m+w)) (hc : Column d f w c) :
    let C := place (order (width A) m (width B) w) c
    ∀ j, run C (ket (join (join (code (a j)) (zeros m)) (join (code (d j)) (zeros w)))) =
      ∑ y, f j y • ket (join (join (code (a j)) y) (join (code (d j)) (zeros w))) := by sorry

theorem pad (d : X → B) (f : X → Bits m → ℂ)
    (c : Circuit (width B+m+t)) (hc : Column d f t c) (ht : t ≤ w) :
    ∃ C : Circuit (width B+m+w), C.length = c.length ∧ Column d f w C := by sorry

end FourierSchur.SmallColumn

end
end

-- Rect FJ
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. FJ in the compressed rectangular encoding

One coset embedding and one width-v Fourier call suffice. No further
workspace or gates are charged for either the length or content control. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds RectRegisters
open SchurFront (variableSource wiringBudget)
variable {n d v : ℕ} {g δ η : ℝ}

theorem coset (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (v : ℕ) :
    Routed (fun a : UnitVec n d v => ∑ i, a.val i • src hd i)
      (fun a => SchurVariable.onImages (contents n d) (input a)) (wiringBudget n d δ) δ := by sorry

theorem implementation (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hη : 0 ≤ η) (hf : (narrow Main.data n v).has g η) :
    Routed (fun a : UnitVec n d v => ∑ i, a.val i • src hd i)
      (fun a => ∑ i, a.val i • dst i) ((wiringBudget n d δ : ℝ)+g) (δ+η) := by sorry

open scoped InnerProductSpace

def columns {I : Type} [Fintype I] {m : ℕ} (b : I → Space m)
    (h : ∀ α : I → ℂ, ‖∑ i, α i • b i‖^2 = ∑ i, ‖α i‖^2) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] Space m where
  toFun β := ∑ i, β i • b i
  map_add' x y := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z x := by
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
  norm_map' β := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖∑ i, β i • b i‖^2 = _
    exact (h β).trans (by rw [PiLp.norm_sq_eq_of_L2])

theorem cols_inner {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} (b : I → Space m)
    (h : ∀ α : I → ℂ, ‖∑ i, α i • b i‖^2 = ∑ i, ‖α i‖^2) (i j : I) :
    ⟪b i,b j⟫_ℂ = if i = j then 1 else 0 := by sorry

theorem inner_src (hd : 2 ≤ d) (i j : Branch n d v) :
    ⟪src hd i,src hd j⟫_ℂ = if i=j then 1 else 0 := by sorry

theorem inner_dst (i j : Branch n d v) :
    ⟪dst i,dst j⟫_ℂ = if i=j then 1 else 0 := by sorry

end FourierSchur.RectFJ

end
end

-- Small Layer Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Characterize both code spaces exactly as spans of physical
basis words, after padding to any common ambient width. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl Model Control BitCircuit
open SmallValid (label Label)
open SmallReflection NandCompiler GridFlagAux
open scoped Classical InnerProductSpace
variable {n N k : ℕ}

def extend (_h : n ≤ N) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

def isWord {I : Type} (r : I → Bits n) (x : Bits n) : Bool := decide (∃ i, r i = x)

theorem range_of_span {I E : Type} [Fintype I] (h : n ≤ N)
    (r : I → Bits n) (X : E → Space n) (f : E → I → ℂ)
    (hf : Function.Surjective f) (hs : ∀ x, X x = ∑ i, f x i • ket (r i)) :
    Range (fun x => ReachPad h (X x)) (isWord (extend h ∘ r)) := by sorry

def pair (p : Digit k × FourierLabel k) : Bits (before k) :=
  pack (turn (flat (registers k) (width (Label k)))) (off p.1) (code (label p.2))

theorem first_range (h : before k ≤ N) :
    Range (fun x => ReachPad h (first k x)) (isWord (extend h ∘ pair)) := by sorry

theorem fourier_range (h : width (Label k) ≤ N) :
    Range (fun x => ReachPad h (fourier k x)) (isWord (extend h ∘ code ∘ label)) := by sorry

end FourierSchur.SmallLayer

end
end

-- Schur Pad Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 3.1, coherent decoder. The exact wire changes before and
after the decoder are shared by all lengths, and the only error comes
from the capacity-n refinement preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPadBack
open Model NandCompiler BitCircuit GateBounds Control
open Tableaux hiding width
open SchurFront (VariableInput)
open SchurTrim (Label)
open ShuffleLift (slot slot_ket)
open GridFlagAux (pack_turn turn)
open SchurPadLabel (extend)
variable {n k d B K : ℕ} {δ : ℝ}

def src (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k.val d, ∑ L : FourierLabel k.val,
    CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket
      (join (code k) (join (code (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val)
        ((FourierCode.code n).output ⟨k,L⟩)))

theorem convert (n d : ℕ) :
    Reach (@src n d) (controlled DecodePhysical.src) (SchurPad.routePrice n d) := by sorry

variable [NeZero n] [NeZero d]

def dst (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ l : SchurLabel k.val d,
    Canonical.transform (a.val k) l • ket (code (SchurTrim.out (n:=n) ⟨k,l⟩))

theorem finish (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (@plain n d) dst (SchurTrim.budget n d) := by sorry

theorem back (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (hp : RefineCode.Prepared n (d+n) K δ) :
    Close (@src n d) dst (budget n d K) δ := by sorry

end FourierSchur.SchurPadBack

end
end

-- TM Piece
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Decoding a tagged target gate without changing its physical tape -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TMPiece
open Model Generation Library TMIndex TMNet TMList TMStage EffectiveLibraryBits
open SKCompiler SKInput

structure Piece where
  k : ℕ
  valid : k=1 ∨ k=2
  a : ℕ
  b : ℕ
  nums : Input k

def large (x : Piece) := decide (x.k = 2)
def raw (x : Piece) := (large x,x.a,x.b,code x.nums)

instance : EffectiveLibraryBits.Data Piece := ⟨fun x => code (raw x)⟩

def one (x : Piece) : Input 1 := if h : x.k = 1 then h ▸ x.nums else ⟨[]⟩
def two (x : Piece) : Input 2 := if h : x.k = 2 then h ▸ x.nums else ⟨[]⟩

theorem raw_fast : Fast raw := by sorry

theorem one_fast : Fast one := by sorry

theorem two_fast : Fast two := by sorry

def piece {n : ℕ} (j : ℕ) (s : Slot n) : Piece :=
  ⟨s.g.active,s.g.arity,TMParse.wire s.g 0,TMParse.wire s.g 1,TMRun.input s.read j⟩

theorem code_eq {n : ℕ} (j : ℕ) (s : Slot n) :
    code (piece j s) = code (TMTranspose.entry j s) := by sorry

theorem collection {n : ℕ} (j : ℕ) (L : List (Slot n)) :
    code (Rows.mk (L.map (piece j))) = code (Rows.mk (L.map (TMTranspose.entry j))) := by sorry

abbrev Args := ℕ × List Bool × List Bool
variable {G : Alphabet}

/-- The two books are constants of the machine. -/
structure Books (B : SKCompiler.Data G) where
  table : ∀ k, k=1 ∨ k=2 → Book G (k+1)
  eq : ∀ k h, view (table k h) = B.sets k h

theorem books (B : SKCompiler.Data G) : Nonempty (Books B) := by sorry

end FourierSchur.TMPiece

end
end

-- A2 TM Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. One polynomial-time machine printing all five coefficient tables

The tape indices are unary width, fractional precision, requested accuracy
and radius. Numerators are signed binary. Every logarithm branch is
printed, including branches not reached by a given input.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits TMList Finset Polynomial
open ElementarySeries (expPoly expTerms arcPoly arcLength)
open ElementaryFunctions (rescale)
open ElementaryPolynomial (integerPoly evaluate precision)
open A2TMLog (logPoly two)

variable {α : Type} [Data α] {w n p d k q R : α → ℕ} {P : α → ℝ[X]}

theorem Small.two (hn : Small n) : Exact (fun a => two (n a)) := by sorry

theorem logarithm (hp : Small p) (hd : Small d) (hk : Small k) :
    Coeffs (fun a => logPoly (p a) (d a) (k a)) := by sorry

def table (w n p q : ℕ) (P : ℝ[X]) : Rows ℤ :=
  Rows.mk ((List.range n).map (fun i => ⌊P.coeff i * 2^(precision w n p q)⌋))

def lookup (t : Rows ℤ) (i : ℕ) : ℤ := (t.vals[i]?).getD 0

theorem entry (w n p q : ℕ) (P : ℝ[X]) (i : ℕ) (hi : i < n) :
    lookup (table w n p q P) i = ⌊P.coeff i * 2^(precision w n p q)⌋ := by sorry

theorem table_value (w n p q : ℕ) (P : ℝ[X]) (x : BitVec w) :
    BitVec.ofInt _ (∑ i ∈ range n, lookup (table w n p q P) i * x.toInt^i) =
      evaluate w n p q P x := by sorry

theorem Small.precision (hw : Small w) (hn : Small n) (hp : Small p) (hq : Small q) :
    Small (fun a => ElementaryPolynomial.precision (w a) (n a) (p a) (q a)) := by sorry

theorem Coeffs.print (hP : Coeffs P) (hw : Small w) (hn : Small n) (hp : Small p) (hq : Small q) :
    Fast (fun a => table (w a) (n a) (p a) (q a) (P a)) := by sorry

def logarithms (w d p : ℕ) : Rows (Rows ℤ) :=
  Rows.mk ((List.range w).map (fun k =>
    table w (p+3) p (w+d) (rescale d (logPoly p d k))))

theorem print_log (hw : Small w) (hd : Small d) (hp : Small p) :
    Fast (fun a => logarithms (w a) (d a) (p a)) := by sorry

def logRead (t : Rows (Rows ℤ)) (w d p : ℕ) : ℕ → BitVec w →
    ElementaryFixed.W (precision w (p+3) p (w+d))
  | 0, _ => 0
  | k+1, x => if x.toInt < 2^k then logRead t w d p k x else
      BitVec.ofInt _ (∑ i ∈ range (p+3),
        lookup ((t.vals[k]?).getD (Rows.mk [])) i * x.toInt^i)

theorem log_value (w d p k : ℕ) (hk : k ≤ w) (x : BitVec w) :
    logRead (logarithms w d p) w d p k x = A2TMLog.logTable w d p k x := by sorry

abbrev Params := Ix × Ix × Ix × Ix

def tables (w d p R : ℕ) :=
  let n := expTerms p R
  (table w n p (2*R) (rescale d (expPoly n 1 Complex.reLm)),
   table w n p 0 (rescale d (expPoly n Complex.I Complex.imLm)),
   table w n p 0 (rescale d (expPoly n Complex.I Complex.reLm)),
   table w (arcLength p R*2+2) p 1 (rescale d (arcPoly p R)),
   logarithms w d p)

theorem generate (hw : Small w) (hd : Small d) (hp : Small p) (hR : Small R) :
    Fast (fun a => tables (w a) (d a) (p a) (R a)) := by sorry

/-- Tables for output precision p use the same extra bit as the
shortening step in Elementary. The four parameters are all inputs. -/
theorem uniform_tables :
    Fast (fun a : Params => tables a.1.val a.2.1.val (a.2.2.1.val+1) a.2.2.2.val) := by sorry

end FourierSchur.A2TM

end
end

-- Interaction Layer Ledger Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two rotation combs have a deterministic list of pairs. Each row
is computed solely from the current sequence of adjacent site chunks,
independently of the accuracy and of the real deformation parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset TwistTree TwistSites PrefixCoordinates HilbertConnection MixedConnection
open QueryCapacity

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {E : Finset S}

def shape (b : Bool) : List (Site S) → Row S
  | [] => ⟨0,b,Fin.elim0,Fin.elim0⟩
  | [_] => ⟨0,b,Fin.elim0,Fin.elim0⟩
  | x::y::xs => (shape b xs).prepend b x.support y.support

def balance (b : Bool) (xs : List (Site S)) : ℕ → List (Row S)
  | 0 => []
  | n+1 => shape b xs :: balance b (pairSites b xs) n

def root (b : Bool) (xs : List (Site S)) : ℕ → Site S
  | 0 => stem b xs .empty
  | n+1 => root b (pairSites b xs) n

def branch (k : ℕ) (b : Bool) := root b ((word k b).map Site.leaf) (Nat.clog 2 k)

def tree (k : ℕ) := (branch k false).node (branch k true)

def armRows (k : ℕ) (b : Bool) :=
  balance b ((word k b).map Site.leaf) (Nat.clog 2 k)

def rotations (k : ℕ) := armRows k false ++ armRows k true

variable [Nonempty α] (d : S → Bool) (I : Finset α)

theorem generate (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid)
    (he : (stem b xs p).support ⊆ E) :
    ∃ r : Row S, r = shape b xs ∧ r.n = xs.length / 2 ∧ r.b = b ∧
      ∀ h : ℝ, ∃ fs : List (Op (Space S α)),
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ Recorded d I h b E p.support r fs ∧
      ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by sorry

theorem fixed_path (b : Bool) (n : ℕ) (E : Finset S) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) (he : (stem b xs .empty).support ⊆ E) :
    ∃ (s : Site S) (rows : List (Row S)), rows = balance b xs n ∧ s = root b xs n ∧ height s ≤ u+n+1 ∧ rows.length ≤ n ∧
      (∀ r ∈ rows, r.n ≤ 2^n ∧ r.b = b ∧ r.Valid E) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches d I h) rows ls ∧
        Move d I h (stem b xs .empty) s ls.flatten.reverse.prod := by sorry

theorem fixed_half (I : Finset α) (b : Bool) (k : ℕ) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      rows = armRows k b ∧ s = branch k b ∧ height s ≤ Nat.clog 2 k + 1 ∧ rows.length ≤ Nat.clog 2 k ∧
      (∀ r ∈ rows, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) rows ls ∧
        Move Prod.fst I h (half b (word k b)) s ls.flatten.reverse.prod := by sorry

theorem template (k : ℕ) (I : Finset α) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      rows = rotations k ∧ s = tree k ∧ s.Valid ∧ QueryCut.Arms Prod.fst s ∧ s.leaves = (comb k).leaves ∧
      height s ≤ Nat.clog 2 k + 2 ∧ rows.length ≤ 2*Nat.clog 2 k ∧
      (∀ r ∈ rows, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) rows ls ∧
        Move Prod.fst I h (comb k) s ls.flatten.reverse.prod := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Query Cut Level Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Alphabet intervals in a simultaneous row of cuts

The index is a *depth*. All nontrivial intervals at that depth occur for
each participating site. Right masks are the actual upper halves, so their
offsets and lengths can be read off from the endpoints.
-/
set_option autoImplicit false
namespace FourierSchur.QueryCutLevel
open Finset TwistSites QueryKey
open QueryCapacity (Rect)
variable {S : Type*} [DecidableEq S] {d k : ℕ}

abbrev Entry (S : Type*) (d : ℕ) := Rect S (Fin d) × Finset (Fin d)
abbrev Row (S : Type*) (d : ℕ) := List (Entry S d)

structure Level (k : ℕ) (row : Row S d) : Prop where
  cells : ∀ r ∈ row, 2 ≤ r.1.I.card ∧ ∀ j ∈ r.1.I, r.1.I = interval k j
  masks : ∀ r ∈ row, r.2 ⊆ r.1.I ∧ (left r.1.I r.2).card = r.1.I.card / 2 ∧
    r.2.card = (r.1.I.card+1)/2
  split : ∀ r ∈ row, ∀ j ∈ r.1.I, j ∈ r.2 ↔ (window k j).1 + r.1.I.card / 2 ≤ j.val
  cover : ∀ r ∈ row, ∀ s ∈ r.1.sites, ∀ j : Fin d, 2 ≤ (interval k j).card →
    ∃ w ∈ row, s ∈ w.1.sites ∧ j ∈ w.1.I

theorem Level.empty (k : ℕ) : Level (S:=S) (d:=d) k [] := by sorry

theorem Level.append {xs ys : Row S d} (hx : Level k xs) (hy : Level k ys) :
    Level k (xs ++ ys) := by sorry

/-- The stronger local invariant used while zipping sibling subtrees. -/
structure Local (A Z : Finset S) (I : Finset (Fin d)) (k : ℕ) (row : Row S d) : Prop where
  cells : ∀ r ∈ row, 2 ≤ r.1.I.card ∧ ∀ j ∈ r.1.I, r.1.I = interval k j
  masks : ∀ r ∈ row, r.2 ⊆ r.1.I ∧ (left r.1.I r.2).card = r.1.I.card / 2 ∧
    r.2.card = (r.1.I.card+1)/2
  split : ∀ r ∈ row, ∀ j ∈ r.1.I, j ∈ r.2 ↔ (window k j).1 + r.1.I.card / 2 ≤ j.val
  sites : ∀ r ∈ row, r.1.sites = A ∪ Z ∧ A.Nonempty ∧ Z.Nonempty
  cover : A.Nonempty → Z.Nonempty → ∀ j ∈ I, 2 ≤ (interval k j).card →
    ∃ w ∈ row, j ∈ w.1.I

variable {A Z : Finset S} {I J : Finset (Fin d)}

theorem Local.empty (h : A.Nonempty → Z.Nonempty → ∀ j ∈ I, (interval k j).card < 2) :
    Local A Z I k [] := by sorry

theorem Local.level {xs : Row S d} (hx : Local A Z univ k xs) :
    Level k xs := by sorry

theorem Local.combine {xs ys : Row S d} (hx : Local A Z (right I J) k xs)
    (hy : Local A Z (left I J) k ys) : Local A Z I k (xs ++ ys) := by sorry

end FourierSchur.QueryCutLevel

end

-- Query Cut Level Track
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Tracking a depth-dependent invariant under parallel cuts -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutLevel
open QueryCutTemplate (Matches)
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

abbrev Rule (S α : Type*) := ℕ → List (Rect S α × Finset α) → Prop

def Track (Q : Rule S α) (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α) :
    ℕ → List (Finset ℕ) → (ℝ → Op (Space S α)) → Prop
  | _, [], X => ∀ h, X h = 1
  | n, B :: bs, X => ∃ (rs : List (Rect S α × Finset α)) (zs : ℝ → List (Wire S α))
      (Y : ℝ → Op (Space S α)),
      (∀ h, List.Forall₂ (Matches d h) rs (zs h) ∧ Batch d h E I B (zs h) ∧
        (∀ g ∈ zs h, P g.1)) ∧
      Q n rs ∧ Track Q P d E I (n+1) bs Y ∧ ∀ h, X h = Y h * ((zs h).map Prod.snd).prod

variable {n m : ℕ} {Q R W : Rule S α} {P : Rect S α → Prop} {bs cs : List (Finset ℕ)} {X Y : ℝ → Op (Space S α)}

theorem Track.at_time (hx : Track Q P d E I n bs X) (h : ℝ) :
    QueryCut.TrackFor P d h E I bs (X h) := by sorry

theorem Track.rows (hx : Track Q P d E I n bs X) :
    ∃ rows : List (List (Rect S α × Finset α)), (∀ i (hi : i < rows.length), Q (n+i) rows[i]) ∧
      ∀ h : ℝ, ∃ zs : List (List (Wire S α)),
      List.Forall₂ (List.Forall₂ (Matches d h)) rows zs ∧
      List.Forall₂ (Batch d h E I) bs zs ∧
      (zs.map fun row => (row.map Prod.snd).prod).reverse.prod = X h := by sorry

theorem idle (Q : Rule S α) (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α)
    (n : ℕ) (bs : List (Finset ℕ)) (hq : ∀ m ≥ n, Q m []) :
    Track Q P d E I n bs (fun _ => 1) := by sorry

theorem Track.erase (hx : Track Q P d E I n bs X) : Track Q (fun _ => True) d E I n bs X := by sorry

theorem Track.shift (hx : Track Q P d E I n bs X)
    (hq : ∀ i, i < bs.length → ∀ xs, Q (n+i) xs → W (m+i) xs) :
    Track W P d E I m bs X := by sorry

theorem Track.par (hx : Track Q P d E I n bs X) (hy : Track R P d F J n bs Y)
    (hq : ∀ i xs ys, Q i xs → R i ys → W i (xs ++ ys))
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ h g z, InBox d h E I g → InBox d h F J z → P g.1 → P z.1 → Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    Track W P d T K n bs (fun h => X h * Y h) := by sorry

theorem Track.seq (hx : Track Q P d E I n bs X) (hy : Track Q P d E I (n+bs.length) cs Y) :
    Track Q P d E I n (bs ++ cs) (fun h => Y h * X h) := by sorry

end FourierSchur.QueryCutLevel

end
end

-- Query Key Static
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Static site-pair names and side bits in the cut schedule -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QueryKey
open Finset QueryCapacity
open scoped Classical
variable {n d : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {row : Layer S d} {r t : Item S d} {s : S}

structure Static (row : Layer S d) : Prop where
  sep : ∀ r ∈ row, Disjoint r.1.A r.1.B
  tied : ∀ r ∈ row, ∀ t ∈ row, ∀ s ∈ r.1.sites, s ∈ t.1.sites →
    r.1.A = t.1.A ∧ r.1.B = t.1.B
  nonempty : ∀ r ∈ row, r.1.sites.Nonempty

variable {m : S → Bool} {h : ℝ} {zs : List (Wire S (Fin d))}

theorem link (hm : List.Forall₂ (QueryCutTemplate.Matches m h) row zs) (hr : r ∈ row) :
    ∃ g ∈ zs, g.1 = r.1 := by sorry

theorem tied_of_pairwise (hs : zs.Pairwise (fun g t => QueryCut.Aligned g.1 t.1))
    {g w : Wire S (Fin d)} (hg : g ∈ zs) (hw : w ∈ zs)
    (hs₁ : s ∈ g.1.sites) (hs₂ : s ∈ w.1.sites) :
    g.1.A = w.1.A ∧ g.1.B = w.1.B := by sorry

theorem of_batch {E : Finset S} {I : Finset (Fin d)} {B : Finset ℕ}
    (hm : List.Forall₂ (QueryCutTemplate.Matches m h) row zs)
    (hb : QueryCut.Batch m h E I B zs) : Static row := by sorry

theorem Static.arms_eq (hs : Static row) (hr : r ∈ row) (he : s ∈ r.1.sites) :
    arms row s = r.1.sites := by sorry

omit [Fintype S] in
theorem Static.side_left (hs : Static row) (hr : r ∈ row) (he : s ∈ r.1.A) :
    side row s = false := by sorry

omit [Fintype S] in
theorem side_right (hr : r ∈ row) (he : s ∈ r.1.B) : side row s = true := by sorry

omit [Fintype S] [DecidableEq S] in
theorem index_common (e : Fin n ≃ S) {A Z : Finset S} (ha : A.Nonempty) (hz : Z.Nonempty)
    (h : index e A = index e Z) : ∃ s ∈ A, s ∈ Z := by sorry

omit [Fintype S] in
theorem Static.index_eq (hs : Static row) (e : Fin n ≃ S) (hr : r ∈ row) (ht : t ∈ row)
    (he : index e r.1.sites = index e t.1.sites) : r.1.A = t.1.A ∧ r.1.B = t.1.B := by sorry

end FourierSchur.QueryKey

end
end

-- Query Segments Static
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A common three-frequency field for all control branches

The right letter masks are read from the template before any parameter
is chosen. The matrices of the individual connections can vary with it.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QuerySegmentsStatic
open Finset TwistSites TwistData TwistSignal MixedConnection
open HilbertConnection QueryCapacity Connection QuerySegmentsWire
open QueryCutTemplate (Matches)
open QueryCut (Solid Aligned)

variable {S α : Type} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {o : S → Bool} {E : Finset S} {h : ℝ} {I : Finset α} {sizes : Finset ℕ}
  {rs : List (Rect S α × Finset α)} {xs : List (Wire S α)}

def drive (o : S → Bool) (h t : ℝ) (r : Rect S α × Finset α) :=
  residue h (weighted o r.1.A r.1.B r.1.I r.2 t)

theorem commute (o : S → Bool) (h s t : ℝ) {r : Rect S α × Finset α}
    (hc : ∀ z ∈ rs, Apart r.1 z.1) :
    Commute (drive o h s r) (rs.map (drive o h t)).sum := by sorry

theorem supports (hm : List.Forall₂ (Matches o h) rs xs) :
    rs.map Prod.fst = xs.map Prod.fst := by sorry

theorem signal (hm : List.Forall₂ (Matches o h) rs xs)
    (hx : QueryCapacity.Batch o h E I sizes xs) :
    ∃ X : Signal (Op (Space S α)), X.limit (xs.map Prod.snd).prod ∧
      ∀ t, X.wave t = (rs.map (drive o h t)).sum := by sorry

def item (rs : List (Rect S α × Finset α)) (i : Fin rs.length) := (rs.get i).1

structure Regular (o : S → Bool) (rs : List (Rect S α × Finset α)) : Prop where
  pulse : Pulse (item rs)
  aligned : ∀ i j, Aligned (item rs i) (item rs j)
  live : ∀ i, (item rs i).sites.Nonempty ∧ (item rs i).I.Nonempty
  sides : ∀ i, (item rs i).A.Nonempty ∧ (item rs i).B.Nonempty
  solid : ∀ i, Solid o (item rs i).A ∧ Solid o (item rs i).B

theorem regular (hm : List.Forall₂ (Matches o h) rs xs) (hx : QueryCut.Batch o h E I sizes xs) :
    Regular o rs := by sorry

end FourierSchur.QuerySegmentsStatic

end
end

-- Two Groups Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Concrete Hecke realization, uniform parameters and variable lengths

One balanced alphabet tree is chosen per dimension. The phase schedule
depends only on the precision and the common logarithmic size bound.
All amplitudes of the length, parameter and reference registers are
retained in the direct-sum error estimate.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.TwoGroupsCoherent
open Matrix Set PrefixCoordinates HeckeEncoding PhaseLogCoherent
open PhaseLogCalls PhaseLogInverse PhaseLogResult PhaseLogRetained
open TwoGroupsConclusion TwoGroupsSibling TwistTree

def canonical (d : ℕ) := (balanced_tree (Finset.univ : Finset (Fin d))).choose

theorem tree (d : ℕ) : Ordered (canonical d) ∧ Balanced (canonical d) ∧
    depth (canonical d) = Nat.clog 2 d := by sorry

def family (k d : ℕ) [Nonempty (Fin d)] := S k (canonical d)

theorem phases (k d : ℕ) [Nonempty (Fin d)] :
    family k d 0 = 1 ∧ ∀ x : Labels k d, ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧ ContinuousOn φ (Icc (-1:ℝ) 0) ∧
      ∀ h ∈ Icc (-1:ℝ) 0, family k d h *ᵥ (fun i => Wref k d 0 i x) =
        Transport.cis (φ h) • (fun i => Wref k d h i x) := by sorry

theorem levels (k d : ℕ) [Nonempty (Fin d)] (h : ℝ) :
    ∃ (s : Site (Sites k)) (ls : List (List (O k d))),
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Layer Prod.fst Finset.univ h l) ∧
      Rounds (Slice Prod.fst h Finset.univ Finset.univ) ((Nat.clog 2 k+2) * Nat.clog 2 d)
        (eval Prod.fst h (canonical d) s) ∧
      eval Prod.fst h (canonical d) s * ls.flatten.reverse.prod = op k d (family k d h) := by sorry

def act (k d : ℕ) [Nonempty (Fin d)] (n p : ℕ) (h : ℝ) :=
  run (family k d) (program n p h)

theorem coherent {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p n : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧
        (∀ h ∈ Icc (-1:ℝ) 0, program n p h = (program n p (-1)).map (scale (-h)) ∧
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2) ∧
        ∀ (Γ : Type) [Fintype Γ] (k d : Γ → ℕ) [∀ j, Nonempty (Fin (d j))]
          (h : Γ → ℝ), (∀ j, h j ∈ Icc (-1:ℝ) 0) →
          (∀ j, (k j:ℝ) ≤ Real.exp L) → (∀ j, (d j:ℝ) ≤ Real.exp L) →
          (∀ j, ‖(Matrix.toEuclideanLin (run (family (k j) (d j)) (backwards (program n p (h j))) *
            Wref (k j) (d j) (h j) - Wref (k j) (d j) 0)).toContinuousLinearMap‖ ≤
              Real.exp (-A*L)) ∧
          ∀ x : ∀ j, Labels (k j) (d j) → ℂ,
            (∑ j, ∑ i, ‖(act (k j) (d j) n p (h j) *ᵥ (Wref (k j) (d j) 0 *ᵥ x j) -
              Wref (k j) (d j) (h j) *ᵥ x j) i‖ ^ 2) ≤
              Real.exp (-A*L)^2 * ∑ j, ∑ a, ‖x j a‖^2 := by sorry

end FourierSchur.TwoGroupsCoherent

end
end

-- Rect Create Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Reversible preparation of the controlled rectangular register -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RectCreate
open RectRegisters RectWire BitCircuit RoutingCircuit NandCompiler Model
open GridFlagAux (code_pair)
variable {N d v b : ℕ}

def output (i : Item N d v) :=
  ((copy i,i.metaData),i.last,pad i.last (SchurBasis.μ i.top).val,complete i)

theorem input_code (i : Item N d v) : code (initial i) = i.input := by sorry

theorem output_code (i : Item N d v) : code (output i) = join i.tag i.first := by sorry

theorem forward (he : N = d*v) (hd : d ≤ N+1) (hv : v ≤ N+1)
    (ho : From (copy (N:=N) (d:=d) (v:=v)) order b)
    (hm : From (copy (N:=N) (d:=d) (v:=v)) Item.metaData b) :
    From initial (output (N:=N) (d:=d) (v:=v)) (2*b+2+(N*4+1)*per N) := by sorry

theorem inverse :
    From (output (N:=N) (d:=d) (v:=v)) initial ((N*4+1)*per N) := by sorry

end FourierSchur.RectCreate

end
end

-- Rect Replace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. A clean reversible replacement on the actual FJ registers -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RectReplace
open RectRegisters RectWire BitCircuit
open Tableaux (Word)
variable {N d v : ℕ}

abbrev Tags (N d v : ℕ) :=
  Packet N × Fin (N+1) × Word N (v+N) × Word N (v+N) × Word N (d+N) × Word N (d+N)

abbrev Body (N d : ℕ) :=
  (Fin (N+1) × Word N d) × Fin (N+1) × Word N (d+N) × Packet N

def allowance (N : ℕ) := 40*N*(Nat.clog 2 (N+1)+1)

def budget (N : ℕ) :=
  192*(2*RectWire.budget N + (N*4+1)*RectCreate.per N) + 3*allowance N

theorem wide (m N : ℕ) (h : m ≤ N) : Nat.clog 2 (m+N) ≤ Nat.clog 2 (N+1)+1 := by sorry

theorem fin_width (m : ℕ) : width (Fin m) = Nat.clog 2 m := by sorry

theorem registers (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    width (Tags N d v × Body N d) + width (Body N d) ≤ allowance N := by sorry

theorem budget_bound : ∃ C : ℕ, ∀ N, 2 ≤ N →
    budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by sorry

theorem physical (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (source (N:=N) (v:=v) hd) (target hd) (budget N) := by sorry

end FourierSchur.RectReplace

end
end

-- Hodge Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Coherent complementary map on the two ordered halves -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeMiddle
open HodgeCode RectSpec Model NandCompiler BitCircuit

def cost (N d v : ℕ) := bill N d v (HodgeComplement.cost N d v)

theorem reach (N d v : ℕ) (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (fun p : Pair N d v => ket (code (p.C,p.Z)))
      (fun p => kernel p.m p.u p.a p.b p.y p.z • ket (code (p.C,p.Y))) (cost N d v) := by sorry

theorem cost_le (N d v : ℕ) (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    cost N d v ≤ 10000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.HodgeMiddle

end
end

-- Cut Insert Exists
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Legal insertion on the interlacing support. Retained letters have
no effect on the residual tableau. Only the inequality immediately above
the inserted row needs the interlacing hypothesis. -/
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

variable {p : Labels k (r+d+1)} {a : Labels m (r+d)} {z : Residual m r d}
  {e : Bool → Fin m → Fin k}

def Interlaces (a : Labels m (r+d)) (z : Residual m r d) : Prop :=
  ∀ f b i, i < d → input f b a (r+i) ≤ output f b z i

def expanded (e : Bool → Fin m → Fin k) (z : Residual m r d)
    (b : Bool) (i : Fin k) : Fin r ⊕ ℕ :=
  if h : i ∈ Set.range (e b) then flat z b h.choose else Sum.inr d

theorem expanded_kept (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (i : Fin m) : expanded e z b (e b i) = flat z b i := by sorry

theorem expanded_lt (e : Bool → Fin m → Fin k) (z : Residual m r d)
    (b : Bool) (i : Fin k) (j : ℕ) (h : expanded e z b i = Sum.inr j) : j < d+1 := by sorry

theorem expanded_last (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (i : Fin k) : row p b i = r+d ↔ expanded e z b i = Sum.inr d := by sorry

theorem tally_last (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (f : ℕ) : tally (expanded e z b) f d = input f b p (r+d) := by sorry

theorem tally_upper (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (f : ℕ) (i : ℕ) (hi : i < d) :
    tally (expanded e z b) f i = output (trim f b p) b z i := by sorry

theorem tally_zero (e : Bool → Fin m → Fin k) (z : Residual m r d)
    (b : Bool) (f : ℕ) (i : ℕ) (hi : d < i) : tally (expanded e z b) f i = 0 := by sorry

theorem expanded_order (ha : Deletes (r+d) p a e) (hz : Interlaces a z)
    (b : Bool) (f : ℕ) : Antitone (tally (expanded e z b) f) := by sorry

theorem trim_final (ha : Deletes (r+d) p a e) (b : Bool) : trim k b p = m := by sorry

theorem expanded_final (ha : Deletes (r+d) p a e) (z : Residual m r d) :
    tally (expanded e z false) k = tally (expanded e z true) k := by sorry

theorem inserts_exists (ht : 1 < t) (ha : Deletes (r+d) p a e) (hz : Interlaces a z) :
    ∃ y : Residual k r (d+1), Inserts p y a z := by sorry

theorem inserts_unique (ht : 1 < t) (ha : Deletes (r+d) p a e) (hz : Interlaces a z) :
    ∃! y : Residual k r (d+1), Inserts p y a z := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Insert Recorded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The lower steps are reinserted at their original times even after
several successive deletions. Both masks are read on the original clock. -/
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

variable {c u : ℕ}

structure Upper (p : Labels k c) (a : Labels m u)
    (e : Bool → Fin m → Fin k) : Prop where
  mono : ∀ b, StrictMono (e b)
  kept : ∀ b i, i ∈ Set.range (e b) ↔ row p b i < u
  rows : ∀ b i, row p b (e b i) = row a b i

def Recorded (p : Labels k (r+c)) (y : Residual k r c)
    (a : Labels m (r+d)) (z : Residual m r d) : Prop :=
  ∃ e, Upper p a e ∧
    (∀ b i, flat y b (e b i) = flat z b i) ∧
    (∀ b i, r+d ≤ row p b i → flat y b i = Sum.inr (row p b i - r))

theorem Upper.card {p : Labels k c} {a : Labels m u} {e : Bool → Fin m → Fin k}
    (h : Upper p a e) (b : Bool) :
    m = (univ.filter fun i => row p b i < u).card := by sorry

theorem Upper.unique {p : Labels k c} {a a' : Labels m u} {e e' : Bool → Fin m → Fin k}
    (h : Upper p a e) (h' : Upper p a' e') : a = a' ∧ e = e' := by sorry

theorem Upper.lift {p : Labels k (c+1)} {q : Labels n c} {a : Labels m u}
    {f : Bool → Fin n → Fin k} {e : Bool → Fin m → Fin n}
    (h : Upper q a e) (hu : u ≤ c) (hq : Deletes c p q f) :
    Upper p a (fun b => f b ∘ e b) := by sorry

theorem Recorded.refl (p : Labels k (r+d)) (y : Residual k r d) : Recorded p y p y := by sorry

theorem Recorded.lift {p : Labels k (r+c+1)} {y : Residual k r (c+1)}
    {q : Labels n (r+c)} {x : Residual n r c} {a : Labels m (r+d)} {z : Residual m r d}
    (h : Recorded q x a z) (hd : d ≤ c) (hy : Inserts p y q x) :
    Recorded (c := c+1) (r := r) p y a z := by sorry

theorem Recorded.output_unique {p : Labels k (r+c)} {y y' : Residual k r c}
    {a : Labels m (r+d)} {z : Residual m r d}
    (h : Recorded p y a z) (h' : Recorded p y' a z) : y = y' := by sorry

theorem Recorded.input_unique {p : Labels k (r+c)} {y : Residual k r c}
    {a a' : Labels m (r+d)} {z z' : Residual m r d}
    (h : Recorded p y a z) (h' : Recorded p y a' z') : a = a' ∧ z = z' := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 5.6, amplitude comparison for a single appended row. The
residual row numbers and the threshold are zero-based. The identities
are for the actual alphabet split and the delete/split/insert matrix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatio
open HeckeEncoding HeckeFactor HeckeSplit
open CutRatioDelete CutRatioSmall CutRatioPrefix CutRatioProjection
open AlphabetMask (low)
open CutLaw (input output)
open ThresholdProject (chosenMask)

variable {k r d m Δ M : ℕ} {t : ℝ}

theorem residual_dominates (ht : 1 < t)
    {p : Labels k (r+d+1)} {y : Residual k r (d+1)} (hal : Aligned p y)
    (u : Labels y.1.1.val (d+1)) (hu : U (low r (d+1)) k t ⟨y.1,u⟩ p ≠ 0) :
    Dominates d y.2 u := by sorry

theorem inserted_ratio (ht : 1 < t) {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a : Labels m (r+d)} {z : Residual m r d} (h : Inserts p y a z) :
    gamma t d y.2 • U (low r (d+1)) k t y p =
      gamma t (r+d) p • U (low r d) m t z a := by sorry

theorem aligned_ratio (ht : 1 < t) {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) :
    gamma t d y.2 • U (low r (d+1)) k t y p =
      gamma t (r+d) p • CutInsert.V k r d t y p := by sorry

theorem matched (ht : 1 < t) (_hd : 0 < d) (hΔ : Δ ≤ d)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1)) (h : Matches Δ p y) :
    small t Δ d y.2 • U (low r (d+1)) k t y p =
      small t (r+Δ) (r+d) p • CutInsert.V k r d t y p := by sorry

theorem input_bound (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (p : Labels k (r+d+1)) :
    RowCut.DiagonalEntry (t⁻¹^2) Δ (4*M+4*M*M) (small t (r+Δ) (r+d) p) := by sorry

theorem output_bound (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (y : Residual k r (d+1)) :
    RowCut.DiagonalEntry (t⁻¹^2) Δ (4*M+4*M*M) (small t Δ d y.2) := by sorry

theorem diagonal_positive (ht : 1 < t) (hΔ : Δ ≤ d)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1)) :
    0 < small t (r+Δ) (r+d) p ∧ 0 < small t Δ d y.2 := by sorry

theorem diagonal_close (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M)
    (hsmall : ((4*M+4*M*M : ℕ) : ℝ)*(t⁻¹^2)^Δ ≤ 1/2)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1)) :
    |small t (r+Δ) (r+d) p - 1| + |small t Δ d y.2 - 1| ≤
      4*(((4*M+4*M*M : ℕ) : ℝ)*(t⁻¹^2)^Δ) := by sorry

end FourierSchur.CutRatio

end
end

-- Init Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix D.4. The sharp operator norm on the worst Fourier shape -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.InitExact
open Matrix Tableaux HeckePermutation InitFlag InitOverlap
variable {k d : ℕ}

theorem single {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : Matrix Y X ℂ) (p : X → ℝ)
    (h : Dᴴ * D = diagonal (fun i => (p i : ℂ))) (i : X) :
    0 ≤ p i ∧ p i ≤ ‖D.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by sorry

theorem mode {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype Z] [DecidableEq Z] {A B : Matrix Y X ℂ} (ha : Aᴴ * A = 1)
    (hb : Bᴴ * B = 1) (U : Matrix Z X ℂ) (hv : U * Uᴴ = 1) (c : Z → ℝ)
    (h : Aᴴ * B = Uᴴ * Matrix.diagonal (fun i => (c i : ℂ)) * U) (l : Z) :
    0 ≤ 2 * (1 - c l) ∧
      2 * (1 - c l) ≤ ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by sorry

theorem entry (hd : 0 < d) (hk : k ≤ d) (l : FourierLabel k) :
    0 ≤ 2 * (1 - factor d l.1) ∧
      2 * (1 - factor d l.1) ≤
        ‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by sorry

theorem worst_shape (hd : 0 < d) (hk : k ≤ d) :
    IsGreatest (Set.range (fun a : Shape k => 2 * (1 - factor d a)))
      (‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by sorry

end FourierSchur.InitExact

end
end

-- Init Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. The two flag estimates uniformly over all lengths -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.InitCoherent
open Matrix Tableaux HeckePermutation InitFlag InitOverlap InitHalving InitStep InitDecay
open HeckeEncoding (Labels principal)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y Z : ι → Type}
variable [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]

theorem iso (A : ∀ i, Matrix (Y i) (X i) ℂ) (h : ∀ i, (A i)ᴴ * A i = 1) :
    (blockDiagonal' A)ᴴ * blockDiagonal' A = 1 := by sorry

theorem gram (A B : ∀ i, Matrix (Y i) (X i) ℂ)
    (c : ∀ i, X i → ℂ) (h : ∀ i, (A i)ᴴ * B i = diagonal (c i)) :
    (blockDiagonal' A)ᴴ * blockDiagonal' B = diagonal (fun p => c p.1 p.2) := by sorry

end

variable {M d b j r : ℕ} {L : ℝ}
abbrev Length (M : ℕ) := Fin (M+1)

def start (M d : ℕ) :
    Matrix (Σ i : Length M, Register i.val d) (Σ i : Length M, Perm i.val) ℂ :=
  blockDiagonal' (fun i : Length M => J i.val d)

def target (M d : ℕ) :
    Matrix (Σ i : Length M, Register i.val d) (Σ i : Length M, Perm i.val) ℂ :=
  blockDiagonal' (fun i : Length M => clean (V i.val d))

def full (M : ℕ) :
    Matrix (Σ i : Length M, FourierLabel i.val) (Σ i : Length M, Perm i.val) ℂ :=
  blockDiagonal' (fun i : Length M => F i.val)

theorem full_rows (M : ℕ) : full M * (full M)ᴴ = 1 := by sorry

theorem initial_gram (hm : M ≤ d) :
    (start M d)ᴴ * target M d = (full M)ᴴ *
      diagonal (fun p => (factor d p.2.1 : ℂ)) * full M := by sorry

theorem initialization (hd : 0 < d) (hm : M ≤ d) :
    ‖(start M d - target M d).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      4*(M:ℝ)^2/d := by sorry

abbrev Output (M j : ℕ) := Σ i : Length M,
  AlphabetMask.Pair i.val j ⊕ AlphabetMask.Pair i.val (2*j)

abbrev Inputs (M r : ℕ) := Σ i : Length M, Labels i.val r

def halve (M : ℕ) (h : r ≤ j) (t : ℝ) :
    Matrix (Output M j) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M =>
    step (k:=i.val) h (show j ≤ 2*j by omega) t

def nextStage (M : ℕ) (h : r ≤ j) :
    Matrix (Output M j) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => ideal (k:=i.val) h (2*j)

theorem next_iso (M : ℕ) (h : r ≤ j) :
    (nextStage M h)ᴴ * nextStage M h = 1 := by sorry

theorem halve_iso (M : ℕ) (h : r ≤ j) {t : ℝ} (ht : 0 < t) :
    (halve M h t)ᴴ * halve M h t = 1 := by sorry

def amplitude (M r j : ℕ) (t : ℝ) (p : Inputs M r) : ℝ :=
  AlphabetRestriction.coefficient p.2.1.val (principal t (2*j))
    (Fin.castLE (show j ≤ 2*j by omega))

theorem halve_gram (M : ℕ) (h : r ≤ j) {t : ℝ} (ht : 0 < t) :
    (nextStage M h)ᴴ * halve M h t =
      Matrix.diagonal (fun p => (amplitude M r j t p : ℂ)) := by sorry

theorem amplitude_lower (M : ℕ) (hb : 1 ≤ b) (hj : 0 < j)
    (hr : r + Encoding.up r b ≤ j) (hl : 0 < L) (p : Inputs M r) :
    1 - M * Real.exp (-2*Real.pi*L^2) ≤ amplitude M r j (parameter b j L) p := by sorry

theorem halving (M : ℕ) (hb : 1 ≤ b) (hj : 0 < j)
    (hr : r + Encoding.up r b ≤ j) (hl : 0 < L) :
    ‖(nextStage M (show r ≤ j by omega) -
      halve M (show r ≤ j by omega) (parameter b j L)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      2 * (M * Real.exp (-2*Real.pi*L^2)) := by sorry

end FourierSchur.InitCoherent

end
end

-- Shear End Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3 on an arbitrary joint input

The input space consists of a reference, a retained encoded matrix,
and the finite degree cutoff. This file derives the conditional
normalizations used in the blockwise proofs, including all zero fibers.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ShearEndJoint

open Model Finset Matrix Control
open ShearGatesWords (Block)
open ShearGatesReference ShearGatesNumbers ShearGatesPhysical
open ShearGatesDecode (lift)
open ShearGatesTensor (Joint)
open ShearEndAction ShearEndAggregate ShearEndRegister ShearEndCircuit ShearEndUnitary
open scoped Classical

variable {R : Type} [Fintype R] {n p l κ t a : ℕ}

abbrev Fibers (n p l : ℕ) := PiLp 2 (fun _ : Block n p => Occupation n l)
abbrev State (R : Type) (n p l : ℕ) := PiLp 2 (fun _ : R => Fibers n p l)

def operator (U : Block n p → Mat n) : State R n p l ≃ₗᵢ[ℂ] State R n p l :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : R =>
    LinearIsometryEquiv.piLpCongrRight 2 fun h => extended l (U h)

def encode (κ t a : ℕ) (v : State R n p l) : Joint R (widthAll n p κ t + a) :=
  registered κ t a (cutoff n l) (fun _ _ => (1:ℂ)) (fun r h => coefs n l (v r h))

def weights (v : State R n p l) (r : R) (h : Block n p) : ℂ := ‖v r h‖

def normalized (v : State R n p l) (r : R) (h : Block n p) : Coeff n :=
  (weights v r h)⁻¹ • coefs n l (v r h)

theorem weight_norm (v : State R n p l) (hv : ‖v‖ = 1) :
    ∑ r, ∑ h, ‖weights v r h‖^2 = 1 := by sorry

omit [Fintype R] in
theorem weight_ne (v : State R n p l) (r : R) (h : Block n p) :
    weights v r h ≠ 0 ↔ v r h ≠ 0 := by sorry

omit [Fintype R] in
theorem conditional_norm (v : State R n p l) (r : R) (h : Block n p)
    (hz : weights v r h ≠ 0) : ∑ j ∈ cutoff n l, ‖normalized v r h j‖^2 = 1 := by sorry

omit [Fintype R] in
theorem restore (v : State R n p l) (r : R) (h : Block n p) :
    weights v r h • collect l (normalized v r h) = v r h := by sorry

omit [Fintype R] in
theorem assemble {v : State R n p l} {μ : R → Block n p → ℂ}
    {x : R → Block n p → Coeff n}
    (h : ∀ r z, μ r z • collect l (x r z) = v r z) :
    registered κ t a (cutoff n l) μ x = encode κ t a v := by sorry

theorem transformed (v : State R n p l) (U : Block n p → Mat n) :
    registered κ t a (cutoff n l) (weights v) (output l U (normalized v)) =
      encode κ t a (operator U v) := by sorry

open ShearGatesFactors ShearEndWires

/-- Removing the auxiliary labels identifies exactly the paper's count basis. -/
def signal (n l : ℕ) : ↥(cutoff n l) ≃ {u : Coordinate n → ℕ // ∑ j, u j ≤ l} where
  toFun u := ⟨u.val ∘ Sum.inl,by
    have h := degree u.val u.property
    rw [Fintype.sum_sum_type] at h
    exact le_trans (Nat.le_add_right _ _) h⟩
  invFun v := ⟨Sum.elim v.val 0,ShearEndAction.mem.mpr ⟨by
    rw [Fintype.sum_sum_type]
    simpa using v.property,fun _ => rfl⟩⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (aux n l u.val u.property i).symm
  right_inv _ := rfl

theorem vacuum_label (u : ↥(cutoff n l)) (i : Coordinate n) :
    ShearEndWires.label u.val ((order n).symm (Sum.inr i)) = 0 := by sorry

/-- The ideal block is the rowwise transpose substitution on the active modes. -/
theorem substitution {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (x : Occupation n l) (z : Field n) :
    occupied (cutoff n l) (coefs n l (extended l U x)) z =
      occupied (cutoff n l) (coefs n l x) (FiniteShears.rows Uᵀ z) := by sorry

theorem encode_norm (hn : 1 ≤ n) (hl : l ≤ n^2) (v : State R n p l) :
    ‖encode κ t a v‖ = ‖v‖ := by sorry

def Realizes (κ l : ℕ) (promise : Block n p → Mat n → Prop)
    (cost ε : ℝ) : Prop :=
  ∃ t a : ℕ, ((widthAll n p κ t + a : ℕ):ℝ) ≤ cost ∧
    ∃ C : Circuit (widthAll n p κ t + a),
      (C.length:ℝ) ≤ cost ∧ ((dagger C).length:ℝ) ≤ cost ∧
    ∀ (U : Block n p → Mat n) (R : Type) [Fintype R] (v : State R n p l),
      ‖v‖ = 1 → (∀ r h, v r h ≠ 0 → promise h (U h)) →
      ‖encode κ t a v‖ = 1 ∧ ‖encode κ t a (operator U v)‖ = 1 ∧
      ‖lift C (encode κ t a v) - encode κ t a (operator U v)‖ ≤ ε ∧
      ‖lift (dagger C) (encode κ t a (operator U v)) - encode κ t a v‖ ≤ ε

theorem direct {promise : Block n p → Mat n → Prop} {cost ε : ℝ}
    (hi : ShearEnd.Implements κ l promise cost ε) : Realizes κ l promise cost ε := by sorry

open ShearEndEncoder ShearEndBudget
variable {τ : ℝ}

theorem supplied (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Realizes (n:=n) (p:=p) κ l (ShearGates.Supplied κ d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by sorry

theorem lemma_E_3 (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Realizes (n:=n) (p:=p) κ l (ShearGates.Hamiltonian d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by sorry

end FourierSchur.ShearEndJoint

end
end

-- Query Pulse Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. One circuit for every retained branch

The gate library is needed only on the actual parameter tables of the
successive calls. The common list of generator labels makes their
composition well defined.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QueryPulse
open Model ElementaryFixed

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {κ : Type} [Fintype κ]
  {q k N G : ℕ} (P : PiLp 2 (fun _ : κ => K) →ₗᵢ[ℂ] Space N)
  (call : Fin q → W k → K → K)

def pack (x : κ → K) : Space N := P (WithLp.toLp 2 x)

def Tables (z : κ → RegisterWord q k) (i : Fin q) (t : κ → W k) : Prop :=
  ∃ n : ℕ, ∀ a, (z a)[n]? = some (i,t a)

def Priced (z : κ → RegisterWord q k) (G : ℕ) : Prop :=
  ∀ i t, Tables z i t → (∀ a, |val (t a)| ≤ 1) →
    ∃ c : Circuit N, c.length ≤ G ∧
      ∀ v : κ → K, run c (pack P v) = pack P (fun a => call i (t a) (v a))

theorem schedule_circuit (l : List (Fin q)) (z : κ → RegisterWord q k)
    (hs : ∀ a, (z a).map Prod.fst = l) (ha : ∀ a, ∀ x ∈ z a, |val x.2| ≤ 1)
    (hc : Priced P call z G) :
    ∃ c : Circuit N, c.length ≤ l.length * G ∧
      ∀ v : κ → K, run c (pack P v) = pack P (fun a => runRegisters call (z a) (v a)) := by sorry

theorem pack_error (x y : κ → K) :
    ‖pack P x - pack P y‖ = Real.sqrt (square (fun a => x a - y a)) := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Segments Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Charging a fixed digital pulse list at the routed Proposition 7.1 interface -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsBank
open Model QueryPhysical QueryCapacity

variable {M r D b n f p G R : ℕ} {X : Type} {lib : Library} {δ : ℝ}

/-- Both layout changes, including retained time words, are charged. -/
def Layout (p M r D b f : ℕ) (x y : X → Space n) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (t : ℕ) (sizes : Finset ℕ)
    (v w : X → I → RecordSet (2*M) b t) (β γ : X → I → ℂ),
    sizes.card ≤ 2 ∧ (∀ j ∈ sizes, 0 < j ∧ j ≤ r) ∧
    Reach x (packedState v β) f ∧ Reach y (packedState w γ) f ∧
    Schedule p D (requests M sizes) (sortedState v β) (sortedState w γ)

theorem reach_norm {m : ℕ} {x : X → Space n} {y : X → Space m}
    (h : Reach x y f) (i : X) : ‖y i‖ = ‖x i‖ := by sorry

theorem two_way {x y : X → Space n} (h : TwoWay x y f δ) : Close x y f δ := by sorry

def price (M b G R f : ℕ) := 2*f + fee M b G R

structure Bank (lib : Library) (p M r D G R : ℕ) (δ : ℝ) : Prop where
  compiles : Proposition71 lib p M r D G δ
  prices : Priced lib R
  tolerance : 0 ≤ δ
  sites : 0 < M
  letters : 0 < r
  scale : r ≤ D

theorem Layout.run (hB : Bank lib p M r D G R δ) {x y : X → Space n}
    (h : Layout p M r D b f x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Close x y (price M b G R f) (accuracy p M r D δ) := by sorry

open Duhamel QueryPulse ElementaryFixed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {q k : ℕ} {Y : Fin q → End E} (F : Flow Y) {J : Type}

def apply (z : J → RegisterWord q k) (v : J → E) : J → E :=
  fun j => evolve F (decode (z j)) 1 (v j)

/-- A physically routed sequence, in execution order. The generator index
is common to all branches. The retained digital angle is branch dependent. -/
inductive Trace (p M r D b f : ℕ) (enc : (J → E) → Space n) :
    ℕ → (J → RegisterWord q k) → (X → J → E) → Prop
| nil (v) : Trace p M r D b f enc 0 (fun _ => []) v
| cons {a : ℕ} (i : Fin q) (t : J → W k) (z : J → RegisterWord q k)
    (v : X → J → E) (ht : ∀ j, |val (t j)| ≤ 1)
    (layout : Layout p M r D b f (fun x => enc (v x))
      (fun x => enc (fun j => F.P i (val (t j)) (v x j))))
    (rest : Trace p M r D b f enc a z (fun x j => F.P i (val (t j)) (v x j))) :
    Trace p M r D b f enc (a+1) (fun j => (i,t j)::z j) v

theorem chain (hB : Bank lib p M r D G R δ) {a : ℕ}
    {enc : (J → E) → Space n} (hn : ∀ v w, (∀ j, ‖v j‖ = ‖w j‖) → ‖enc v‖ = ‖enc w‖)
    {z : J → RegisterWord q k} {v : X → J → E}
    (h : Trace F p M r D b f enc a z v) (hx : ∀ i, ‖enc (v i)‖ ≤ 1) :
    Close (fun x => enc (v x)) (fun x => enc (apply F z (v x)))
      (a * price M b G R f) (a * accuracy p M r D δ) := by sorry

end FourierSchur.QuerySegmentsBank

end
end

-- Query Pulse Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.1. Retained parameter and reference after pulse implementation

The branch index i selects an encoded connection parameter. The reference
coordinate j is arbitrary. The generator order is independent of i.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryPulse
open QuerySegments Duhamel Pulse

variable {E U K κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup K] [NormedSpace ℂ K] {q L p m r n : ℕ}
  {Y : Fin q → End E} {A Z : ℝ}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K) (call : Fin q → ℝ → K → K)

omit [CompleteSpace U] in
theorem implementation (F : Flow Y) (d : ℕ) (hL : 4 ≤ L)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+d)*L) * ‖v‖)
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (hl : w.length ≤ L^d)
    (v : E) (y : U) (hp : ‖e (evolve F w 1 v) - y‖ ≤ 2 * Real.exp (-(A+1)*L) * ‖v‖) :
    ‖execute call w (j (e v)) - j y‖ ≤ Real.exp (-A*L) * ‖v‖ := by sorry

def segmentBits (L p m r : ℕ) (A Z : ℝ) :=
  angleBits L (lengthExponent p m r A Z) m (A+1) Z

universe u

def Retained (L p m r n : ℕ) (A Z : ℝ) (W : κ → U →L[ℂ] U) : Prop :=
    ∃ w : κ → Pulse.Word (Fin q), ∀ b : Bool,
      let z := fun i => orient b (quantize (segmentBits L p m r (A+1) Z) (w i))
      (∀ i, (z i).map Prod.fst =
          orientedPattern b L p q (n * meshSize L p m r (A+1) Z) ∧
        (z i).length ≤ L^lengthExponent p m r (A+1) Z ∧ (∀ a ∈ z i, |a.2| ≤ 1)) ∧
      ∀ {J : Type u} (c : J → κ) (v : J → E), Summable (fun a => ‖v a‖^2) →
        let err := fun a => execute call (z (c a)) (j (e (v a))) -
          j (target b (W (c a)) (e (v a)))
        (Summable fun a => ‖err a‖^2) ∧
          Real.sqrt (square err) ≤ Real.exp (-A*L) * Real.sqrt (square v)

theorem retained (F : Flow Y) (hL : 4 ≤ L)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (W : κ → U →L[ℂ] U) (hu : ∀ i, Compiled e F L p m r n (A+1) Z (W i)) :
    Retained.{u} e j call L p m r n A Z W := by sorry

open Connection ConnectionCommute
variable [CompleteSpace E] {C : ℝ}

theorem retained_finite {G : Fin (q+1) → End E} {D : Fin (q+1) → U →L[ℂ] U}
    (call : Fin (q+1) → ℝ → K → K) (F : Flow G)
    (hl : Parameters L p m r (A+1) Z C)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e D G)
    (W X Y : κ → U →L[ℂ] U) (b : κ → ℝ)
    (hb : ∀ i, |b i| ≤ (L:ℝ)^r)
    (ht : ∀ i, 2*‖Y i‖+2*‖X i‖ ≤ Real.exp (C*L))
    (hX : ∀ i, X i = b i • ∑ a : Fin q, D a.succ) (hY : ∀ i, Y i = b i • D 0)
    (hw : ∀ i, Phi (X i) (Y i) (W i)) :
    Retained.{u} e j call L p m r 3 A Z W := by sorry

theorem retained_split {G : Fin 3 → End E} {D : Fin 3 → U →L[ℂ] U}
    (call : Fin 3 → ℝ → K → K) (F : Flow G)
    (hl : Parameters L p m r (A+1) Z C)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e D G)
    (W B P Q : κ → U →L[ℂ] U) (b : κ → ℝ)
    (hb : ∀ i, |b i| ≤ (L:ℝ)^r)
    (ht : ∀ i, twistCost (B i) (P i) (Q i) ≤ Real.exp (C*L))
    (hD : ∀ i a, Infinity.field (B i) (P i) (Q i) (sample a) = b i • D a)
    (hw : ∀ i, Split (B i) (P i) (Q i) (W i)) :
    Retained.{u} e j call L p m r 4 A Z W := by sorry

end FourierSchur.QueryPulse

end
end

-- C Build Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. All lists, with any fixed number of identity sites before,
after and between them, in one banded Boolean output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildFull
open CBuildBase CBuild CBuildLists CBuildBlank CBuildCoherent COneLaw BitCircuit CBuildPadding
open CBuildTheorem (system)
open CTwoRound (decode)
open Matrix Finset
variable {m n k L : ℕ} (s : Lists m n)

def input (L : ℕ) (p : Fin m → Bool) (U : Finset (Fin m)) : Input m L :=
  (encoded s L,p,fun j => decide (j ∈ U))

theorem read_eq (L : ℕ) (p : Fin m → Bool) (U : Finset (Fin m)) :
    read (generate m L (input s L p U)) = original (system s L) p U := by sorry

variable (e : Fin m → Fin k)

/-- The occupied sites of each individual list stay consecutive. -/
def Aligned : Prop :=
  ∀ b : Fin s.count, ∃ r, ∀ j : Fin (s.len b), (e (s.ix ⟨b,j⟩)).val = r + j.val

theorem active_tri (hN : 32*n ≤ 2^L) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) (i j : Fin m) (a b : Lane L)
    (h : (e i).val + 1 < (e j).val ∨ (e j).val + 1 < (e i).val) :
    original (system s L) p U (i,a) (j,b) = 0 := by sorry

theorem triangular (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) :
    Tridiagonal (enlarged e (original (system s L) p U)) := by sorry

theorem realized (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) :
    read (program e L (input s L p U)) = enlarged e (original (system s L) p U) := by sorry

theorem full_bounds (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) (J : Finset (Fin k)) (hJ : CFourRoute.Interval J) :
    Bounds (restrict (read (program e L (input s L p U))) J) ((2:ℝ)^(7500*L^2)) := by sorry

theorem padded_accuracy (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (i : Fin m) :
    let M := read (program e L (input s L p (Ici i)))
    |(restrict M univ)⁻¹ (CTwoSystem.idx (e i) (CBuildBand.u false))
      (CTwoSystem.idx (e i) CBuildBand.v) / 2 - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by sorry

end FourierSchur.CBuildFull

end
end

-- C One All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. A single input Hilbert space containing every legal choice
of retained controls, including simultaneously varying boundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.COne
open Model BitCircuit COneLaw COneCoherent
open CBuildLists (encoded)

variable {m n L : ℕ}

def BothWays {X I : Type} [Encoding I] {input : X → I} (hj : Function.Injective input)
    {d : X → Bits m → ℝ} (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1)
    (δ : ℝ) (K : ℕ) : Prop :=
  letI := Fintype.ofInjective _ (Encoding.inj.comp hj)
  ∃ a, a ≤ K ∧ ∃ c : Circuit (width I+m+a), c.length ≤ K ∧
    Implements c ((clean _ a).comp (source hj m)) ((clean _ a).comp (target hj d hd hs)) δ ∧
    Implements (dagger c) ((clean _ a).comp (target hj d hd hs)) ((clean _ a).comp (source hj m)) δ

theorem Prepared.both {X I : Type} [Encoding I] {input : X → I}
    {d : X → Bits m → ℝ} {active : X → Bits m} {δ : ℝ} {K : ℕ}
    (h : Prepared input d active δ K) (hj : Function.Injective input)
    (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1) :
    BothWays (d:=d) hj hd hs δ K := by sorry

theorem all_lists (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    BothWays (encoded_injective (m:=m) hN) (d:=P) P_nonneg P_sum
      (5*(n:ℝ)/((↑(2^L : ℕ) : ℝ)^6)) (n*fee.eval L) := by sorry

theorem all_masks (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    BothWays (packed_injective (m:=m) hN)
      (d:=fun x => COneMaskLaw.P x.1 x.2)
      (fun x => COneMaskLaw.P_nonneg x.1 x.2) (fun x => COneMaskLaw.P_sum x.1 x.2)
      (5*(n:ℝ)/((↑(2^L : ℕ) : ℝ)^6)) (n*fee.eval L) := by sorry

end FourierSchur.COne

end
end
