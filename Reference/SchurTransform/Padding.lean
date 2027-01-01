import Reference.Encodings.RectCreateRoute
import Reference.SchurTransform.MultisetShuffles
import Reference.AlphabetCircuits.DensePair
import Reference.MainResults.TransformDefinitions
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.QueryCircuits.QueryScanSort
import Reference.Interactions.QueryCapacity
import Reference.Hecke.SuccessiveMeasurements
import Mathlib.Data.List.Forall2
import Reference.Hecke.PhaseCorrection
import Reference.Interactions.AlphabetTransport
import Reference.RowOperations.LastRow
import Reference.SchurTransform.TrimmingCost
import Reference.RowOperations.RowsRealize
import Reference.Fourier.BinaryTransform
import Mathlib.Analysis.CStarAlgebra.Matrix
import Reference.Uniformity.LetterEncoding
import Reference.CircuitPrimitives.CFourBlocks
import Reference.CircuitPrimitives.CapacityInput
import Mathlib.Data.Matrix.ColumnRowPartitioned

-- Schur Pad Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 3.1. For each length the joint Fourier transform is a
linear combination of positively oriented columns. Extending both
tableaux maps them to exactly the capacity-n decoder columns. -/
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

abbrev Sorted (k d : ℕ) := Coset.Sorted k (Fin d)

def imageKet (h : k ≤ n) (μ : Sorted k d) (L : FourierLabel k) : Space (D n d) :=
  SchurBack.physical (CosetPad.sorted h μ) (SchurPadLabel.pair h L)

def image (d : ℕ) (h : k ≤ n) : SchurBack.Spectra k d →ₗ[ℂ] Space (D n d) where
  toFun x := ∑ μ : Sorted k d, ∑ L : FourierLabel k,
    x μ L.1 L.2.1 L.2.2 • imageKet h μ L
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

theorem image_column (h : k ≤ n) (l : SchurLabel k d) :
    image d h (CosetJoint.joint l) = DecodePhysical.src (extend h l) := by sorry

theorem image_expansion (h : k ≤ n) (x : Word k d → ℂ) :
    image d h (CosetJoint.image x) =
      ∑ l, Canonical.transform x l • DecodePhysical.src (extend h l) := by sorry

def record (k : Fin (n+1)) (μ : Sorted k.val d) (L : FourierLabel k.val) :
    Bits (T n + D n d) :=
  join (code k) (join (code (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val)
    ((FourierCode.code n).output
      ⟨Fin.last n,SchurPadLabel.pair (Nat.le_of_lt_succ k.isLt) L⟩))

theorem image_row (k : Fin (n+1)) (x : Word k.val d → ℂ) :
    (∑ μ : Sorted k.val d, ∑ L : FourierLabel k.val,
      CosetJoint.image x μ L.1 L.2.1 L.2.2 • ket (record k μ L)) =
    ∑ l, Canonical.transform x l •
      slot (turn (flat (T n) (D n d))) (code k)
        (DecodePhysical.src (extend (Nat.le_of_lt_succ k.isLt) l)) := by sorry

theorem image_all (a : VariableInput n d) :
    (∑ k : Fin (n+1), ∑ μ : Sorted k.val d, ∑ L : FourierLabel k.val,
      CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket (record k μ L)) =
      controlled DecodePhysical.src a := by sorry

end FourierSchur.SchurPadBack

end
end

-- TM Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single compiler from the width-bounded to the unrestricted transform -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMFull
open Computability Model Model.Generation GateBounds Recursion
open EffectiveLibraryTime EffectiveLibraryBits TMParse TMPlaceCore
open FourierSchur.Uniform (Instance params generated problem)

def index (t : Instance) := Nat.pair t.1 (Nat.pair t.2.1 t.2.2)

def lift (t : Instance) : Instance := (t.1,t.1,t.2.2)

def rewriteIndex (n : ℕ) : ℕ :=
  Nat.pair (Nat.unpair n).1 (Nat.pair (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).2)

set_option maxHeartbeats 700000 in
theorem fast_index : Fast rewriteIndex := by sorry

def rewriteTape (t : Tape) : Tape := unsigned (rewriteIndex (number t)) ++ rest t

theorem fast_tape : Poly rewriteTape := by sorry

theorem request (t : Instance) (p : ℕ) :
    query params (t,p) = unsigned (index t) ++ unsigned p := by sorry

theorem tape (t : Instance) (p : ℕ) :
    rewriteTape (query params (t,p)) = query params (lift t,p) := by sorry

theorem unrestricted {p C c : ℝ} (hp : 0 < p)
    (hw : generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight p) C c) :
    generated (fun n _ => full Main.data n) (fun n v => 2 ≤ n ∧ v = 0)
      (fun n _ => (n:ℝ) ^ ((2+p)/2)) C c := by sorry

end FourierSchur.TMFull

end
end

-- TM Part
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One- and two-qubit target streams with a shared physical encoding -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMPart
open Model Generation Library EffectiveLibraryBits TMStage TMList TMNet SKCompiler TMIndex
variable {n k : ℕ} {G : Alphabet}

theorem flag (k : ℕ) : Fast (fun A : Numerators k => SKFlagged.table A) := by sorry

def extendInput (A : Input k) : Input (k+1) := ⟨A.vals.map SKFlagged.table⟩

theorem extend_fast (k : ℕ) : Fast (extendInput (k := k)) := by sorry

def word (hc : Closed G) (Y : Access) (T : Book G (k+1)) (z : List Bool × Input k) :=
  TMRun.word hc (source Y (k+1)) T (z.1,extendInput z.2)

theorem fast_word (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : SKInput.Supplied G Y) (T : Book G (k+1))
    {b : ℕ} (hd : SKBuild.Seed G (view T) b) (hn : k+1 ≤ 3) :
    Fast (word hc Y T) := by sorry

theorem word_eq (hc : Closed G) (Y : Access) (T : Book G (k+1))
    (a : ℕ → Numerators k) (j : ℕ) :
    out (word hc Y T (u j,TMRun.input a j)) =
    SKProgram.program (source Y (k+1)) (view T) (fun p => SKFlagged.table (a p)) j := by sorry

end FourierSchur.TMPart

end
end

-- A2 TM Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Uniform coefficient machines for exp, sin, cos and arctan -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary Finset Polynomial
open ElementarySeries

variable {α : Type} [Data α] {n m p R : α → ℕ}

theorem Exact.floor {f : α → ℝ} (hf : Exact f) : Fast (fun a => ⌊f a⌋) := by sorry

theorem Small.mod_eq (hn : Small n) (k l : ℕ) :
    Fast (fun a => decide (n a % k = l)) := by sorry

theorem real_power (hn : Small n) :
    Exact (fun a => Complex.reLm (Complex.I^(n a))) := by sorry

theorem imag_power (hn : Small n) :
    Exact (fun a => Complex.imLm (Complex.I^(n a))) := by sorry

theorem project_div (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (k : ℕ) :
    L (z / (k:ℂ)) = L z / k := by sorry

theorem expansion (hn : Small n) (z : ℂ) (L : ℂ →ₗ[ℝ] ℝ)
    (hz : Exact (fun i : Ix => L (z^i.val))) : Coeffs (fun a => expPoly (n a) z L) := by sorry

theorem exponential (hn : Small n) :
    Coeffs (fun a => expPoly (n a) 1 Complex.reLm) := by sorry

theorem sine (hn : Small n) :
    Coeffs (fun a => expPoly (n a) Complex.I Complex.imLm) := by sorry

theorem cosine (hn : Small n) :
    Coeffs (fun a => expPoly (n a) Complex.I Complex.reLm) := by sorry

theorem Small.exp_terms (hp : Small p) (hr : Small R) :
    Small (fun a => expTerms (p a) (R a)) := by sorry

theorem Small.arc_length (hp : Small p) (hr : Small R) :
    Small (fun a => arcLength (p a) (R a)) := by sorry

theorem slope_coeffs (hn : Small n) (hm : Small m) :
    Coeffs (fun a => slope (n a) (m a)) := by sorry

theorem arctangent (hp : Small p) (hr : Small R) :
    Coeffs (fun a => arcPoly (p a) (R a)) := by sorry

end FourierSchur.A2TM

end
end

-- Query Capacity Template
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. One comb level with supports independent of the parameter

A row stores only its two sequences of sets and their orientation. It is
chosen before the real control parameter. Its actual operators are then
recovered for any parameter, with their exact combined residues.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection ConnectionCommute

structure Row (S : Type*) where
  n : ℕ
  b : Bool
  A : Fin n → Finset S
  B : Fin n → Finset S

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {b : Bool} {E P : Finset S}

def Row.Valid (r : Row S) (E : Finset S) : Prop :=
  (∀ i, Disjoint (r.A i) (r.B i)) ∧ (∀ i, r.A i ∪ r.B i ⊆ E) ∧
  Pairwise (fun i j => Disjoint (r.A i ∪ r.B i) (r.A j ∪ r.B j))

def Row.matches (d : S → Bool) (I : Finset α) (h : ℝ) (r : Row S)
    (fs : List (Op (Space S α))) : Prop :=
  fs.length = r.n ∧ Layer d I h fs ∧
  Phi (∑ i, pole d (before ∅ r.A r.B i) (r.A i) I h)
    (∑ i, pole d (r.A i) (r.B i) I h) fs.reverse.prod

def Recorded (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool) (E P : Finset S)
    (r : Row S) (fs : List (Op (Space S α))) : Prop :=
  ∃ A B : Fin fs.length → Finset S, r = ⟨fs.length,b,A,B⟩ ∧
    (∀ i, Disjoint (A i) (B i)) ∧ (∀ i, Disjoint P (A i ∪ B i)) ∧
    (∀ i, A i ∪ B i ⊆ E) ∧ Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)) ∧
    ∀ i, Rot d I h b (before P A B i) (A i) (B i) (fs.get i)

variable {r : Row S} {fs : List (Op (Space S α))}

theorem Recorded.valid (hr : Recorded d I h b E P r fs) : r.Valid E := by sorry

theorem Recorded.matches (hr : Recorded d I h b E ∅ r fs) (hc : Layer d I h fs) :
    Row.matches d I h r fs := by sorry

def Row.prepend (r : Row S) (b : Bool) (U V : Finset S) : Row S :=
  ⟨r.n+1,b,Fin.cons U r.A,Fin.cons V r.B⟩

theorem Recorded.cons {U V : Finset S} {F : Op (Space S α)}
    (hd : Disjoint U V) (hp : Disjoint P (U ∪ V)) (he : U ∪ V ⊆ E)
    (hf : Rot d I h b P U V F) (hs : Recorded d I h b E (P ∪ (U ∪ V)) r fs) :
    Recorded d I h b E P (r.prepend b U V) (F :: fs) := by sorry

variable [Nonempty α] (d : S → Bool) (I : Finset α)

theorem generate (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid)
    (he : (stem b xs p).support ⊆ E) :
    ∃ r : Row S, r.n = xs.length / 2 ∧ r.b = b ∧
      ∀ h : ℝ, ∃ fs : List (Op (Space S α)),
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ Recorded d I h b E p.support r fs ∧
      ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by sorry

end FourierSchur.QueryCapacity
end

/-! # A fixed list of rows balancing both combs -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree PrefixCoordinates HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α)

theorem fixed_path (b : Bool) (n : ℕ) (E : Finset S) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) (he : (stem b xs .empty).support ⊆ E) :
    ∃ (s : Site S) (rows : List (Row S)), height s ≤ u+n+1 ∧ rows.length ≤ n ∧
      (∀ r ∈ rows, r.n ≤ 2^n ∧ r.b = b ∧ r.Valid E) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches d I h) rows ls ∧
        Move d I h (stem b xs .empty) s ls.flatten.reverse.prod := by sorry

theorem in_zone (b : Bool) (k : ℕ) : (half b (word k b)).support ⊆ zone k b := by sorry

theorem fixed_half (I : Finset α) (b : Bool) (k : ℕ) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      height s ≤ Nat.clog 2 k + 1 ∧ rows.length ≤ Nat.clog 2 k ∧
      (∀ r ∈ rows, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) rows ls ∧
        Move Prod.fst I h (half b (word k b)) s ls.flatten.reverse.prod := by sorry

theorem template (k : ℕ) (I : Finset α) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      s.Valid ∧ QueryCut.Arms Prod.fst s ∧ s.leaves = (comb k).leaves ∧
      height s ≤ Nat.clog 2 k + 2 ∧ rows.length ≤ 2*Nat.clog 2 k ∧
      (∀ r ∈ rows, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) rows ls ∧
        Move Prod.fst I h (comb k) s ls.flatten.reverse.prod := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Cut Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The synchronized schedule for the actual two-word comb -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryCut
open PrefixCoordinates Finset TwistTree HilbertConnection MixedConnection
open QueryCapacity (Wire Round arm_path plan plan_length)
variable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]

theorem arm_solid (b : Bool) (k : ℕ) :
    Solid Prod.fst (half b (word k b)).support := by sorry

theorem comb_path (I : Finset α) (h : ℝ) (k : ℕ) :
    ∃ (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      Move Prod.fst I h (comb k) s ls.flatten.reverse.prod ∧ Arms Prod.fst s ∧
      height s ≤ Nat.clog 2 k + 2 ∧ ls.length ≤ 2*Nat.clog 2 k ∧
      ∀ l ∈ ls, Round I h l := by sorry

theorem factor (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (t : TwistTree.Tree I) (s : Site (Sites k))
      (ls : List (List (Op (Space (Sites k) α)))) (xs : List (List (Wire (Sites k) α))),
      TwoGroupsSibling.Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card ∧
      s.Valid ∧ Arms Prod.fst s ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Round I h l) ∧
      xs.length = (Nat.clog 2 k + 2) * Nat.clog 2 I.card ∧
      List.Forall₂ (Batch Prod.fst h univ I) (plan t (Nat.clog 2 k+2)) xs ∧
      (xs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
        eval Prod.fst h t (comb k) := by sorry

end FourierSchur.QueryCut

end
end

-- Query Cut Template
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. A common alphabet-cut schedule for every value of the coupling

A template records the two site blocks, the alphabet interval and the
chosen right mask. The connection matrices vary with the real parameter
but all four sets and their positions in the circuit remain fixed.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutTemplate
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

def Matches (d : S → Bool) (h : ℝ) (r : Rect S α × Finset α) (w : Wire S α) : Prop :=
  w.1 = r.1 ∧ C d w.1.A w.1.B w.1.I r.2 h w.2

def Track (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α) :
    List (Finset ℕ) → (ℝ → Op (Space S α)) → Prop
  | [], X => ∀ h, X h = 1
  | B :: bs, X => ∃ (rs : List (Rect S α × Finset α)) (zs : ℝ → List (Wire S α))
      (Y : ℝ → Op (Space S α)),
      (∀ h, List.Forall₂ (Matches d h) rs (zs h) ∧ Batch d h E I B (zs h) ∧
        (∀ g ∈ zs h, P g.1)) ∧
      Track P d E I bs Y ∧ ∀ h, X h = Y h * ((zs h).map Prod.snd).prod

variable {P : Rect S α → Prop} {bs cs : List (Finset ℕ)} {X Y : ℝ → Op (Space S α)}

theorem Track.at_time (hx : Track P d E I bs X) (h : ℝ) :
    QueryCut.TrackFor P d h E I bs (X h) := by sorry

theorem Track.rows (hx : Track P d E I bs X) :
    ∃ rows : List (List (Rect S α × Finset α)), ∀ h : ℝ, ∃ zs : List (List (Wire S α)),
      List.Forall₂ (List.Forall₂ (Matches d h)) rows zs ∧
      List.Forall₂ (Batch d h E I) bs zs ∧
      (zs.map fun row => (row.map Prod.snd).prod).reverse.prod = X h := by sorry

theorem idle (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α)
    (bs : List (Finset ℕ)) : Track P d E I bs (fun _ => 1) := by sorry

theorem Track.erase (hx : Track P d E I bs X) : Track (fun _ => True) d E I bs X := by sorry

theorem Track.par (hx : Track P d E I bs X) (hy : Track P d F J bs Y)
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ h g z, InBox d h E I g → InBox d h F J z → P g.1 → P z.1 → Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    Track P d T K bs (fun h => X h * Y h) := by sorry

theorem Track.seq (hx : Track P d E I bs X) (hy : Track P d E I cs Y) :
    Track P d E I (bs ++ cs) (fun h => Y h * X h) := by sorry

variable {A Z : Finset S}

theorem single (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hw : ∀ h, C d A Z I J h (X h)) (hb : I.card ∈ B) :
    Track (Fixed A Z) d (A ∪ Z) I [B] X := by sorry

theorem alphabet {t : TwistTree.Tree I} (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hu : ∀ h, Product d A Z h t (X h)) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    Track (Fixed A Z) d (A ∪ Z) I bs X := by sorry

theorem schedule [Nonempty α] (d : S → Bool) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (hArms : Arms d s) (n : ℕ) (hn : height s ≤ n) :
    Track (fun _ => True) d s.support I (plan t n) (fun h => eval d h t s) := by sorry

theorem sites [Nonempty α] (d : S → Bool) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (hArms : Arms d s) (n : ℕ) (hn : height s ≤ n) :
    ∃ rows : List (List (Rect S α × Finset α)), ∀ h : ℝ, ∃ zs : List (List (Wire S α)),
      List.Forall₂ (List.Forall₂ (Matches d h)) rows zs ∧
      List.Forall₂ (Batch d h s.support I) (plan t n) zs ∧
      (zs.map fun row => (row.map Prod.snd).prod).reverse.prod = eval d h t s := by sorry

end FourierSchur.QueryCutTemplate

end
end

-- Query Segments Cuts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Pole estimates and disjoint supports of aligned alphabet cuts -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsCuts
open QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut

variable {S : Type} [Fintype S] [DecidableEq S] {k d : ℕ} {o : S → Bool} {h : ℝ}
    {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}

variable (xs : List (Wire S (Fin d)))

def lhs (i : Fin xs.length) := (xs.get i).1.A
def rhs (i : Fin xs.length) := (xs.get i).1.B
def interval (i : Fin xs.length) := (xs.get i).1.I
def child (o : S → Bool) (h : ℝ) (i : Fin xs.length) := cut o h (xs.get i)

theorem map_current (o : S → Bool) (h t : ℝ) :
    (xs.map (current o h t)).sum =
    ∑ i, Connection.residue h (weighted o (lhs xs i) (rhs xs i) (interval xs i) (child xs o h i) t) := by sorry

variable {xs}

theorem separated (e : Fin k ≃ S) (hx : QueryCut.Batch o h E I sizes xs) :
    TransportBlocks.Separate (blocks (lhs xs) (rhs xs) e) := by sorry

theorem field_estimate (hx : QueryCut.Batch o h E I sizes xs)
    (hh : |h| ≤ 1) {p : ℝ} (hp : volume S (Fin d) ≤ p) (t : ℝ) :
    ‖(xs.map (current o h t)).sum‖ ≤ p^3 := by sorry

end FourierSchur.QuerySegmentsCuts

end
end

-- Two Groups Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The clean forward and inverse in the coordinates of the actual comb

Only the compilation accuracy of the real connection queries on their
reachable inputs is needed here. The phase, starting value, analytic
bound and prefix geometry are supplied by the preceding proofs.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.TwoGroupsClean
open Set Matrix HeckeTensor PhaseLogHecke PhaseLogCalls PhaseLogClean PhaseLogInverse
open TwoGroupsConclusion TwoGroupsCount TwoGroupsSibling TwistTree

variable {k d : ℕ} [Nonempty (Fin d)] {T : Realization k d}
  {t : TwistTree.Tree (Finset.univ : Finset (Fin d))}
  {A L h : ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem basis {J : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ht : Ordered t) (hb : Balanced t) (ha : 0 ≤ A) (hl : 1 ≤ L)
    (hk : (k:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hh : h ∈ Icc (-1:ℝ) 0) (hj : Jᴴ * J = 1)
    (hp : Local (S k t) J V (Real.exp (-(A+countFactor A (3000+8) 3+3)*L))
      (schedule A (3000+8) 3 L h) (atParameter T 0)) :
    let l := schedule A (3000+8) 3 L h
    let X := J * atParameter T 0
    let Y := J * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by sorry

open HolomorphicProduct PhaseLogRetained PhaseLogComplete

theorem enlarge {R : Type*} [CStarAlgebra R] {F : ℝ → R} {K M : ℝ}
    (hf : Factor K F) (hk : K ≤ M) : Factor M F := by sorry

/-- The same list of query parameters works simultaneously on every
size and alphabet in the stated range. -/
theorem uniform {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p n : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ h ∈ Icc (-1:ℝ) 0,
        PhaseLogResult.program n p h = (PhaseLogResult.program n p (-1)).map (scale (-h)) ∧
        Inside h (PhaseLogResult.program n p h) ∧ ((PhaseLogResult.program n p h).length : ℝ) ≤ B*L^2 ∧
        ∀ k d : ℕ, ∀ [Nonempty (Fin d)], (k:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
        ∀ T : Realization k d, ∀ t : TwistTree.Tree (Finset.univ : Finset (Fin d)),
          Ordered t → Balanced t →
          (run (S k t) (PhaseLogResult.program n p h))ᴴ * run (S k t) (PhaseLogResult.program n p h) = 1 ∧
          Accurate T (run (S k t) (PhaseLogResult.program n p h)) h (Real.exp (-A*L)) := by sorry

end FourierSchur.TwoGroupsClean

end
end

-- Two Groups Levels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.3 with the explicit parallel schedule

The phased family is fixed for the entire interval. At each real
parameter the schedule realizes the same matrix in paired-word
coordinates, with all level counts independent of the letters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsLevels
open Finset Matrix TwistTree PrefixCoordinates TwoGroupsSibling TwoGroupsConclusion
open HeckeTensor HeckeEncoding PhaseLogHecke

variable {k d : ℕ} [Nonempty (Fin d)]

theorem levels (k : ℕ) {t : TwistTree.Tree (univ : Finset (Fin d))}
    (hd : depth t = Nat.clog 2 d) (h : ℝ) :
    ∃ (s : Site (Sites k)) (ls : List (List (O k d))),
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Layer Prod.fst univ h l) ∧
      Rounds (Slice Prod.fst h univ univ) ((Nat.clog 2 k+2) * Nat.clog 2 d)
        (eval Prod.fst h t s) ∧
      eval Prod.fst h t s * ls.flatten.reverse.prod = op k d (S k t h) := by sorry

theorem lemma_6_3 (T : Realization k d) :
    ∃ t : TwistTree.Tree (univ : Finset (Fin d)),
      Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 d ∧
      (∀ n, (widths t n).card ≤ 2) ∧ S k t 0 = 1 ∧
      (∀ x : Labels k d, ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContinuousOn φ (Set.Icc (-1:ℝ) 0) ∧
        ∀ h ∈ Set.Icc (-1:ℝ) 0, S k t h *ᵥ (fun i => atParameter T 0 i x) =
          Transport.cis (φ h) • (fun i => atParameter T h i x)) ∧
      ∀ h : ℝ, ∃ (s : Site (Sites k)) (ls : List (List (O k d))),
        s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
        ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Layer Prod.fst univ h l) ∧
        Rounds (Slice Prod.fst h univ univ) ((Nat.clog 2 k+2) * Nat.clog 2 d)
          (eval Prod.fst h t s) ∧
        eval Prod.fst h t s * ls.flatten.reverse.prod = op k d (S k t h) := by sorry

end FourierSchur.TwoGroupsLevels

end
end

-- Rect Create Compute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Both directions of the classical rectangular register computation -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RectCreate
open RectRegisters RectWire BitCircuit RoutingCircuit
variable {N d v : ℕ} {A : Type} [Encoding A] {x : Item N d v → A}

theorem header_cost (he : N = d*v) :
    From (initial (N:=N) (d:=d) (v:=v)) header 2 := by sorry

theorem read_field {p : Item N d v → Packet N} (h : From x p 0)
    (j : Fin N) (z : Fin 4) : From x (fun i => field (p i) j z) 0 := by sorry

theorem copy_cost : From (initial (N:=N) (d:=d) (v:=v)) copy 0 := by sorry

theorem basic {a : Item N d v → Fin (N+1)} (h : From x a 0) :
    From x a (per N) := by sorry

theorem complete_cost (hd : d ≤ N+1) (hv : v ≤ N+1)
    (h : From x initial 0) (ho : From x order 0)
    (hc : From x (fun i => (header i).2.2) 0) :
    From x complete ((N*4+1)*per N) := by sorry

theorem restore_cost (h : From x copy 0) (hc : From x complete 0) :
    From x initial ((N*4+1)*per N) := by sorry

end FourierSchur.RectCreate

end
end

-- Rect Replace Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Static projections and the prefix of the ordered completion -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RectReplace
open RectRegisters RectWire RoutingCircuit BitCircuit RectCreate
variable {N d v : ℕ}

theorem agree (x : Key N d v) (j : Fin N) :
    field (withQ x) j 0 = field (withC x) j 0 ∧
    field (withQ x) j 1 = field (withC x) j 1 ∧
    field (withQ x) j 2 = field (copy x.1) j 2 ∧
    field (withQ x) j 3 = field (copy x.1) j 3 ∧
    field (copy x.1) j 0 = field (withQ x) j 2 ∧
    field (copy x.1) j 1 = field (withQ x) j 3 := by sorry

theorem zero_cost {A : Type} [Encoding A] {a : Key N d v → A} {p : Key N d v → Packet N}
    (h0 : From a (fun x => (p x).data 0) 0)
    (h : ∀ j : Fin N, ∀ z : Fin 4, From a (fun x => field (p x) j z) 0) :
    From a p 0 := by sorry

theorem forward (hd : 2 ≤ d) :
    From (fromData (N:=N) (v:=v) hd) (toData hd) 0 := by sorry

theorem copy_from (hd : 2 ≤ d) :
    From (toData (N:=N) (v:=v) hd) (fun x => copy x.1) 0 := by sorry

theorem first_cells (x : Key N d v) (j : Fin N) (hj : j.val < x.1.l.val) :
    (field (withC x) j 2).val = (order x.1 j).2.val ∧
    (field (withC x) j 3).val = (order x.1 j).1.val := by sorry

theorem apply_mask {A : Type} [Encoding A] {a : Key N d v → A} {m : ℕ} (hm : m ≤ N+1)
    (j : Fin N) (z : Fin 4) {f : Key N d v → Fin m}
    (hl : From a (fun x => x.1.l) 0) (hf : From a f 0)
    (he : ∀ x, j.val < x.1.l.val → (field (withC x) j z).val = (f x).val) :
    From a (fun x => field (withC x) j z) (per N) := by sorry

theorem withC_cost {A : Type} [Encoding A] {a : Key N d v → A}
    (hd : d ≤ N+1) (hv : v ≤ N+1) (hq : From a withQ 0)
    (ho : From a (fun x => order x.1) 0) :
    From a withC ((N*4+1)*per N) := by sorry

theorem backward {b : ℕ} (hd : 2 ≤ d) (hd' : d ≤ N+1) (hv : v ≤ N+1)
    (ho : From (copy (N:=N) (d:=d) (v:=v)) order b)
    (hm : From (copy (N:=N) (d:=d) (v:=v)) Item.metaData b) :
    From (toData (N:=N) (v:=v) hd) (fromData hd) (2*b+(N*4+1)*per N) := by sorry

end FourierSchur.RectReplace

end
end

-- Hodge Complement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix D.3. Computing the ordered complement in either direction

Mark every possible cell by a batched join. Sort unmarked cells first in
column and row order and overwrite the remaining rows by padding. No
branch of the circuit depends on the two lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.HodgeComplement
open HodgeCode BitCircuit RoutingCircuit
open RoutingRecord (asPair asLex lex_compare)
variable {N d v : ℕ} {X A : Type} [Encoding A]

theorem row_from (hN : N = d*v) (x : X → Fin N → Grid N d v) :
    From (fun z => (x z,slots hN)) (fun z => rows hN (x z))
      (lookupCost N (width (Grid N d v))) := by sorry

theorem read_rows (r : X → Fin N → Row N d v) :
    From r (fun z i => extract (r z i) i) (2 + N*(CosetCode.w (d+N)*3)) := by sorry

theorem compute (hN : N = d*v) (h : 2 ≤ N)
    (f : X → A) (x : X → Fin N → Grid N d v) (hx : From f x 0)
    (σ : X → Equiv.Perm (Fin N)) (hs : ∀ z, StrictMono (rows hN (x z) ∘ σ z)) :
    From f (fun z i => extract (rows hN (x z) (σ z i)) i) (cost N d v) := by sorry

theorem from_suffix (N d v : ℕ) (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (fun p : Pair N d v => (p.C,p.Z)) (fun p => (p.C,p.Y)) (cost N d v) := by sorry

theorem from_prefix (N d v : ℕ) (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (fun p : Pair N d v => (p.C,p.Y)) (fun p => (p.C,p.Z)) (cost N d v) := by sorry

end FourierSchur.HodgeComplement

end
end

-- Rect Create Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Register and gate counts for creating the full rectangle -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectCreate
open BitCircuit
open Tableaux (Word)

abbrev Meta (N d v : ℕ) :=
  Fin (N+1) × Word N (v+N) × Word N (v+N) × Word N (d+N) × Word N (d+N)

abbrev Result (N d v : ℕ) :=
  (RectWire.Packet N × Meta N d v) × Fin (N+1) × Word N (d+N) × RectWire.Packet N

def fee (N d v : ℕ) :=
  192*((2*RectWire.budget N + 2 + (N*4+1)*(100*(Nat.clog 2 (N+1)+1))) +
       ((N*4+1)*(100*(Nat.clog 2 (N+1)+1)))) +
  3*(BitCircuit.width (RectWire.Packet N) + BitCircuit.width (Result N d v))

theorem fin_width (n : ℕ) : width (Fin n) = Nat.clog 2 n := by sorry

theorem word_size (N m : ℕ) (hm : m ≤ N) :
    Nat.clog 2 (m+N) ≤ Nat.clog 2 (N+1)+1 := by sorry

theorem registers (N d v : ℕ) (hn : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    width (RectWire.Packet N) + width (Result N d v) ≤
      22*N*(Nat.clog 2 (N+1)+1) := by sorry

theorem fee_bound : ∃ C : ℕ, ∀ N d v, N = d*v → 2 ≤ d → 1 ≤ v →
    fee N d v ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.RectCreate

end
end

-- Cut Insert Realize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reconstructing paired masks and labels from the merged row words. -/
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

open RowsRealize (count)

theorem pack_mask (x : Fin k → Fin r ⊕ ℕ) :
    ∃ (m : Fin (k+1)) (u : Mask k r m.val) (w : Fin m.val → ℕ),
      x = fun a => Sum.map id w (u.val a) := by sorry

theorem counts_mask (u : Mask k r m) (w : Fin m → ℕ) (f : ℕ) :
    count w (time f u) = tally (fun a => Sum.map id w (u.val a)) f := by sorry

theorem counts_total (w : Fin m → ℕ) (hw : ∀ j, w j < d) :
    ∑ i : Fin d, count w m i.val = m := by sorry

theorem time_reaches (u : Mask k r m) (f : ℕ) :
    ∃ g : ℕ, ∀ i : Fin m, i.val < f ↔ i.val < time g u := by sorry

theorem counts_order (u : Mask k r m) (w : Fin m → ℕ)
    (ho : ∀ f, Antitone (tally (fun a => Sum.map id w (u.val a)) f))
    (f : ℕ) : Antitone (count w f) := by sorry

theorem realize_flat (x : Bool → Fin k → Fin r ⊕ ℕ)
    (hd : ∀ b i j, x b i = Sum.inr j → j < d)
    (ho : ∀ b f, Antitone (tally (x b) f))
    (he : tally (x false) k = tally (x true) k) :
    ∃ y : Residual k r d, flat y = x := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Insert Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Insertion with arbitrary smaller matrices is a compression of a
direct sum. The summand records both bottom-row position sets. -/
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

def pattern (p : Labels k (d+1)) (b : Bool) (i : Fin k) := decide (row p b i = d)

theorem pattern_iff {p q : Labels k (d+1)} :
    pattern p = pattern q ↔ ∀ b i, row p b i = d ↔ row q b i = d := by sorry

theorem size_of_pattern {p q : Labels k (d+1)} (h : pattern p = pattern q) :
    lengths p.1.val d = lengths q.1.val d := by sorry

theorem transfer {p q : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a a' : Labels m (r+d)} {z : Residual m r d} {e' : Bool → Fin m → Fin k}
    (h : pattern p = pattern q) (ha' : Deletes (r+d) q a' e') (hy : Inserts p y a z) :
    Inserts q y a' z := by sorry

abbrev Key (k : ℕ) := Fin (k+1) × (Bool → Fin k → Bool)

abbrev Col (r d : ℕ) (i : Key k) := Labels i.1.val (r+d)

abbrev Row (r d : ℕ) (i : Key k) := Residual i.1.val r d

def colRel (p : Labels k (r+d+1)) (w : Σ i : Key k, Col r d i) : Prop :=
  pattern p = w.1.2 ∧ ∃ e, Deletes (r+d) p w.2 e

def rowRel (y : Residual k r (d+1)) (w : Σ i : Key k, Row r d i) : Prop :=
  ∃ p a, pattern p = w.1.2 ∧ Inserts p y a w.2

theorem col_functional (p : Labels k (r+d+1)) (w w' : Σ i : Key k, Col r d i)
    (h : colRel p w) (h' : colRel p w') : w = w' := by sorry

theorem col_injective (p q : Labels k (r+d+1)) (w : Σ i : Key k, Col r d i)
    (h : colRel p w) (h' : colRel q w) : p = q := by sorry

theorem row_functional (y : Residual k r (d+1)) (w w' : Σ i : Key k, Row r d i)
    (h : rowRel y w) (h' : rowRel y w') : w = w' := by sorry

theorem row_injective (y y' : Residual k r (d+1)) (w : Σ i : Key k, Row r d i)
    (h : rowRel y w) (h' : rowRel y' w) : y = y' := by sorry

theorem block_coordinates {A : Family r d} {y : Residual k r (d+1)}
    {p : Labels k (r+d+1)} (h : V_of_A k r d A y p ≠ 0) :
    ∃ (i : Key k) (a : Col r d i) (z : Row r d i), colRel p ⟨i,a⟩ ∧ rowRel y ⟨i,z⟩ := by sorry

theorem norm_sub (k r d : ℕ) (A B : Family r d)
    {R : ℝ} (h : ∀ m ≤ k, ‖(Matrix.toEuclideanLin (A m - B m)).toContinuousLinearMap‖ ≤ R) :
    ‖(Matrix.toEuclideanLin (V_of_A k r d A - V_of_A k r d B)).toContinuousLinearMap‖ ≤ R := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Insert Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two merged row words of an insertion. This formulation records
all prefix shapes on the original clock and on the shortened clock. -/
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

variable {p q : Labels k (r+d+1)} {y : Residual k r (d+1)}
  {a a' : Labels m (r+d)} {z : Residual m r d}
  {e e' : Bool → Fin m → Fin k}

theorem flat_lt (z : Residual m r d) (b : Bool) (i : Fin m) (j : ℕ)
    (h : flat z b i = Sum.inr j) : j < d := by sorry

theorem of_flat (ht : 1 < t) (ha : Deletes (r+d) p a e)
    (hk : ∀ b i, flat y b (e b i) = flat z b i)
    (hl : ∀ b i, row p b i = r+d → flat y b i = Sum.inr d) :
    Inserts p y a z := by sorry

theorem tally_trim (ha : Deletes (r+d) p a e) (x : Bool → Fin k → Fin r ⊕ ℕ)
    (hk : ∀ b i, x b (e b i) = flat z b i)
    (hl : ∀ b i, row p b i = r+d → x b i = Sum.inr d)
    (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) :
    tally (x b) f i = output (trim f b p) b z i := by sorry

theorem output_trim (h : Inserts p y a z) (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) :
    output f b y i = output (trim f b p) b z i := by sorry

theorem bottom_eq (h : V k r d t y p ≠ 0) (f : ℕ) (b : Bool) :
    output f b y d = input f b p (r+d) := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Ratio Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matching prefix counts identify the inversion set of a two-row path.
These are the factors that cancel between the two applications of D.5. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioPair
open HeckeEncoding HeckeSplit CutRatioDelete CutRatioPrefix CutRatioSmall
open PathMarginals (turn)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open CutLaw (input output)
open Finset

variable {k r c d i Δ : ℕ} {t q : ℝ}

theorem time_lt (p : Labels k c) (s : Bool) (i a : ℕ) (ha : a < lengths p.1.val i) :
    BottomFactors.time (turn s p).2.1 i a < k := by sorry

def invs (p : Labels k c) (s : Bool) (i d : ℕ) : Finset (ℕ × ℕ) :=
  RowCut.inversions (lengths p.1.val i) (lengths p.1.val d)
    (BottomFactors.time (turn s p).2.1 i) (BottomFactors.time (turn s p).2.1 d)

theorem inversion_iff (p : Labels k c) (s : Bool) (i d a b : ℕ)
    (ha : a < lengths p.1.val i) (hb : b < lengths p.1.val d) :
    BottomFactors.time (turn s p).2.1 d b < BottomFactors.time (turn s p).2.1 i a ↔
      ∃ f ≤ k, b < input f s p d ∧ ¬ a < input f s p i := by sorry

variable {p : Labels k (r+d+1)} {y : Residual k r (d+1)}

theorem lengths_match (h : Matches Δ p y) (hi : Δ ≤ i) (hl : i ≤ d) :
    lengths p.1.val (r+i) = lengths y.2.1.val i := by sorry

theorem invs_eq (h : Matches Δ p y) (s : Bool) (hi : Δ ≤ i) (hl : i ≤ d) :
    invs p s (r+i) (r+d) = invs y.2 s i d := by sorry

def factors (q : ℝ) (p : Labels k c) (s : Bool) (i d : ℕ) : ℝ :=
  ∏ z ∈ invs p s i d, RowCut.crossing q (d-i+z.1-z.2-1)

theorem term_eq (t : ℝ) (p : Labels k (d+1)) (i : ℕ) :
    term t d p i = RowCut.initialPair (t⁻¹^2) (d-i) (lengths p.1.val i) (lengths p.1.val d) *
      factors (t⁻¹^2) p false i d * factors (t⁻¹^2) p true i d := by sorry

theorem term_match (h : Matches Δ p y) (hi : Δ ≤ i) (hl : i < d) :
    term t (r+d) p (r+i) = term t d y.2 i := by sorry

theorem cancel_matched (ht : 1 < t) (hΔ : Δ ≤ d) (h : Matches Δ p y) {U V : ℂ}
    (he : gamma t d y.2 • U = gamma t (r+d) p • V) :
    small t Δ d y.2 • U = small t (r+Δ) (r+d) p • V := by sorry

end FourierSchur.CutRatioPair

end
end

-- Cut Ratio Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extracting a prescribed last row before and after a split.
Interlacing excludes columns with too few bottom steps. The prefix
minimum excludes those with too many. Orthogonality isolates the unique
remaining shortened label. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutRatioProjection
open HeckeEncoding HeckeFactor HeckeSplit
open CutRatioDelete CutRatioSmall CutRatioUnique CutRatioPrefix CutRatioWord
open AlphabetMask (Pair Tag low mergePair)
open AlphabetRestriction (lengths)
open CutLaw (input output)

variable {k m d r n : ℕ} {t : ℝ}

def Dominates (d : ℕ) (y u : Labels k (d+1)) : Prop :=
  ∀ b f, f ≤ k → input f b y d ≤ input f b u d

theorem lifted {y : Labels k (d+1)} {z : Labels m d} {e}
    (ht : 1 < t) (h : Deletes d y z e) (x : Pair m d) :
    encode k (d+1) t (both e x) y = (gamma t d y : ℂ) * encode m d t x z := by sorry

theorem gram (ht : 0 < t) (y u : Labels k d) :
    (∑ x, star (encode k d t x y) * encode k d t x u) = if y = u then 1 else 0 := by sorry

theorem column_projection {y : Labels k (d+1)} {z : Labels m d} {e}
    (ht : 1 < t) (h : Deletes d y z e) (u : Labels k (d+1)) (hu : Dominates d y u) :
    (∑ x, star (encode m d t x z) * encode k (d+1) t (both e x) u) =
      if y = u then (gamma t d y : ℂ) else 0 := by sorry

theorem pull (ht : 0 < t) (z : Residual m r d) (a : Labels m (r+d)) :
    (∑ x, star (encode z.1.1.val d t x z.2) *
      encode m (r+d) t (mergePair (low r d) ⟨z.1,x⟩) a) = U (low r d) m t z a := by sorry

variable {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
  {a : Labels m (r+d)} {z : Residual m r d}

theorem extract_first (ht : 1 < t)
    {e : Bool → Fin m → Fin k} {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hp : Deletes (r+d) p a e) (hy : Deletes d y.2 z.2 f)
    (hm : ∀ b i, (ThresholdProject.chosenMask b y.1).val (e b i) =
      Sum.map id (f b) ((ThresholdProject.chosenMask b z.1).val i)) (hal : Aligned p y) :
    (∑ x, star (encode z.1.1.val d t x z.2) *
      encode k (r+d+1) t (mergePair (low r (d+1)) ⟨y.1,both f x⟩) p) =
      (gamma t (r+d) p : ℂ) * U (low r d) m t z a := by sorry

theorem extract_after (ht : 1 < t) {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hy : Deletes d y.2 z.2 f)
    (hs : ∀ u : Labels y.1.1.val (d+1), U (low r (d+1)) k t ⟨y.1,u⟩ p ≠ 0 →
      Dominates d y.2 u) :
    (∑ x, star (encode z.1.1.val d t x z.2) *
      encode k (r+d+1) t (mergePair (low r (d+1)) ⟨y.1,both f x⟩) p) =
      (gamma t d y.2 : ℂ) * U (low r (d+1)) k t y p := by sorry

theorem ratio (ht : 1 < t) (h : Inserts p y a z)
    (hs : ∀ u : Labels y.1.1.val (d+1), U (low r (d+1)) k t ⟨y.1,u⟩ p ≠ 0 →
      Dominates d y.2 u) :
    gamma t d y.2 • U (low r (d+1)) k t y p =
      gamma t (r+d) p • U (low r d) m t z a := by sorry

end FourierSchur.CutRatioProjection

end
end

-- Cut Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The overwidth term in Lemma 5.6 and the length test in Lemma 5.5

We work with the split U itself, restricted to inputs of width at most w,
on the direct sum of all lengths up to M. The cutoff uses integer ceiling
division, and the exponent is rounded up to a whole power of q. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidth
open Matrix Tableaux HeckeFactor CutWidthProjection
open AlphabetMask (Cut)
open CutWidthLaw (over)
open AlphabetRestriction (lengths)
variable {r d u w M Δ k : ℕ} {t : ℝ}

/-- The threshold in (5.7). -/
def cutoff (M u w : ℕ) := min w (Encoding.up (2*M) u)

/-- The overwidth component of the actual split, with coherent length register. -/
def component (C : Cut r d u) (M w : ℕ) (t : ℝ) :
    RowCut.Words (Inputs M u w) →L[ℂ] RowCut.Words (Outputs M r d) :=
  (direct C M w (cutoff M u w) t).toEuclideanLin.toContinuousLinearMap

theorem split_gram (C : Cut r d u) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (k w v : ℕ) :
    (bad C k w v t)ᴴ * bad C k w v t =
      Matrix.diagonal (fun p : Input k u w => (mass (t⁻¹^2) r d v p.val : ℂ)) := by sorry

theorem width_squared (C : Cut r d u) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hu : 0 < u) (hd : 4*d ≤ u) (M w : ℕ) :
    ‖component C M w t‖ ^ 2 ≤ (M:ℝ) * (t⁻¹^2)^((u+3)/4) := by sorry

theorem width_root (C : Cut r d u) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hu : 0 < u) (hd : 4*d ≤ u) (M w : ℕ) :
    ‖component C M w t‖ ≤ Real.sqrt (M:ℝ) * (t⁻¹)^((u+3)/4) := by sorry

/-- A split on the original alphabet, with r = u - 2Δ and d = 2Δ. -/
def boundary (u Δ : ℕ) (hd : 8*Δ ≤ u) : Cut (u-2*Δ) (2*Δ) u where
  l := fun i => ⟨i.val,by omega⟩
  r := fun j => ⟨u-2*Δ+j.val,by omega⟩
  hl := fun _ _ h => Fin.ext (congrArg (@Fin.val u) h)
  hr := fun _ _ h => Nat.add_lt_add_left h _
  sep := Or.inl (by intro i j; change i.val < u-2*Δ+j.val; omega)
  covers := by
    intro x
    by_cases h : x.val < u-2*Δ
    · exact Or.inl ⟨⟨x.val,h⟩,rfl⟩
    · exact Or.inr ⟨⟨x.val-(u-2*Δ), by omega⟩,Fin.ext (by simp; omega)⟩

theorem boundary_lt (hd : 8*Δ ≤ u) (i : Fin (u-2*Δ)) (j : Fin (2*Δ)) :
    (boundary u Δ hd).l i < (boundary u Δ hd).r j := by sorry

/-- The second term of (5.7) with the stronger decay t^(-2Δ). -/
theorem residual_width (ht : 1 < t) (hΔ : 1 ≤ Δ) (hd : 8*Δ ≤ u) (M w : ℕ) :
    ‖component (boundary u Δ hd) M w t‖ ≤ Real.sqrt (M:ℝ) * (t⁻¹)^(2*Δ) := by sorry

/-- The polynomial-times-geometric form of the width term in (5.7). -/
theorem width_term (ht : 1 < t) (hΔ : 1 ≤ Δ) (hd : 8*Δ ≤ u) (hM : 1 ≤ M) (w : ℕ) :
    ‖component (boundary u Δ hd) M w t‖ ≤
      (M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) := by sorry

end FourierSchur.CutWidth

end
end

-- Cut Law Checks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All row matches and the individual operator-norm tail estimates -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open HeckeEncoding (Labels)
open HeckeFactor (U)
open HeckeSplit (Residual)
open AlphabetMask (low)
open RowCut (Words filters)
variable {k r d Δ : ℕ} {t : ℝ}

abbrev Check (k d : ℕ) := Fin (k+1) × Bool × Fin (d+1)

def count (k d : ℕ) := Fintype.card (Check k d)

theorem count_eq (k d : ℕ) : count k d = (k+1)*(2*(d+1)) := by sorry

def test (k d j : ℕ) : Check k d :=
  if h : j < Fintype.card (Check k d) then (Fintype.equivFin (Check k d)).symm ⟨j,h⟩ else (0,false,0)

theorem test_surj (x : Check k d) : ∃ j < count k d, test k d j = x := by sorry

def left (k r d f : ℕ) (b : Bool) (i : ℕ)
    (p : Labels k (r+d+1)) : Fin (k+1) :=
  ⟨input f b p (r+i),Nat.lt_succ_of_le (input_le _ _ _ _)⟩

def right (k r d f : ℕ) (b : Bool) (i : ℕ)
    (y : Residual k r (d+1)) : Fin (k+1) :=
  ⟨output f b y i,Nat.lt_succ_of_le (output_le _ _ _ _)⟩

def first (k r d Δ j : ℕ) :=
  let x := test k d j
  left k r d x.1.val x.2.1 (max Δ x.2.2.val)

def second (k r d Δ j : ℕ) :=
  let x := test k d j
  right k r d x.1.val x.2.1 (max Δ x.2.2.val)

theorem matches_all (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (h : ∀ j < count k d, first k r d Δ j p = second k r d Δ j y) :
    ∀ f, f ≤ k → ∀ b i, Δ ≤ i → i ≤ d → input f b p (r+i) = output f b y i := by sorry

def tail (t : ℝ) (r Δ : ℕ) : ℝ := (r:ℝ) * ((t⁻¹^2)^Δ/(1-t⁻¹^2))

theorem q_lt (ht : 1 < t) : t⁻¹^2 < 1 := by sorry

theorem tail_nonneg (ht : 1 < t) (r Δ : ℕ) : 0 ≤ tail t r Δ := by sorry

theorem tail_input (ht : 1 < t) {i m c : ℕ} (hi : Δ ≤ i) (hid : i < d)
    (p : Labels m c) (f : ℕ) (b : Bool) (hc : c = r + d) :
    expect (t⁻¹^2) d (RowCut.mismatch (input f b p (r+i)) i) r (input f b p) ≤ tail t r Δ := by sorry

theorem u_bound (ht : 1 < t) (k r f : ℕ) (b : Bool) {i : ℕ} (hi : Δ ≤ i) (hid : i ≤ d) :
    Bound (U (low r (d+1)) k t) (left k r d f b i) (right k r d f b i) (tail t r Δ) := by sorry

abbrev Split (k r d : ℕ) := Matrix (Residual k r d) (Labels k (r+d)) ℂ

theorem all_steps {A : Split k r (d+1)} (ht : 1 < t) (hd : Δ ≤ d)
    (h : ∀ f b i, Δ ≤ i → i ≤ d →
      Bound A (left k r d f b i) (right k r d f b i) (tail t r Δ)) (j : ℕ) :
    ‖filters (first k r d Δ) (second k r d Δ) j (act A) -
      filters (first k r d Δ) (second k r d Δ) (j+1) (act A)‖^2 ≤ tail t r Δ := by sorry

theorem u_steps (ht : 1 < t) (hd : Δ ≤ d) (k r j : ℕ) :
    ‖filters (first k r d Δ) (second k r d Δ) j (act (U (low r (d+1)) k t)) -
      filters (first k r d Δ) (second k r d Δ) (j+1) (act (U (low r (d+1)) k t))‖^2 ≤ tail t r Δ := by sorry

end FourierSchur.CutLaw

end
end

-- Cut Law Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Width restrictions and coherent sums over all input lengths -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open RowCut (Words)
open CutWidthProjection (Input Inputs Outputs)
open HeckeEncoding (Labels)
open HeckeSplit (Residual)

theorem restriction_bound {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
    [DecidableEq X] [DecidableEq W] (A : Matrix Y X ℂ) (f : W → X)
    (hf : Function.Injective f) : ‖act (A.submatrix id f)‖ ≤ ‖act A‖ := by sorry

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]

def part (ψ : Words (Σ i, X i)) (i : ι) : Words (X i) :=
  WithLp.toLp 2 fun x => ψ ⟨i,x⟩

omit [DecidableEq ι] [∀ i, DecidableEq (X i)] in
theorem norm_parts (ψ : Words (Σ i, X i)) : ‖ψ‖^2 = ∑ i, ‖part ψ i‖^2 := by sorry

theorem part_image (A : ∀ i, Matrix (Y i) (X i) ℂ)
    (ψ : Words (Σ i, X i)) (i : ι) :
    part (act (Matrix.blockDiagonal' A) ψ) i = act (A i) (part ψ i) := by sorry

theorem blocks_bound (A : ∀ i, Matrix (Y i) (X i) ℂ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, ‖act (A i)‖ ≤ R) :
    ‖act (Matrix.blockDiagonal' A)‖ ≤ R := by sorry

end Blocks

variable {r d M : ℕ}

def boundedInput (M w : ℕ) (A : ∀ m, Matrix (Residual m r d) (Labels m (r+d)) ℂ) :
    Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ :=
  Matrix.blockDiagonal' fun k : Fin (M+1) =>
    (A k.val).submatrix id (fun p : Input k.val (r+d) w => p.val)

theorem boundedInput_bound (w : ℕ)
    (A B : ∀ m, Matrix (Residual m r d) (Labels m (r+d)) ℂ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ m ≤ M, ‖act (A m) - act (B m)‖ ≤ R) :
    ‖act (boundedInput M w A) - act (boundedInput M w B)‖ ≤ R := by sorry

end FourierSchur.CutLaw

end
end

-- Cut Law Identity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exact single-filter norm identity in the proof of Lemma 5.6 -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.CutLaw
open Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {k : ℕ} {e : ℝ}

def testProj (a : X → Fin (k+1)) (j : Fin (k+1)) : Matrix X X ℂ :=
  diagonal fun p => if a p = j then 1 else 0

omit [Fintype X] in
theorem testProj_star (a : X → Fin (k+1)) (j : Fin (k+1)) :
    (testProj a j)ᴴ = testProj a j := by sorry

theorem testProj_idem (a : X → Fin (k+1)) (j : Fin (k+1)) :
    testProj a j * testProj a j = testProj a j := by sorry

theorem pinching (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) :
    A - ∑ j, testProj b j * A * testProj a j = dropped A a b := by sorry

omit [Fintype X] in
theorem complement (a : X → Fin (k+1)) (j : Fin (k+1)) :
    1 - testProj a j = diagonal (fun p => if a p = j then 0 else 1) := by sorry

theorem dropped_gram (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1))
    (h : Bound A a b e) :
    (dropped A a b)ᴴ * dropped A a b =
      ∑ j, testProj a j * (Aᴴ * (1 - testProj b j) * A) * testProj a j := by sorry

theorem single_filter_identity (A : Matrix Y X ℂ)
    (a : X → Fin (k+1)) (b : Y → Fin (k+1)) (he : 0 ≤ e) (h : Bound A a b e) :
    ‖A - ∑ j, testProj b j * A * testProj a j‖^2 =
      ‖∑ j, testProj a j * (Aᴴ * (1-testProj b j) * A) * testProj a j‖ ∧
    ‖A - ∑ j, testProj b j * A * testProj a j‖^2 ≤ e := by sorry

end FourierSchur.CutLaw

end
end

-- Cut Width Joint Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Residual law of the joint summand in Lemma 5.6 -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthJointLaw
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding Matrix
open CutWidthJoint CutWidthParts
open AlphabetMask (Cut)
open AlphabetRestriction (lengths lengths_mono lengths_zero Z_principal includeWord)
open HighestWeight (shapeWeight)
open ThresholdTrace (Index label measure)
open ResidualLaw (weights Supported)
open CutWidthLaw (over)
open CutWidthOrder (drop)
open HeckePrefix (traceSuffix)
open ResidualTrace (select select_idem)
variable {k n c d r v : ℕ} {t : ℝ}
variable {a : Shape k} {b : Shape n} {s : Shape (k+n)}

theorem supported (c : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    Supported t (shapeWeight s c) (weights (t⁻¹^2) c) (weighted c t P Q s) := by sorry

def outcomes (k r d : ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.image (label (k:=k) (r:=r) (d:=d))

def loss (C : Cut r d c) (t : ℝ) (g : RowCut.Shape → ℝ)
    (P : SYT a) (Q : SYT b) (s : Shape (k+n)) : ℂ :=
  (Z s (principal t c) : ℂ)⁻¹ *
    ∑ u ∈ outcomes (k+n) r d, (g (RowCut.pad u):ℂ) * measure C t u (weighted c t P Q s)

/-- The entire residual distribution is fixed by the original diagram. -/
theorem joint_law (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (ht : 1 < t)
    (ha : height a ≤ c) (hb : height b ≤ c) (hs : height s ≤ c)
    (hsum : shapeWeight s c = shapeWeight a c + shapeWeight b c)
    (g : RowCut.Shape → ℝ) (P : SYT a) (Q : SYT b) :
    loss C t g P Q s = (CutLaw.expect (t⁻¹^2) d g r (lengths s) : ℂ) := by sorry

/-- Overwidth loss cannot exceed the failure probability of observing a
low first block, and that probability has the geometric hook bound. -/
theorem comparison (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (hr : r ≤ c) (hlarge : 3*c ≤ 4*r) (hpos : 0 < c) (ht : 1 < t)
    (ha : height a ≤ c) (hb : height b ≤ c) (hs : height s ≤ c)
    (hsum : shapeWeight s c = shapeWeight a c + shapeWeight b c)
    {M : ℕ} (hm : k+n ≤ M) (hv : width s ≤ v ∨ 2*M ≤ c*v)
    (he : ∀ i, lengths a i = lengths s i - v) (P : SYT a) (Q : SYT b) :
    let X := (Z s (principal t c) : ℂ)⁻¹ • traceSuffix k n (weighted c t P Q s)
    let F := 1 - ((X.submatrix (includeWord (Fin.castLE hr)) (includeWord (Fin.castLE hr))).trace).re
    (loss C t (over v) P Q s).re ≤ F ∧ F ≤ (M:ℝ) * (t⁻¹^2)^((c+3)/4) := by sorry

end FourierSchur.CutWidthJointLaw

end
end

-- Cut Width Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Width support conditional on an entirely low first block

After removal of that block, every high letter comes from the capped
block. Single-sided residual projections therefore annihilate the
overwidth component, even with arbitrary coherences in the joint state. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthSupport
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding HeckeFactor Matrix CutWidthJoint
open CutWidthProjection (width_first)
open HighestWeight (shapeWeight)
open ResidualTrace (select)
open AlphabetMask (Cut Mask Tag)
open AlphabetRestriction (lengths includeWord)
open HeckeSplit (Residual)
open CutLaw (support_general input_total output_total)
open ThresholdPullback (appendWords)
variable {k n d c m r v : ℕ} {t : ℝ} {s : Shape n}

theorem width_support (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (p : Labels n c) (z : Residual n r d) (h : U C n t z p ≠ 0) :
    width z.2.1.val ≤ width p.1.val := by sorry

theorem encoded_entry (p : Labels n c) (x y : Word n c) :
    encode n c t (x,y) p =
    ((Real.sqrt (Z p.1.val (principal t c)) : ℂ)⁻¹ *
      Hecke.weight (fun i => (principal t c i:ℂ)) y) * lift n c t (unit p.2.1 p.2.2) x y := by sorry

theorem select_null (p : Labels m d) (a : Fin d → ℕ)
    (ha : shapeWeight p.1.val d ≠ a) (x y : Word m d) :
    ∑ u, lift m d t (select m a) x u * encode m d t (u,y) p = 0 := by sorry

theorem slice_null (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (p : Labels n c) (z : Tag n r) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, width p.1.val < a i) (x y : Word z.1.val d) :
    ∑ u, lift z.1.val d t (select z.1.val a) x u *
      encode n c t (AlphabetMask.mergePair C ⟨z,u,y⟩) p = 0 := by sorry

theorem fill_null (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hs : height s ≤ c) (Q : SYT s) (f : Mask n r m) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, width s < a i) (x : Word m d) (y : Word n c) :
    ∑ u, lift m d t (select m a) x u *
      lift n c t (unit Q Q) (Hecke.fill C.l C.r f.val u) y = 0 := by sorry

theorem parallel_right_entry (X : Mat n c) (Y : Mat (k+n) c) (x : Word k c)
    (z : Word n c) (w : Word (k+n) c) :
    (parallel (1 : Mat k c) X * Y) (Fin.append x z) w =
      ∑ i : Word n c, X z i * Y (Fin.append x i) w := by sorry

variable {b : Shape k}

theorem suffix_action (c : ℕ) (ht : 0 < t) (P : SYT b) (Q : SYT s) (l : Shape (k+n)) :
    parallel (1 : Mat k c) (lift n c t (unit Q Q)) * joint c t P Q l = joint c t P Q l := by sorry

/-- With all symbols of the first block already removed, no wide residual
shape is possible. The identity holds separately for every mask, on the
left of the projection; taking the adjoint gives the other side. -/
theorem no_overflow (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hs : height s ≤ c) (P : SYT b) (Q : SYT s) (l : Shape (k+n))
    (hv : width s ≤ v) (f : Mask n r m) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, v < a i) (x : Word m d) (y : Word (k+n) c) (z : Word k r) :
    ∑ u, lift m d t (select m a) x u * joint c t P Q l
      (Fin.append (includeWord C.l z) (Hecke.fill C.l C.r f.val u)) y = 0 := by sorry

theorem weighted_no_overflow (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hs : height s ≤ c) (P : SYT b) (Q : SYT s) (l : Shape (k+n))
    (hv : width s ≤ v) (f : Mask n r m) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, v < a i) (x : Word m d) (y : Word (k+n) c) (z : Word k r) :
    ∑ u, lift m d t (select m a) x u * CutWidthParts.weighted c t P Q l
      (Fin.append (includeWord C.l z) (Hecke.fill C.l C.r f.val u)) y = 0 := by sorry

end FourierSchur.CutWidthSupport

end
end

-- Init Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.3. Uniform initialization error in operator norm -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitEstimate
open Tableaux HeckePermutation Matrix InitFlag InitOverlap

variable {k d : ℕ}

theorem lower (a : Shape k) (hd : 0 < d) (hk : k ≤ d) :
    1 - 2*(k:ℝ)^2/(d:ℝ) ≤ factor d a := by sorry

theorem conjugate {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {A B : Matrix Y X ℂ} {δ : ℝ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (hd : 0 ≤ δ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (U : Matrix Z X ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (c : Z → ℝ) (hc : ∀ i, 1 - δ ≤ c i)
    (h : Aᴴ * B = Uᴴ * Matrix.diagonal (fun i => (c i : ℂ)) * U) :
    ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ 2*δ := by sorry

theorem initialization_sq (hd : 0 < d) (hk : k ≤ d) :
    ‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      4*(k:ℝ)^2/d := by sorry

theorem initialization (hd : 0 < d) (hk : k ≤ d) :
    ‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ≤
      2*(k:ℝ)/Real.sqrt d := by sorry

end FourierSchur.InitEstimate

end
end

-- Init Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. One coherent halving including failure and inverse deformation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitStep
open Matrix HeckePermutation InitHalving InitDecay
open HeckeEncoding (Labels principal)
open AlphabetMask (Pair)

variable {k r j c b : ℕ} {t L : ℝ}

def success (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) :
    Matrix (Pair k j) (Labels k r) ℂ :=
  (changeOfBasis k j t)ᴴ * (keep (k:=k) hj * A (k:=k) hr hj t)

def failure (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) :
    Matrix (Pair k c) (Labels k r) ℂ :=
  A (k:=k) hr hj t - (keep (k:=k) hj)ᴴ * (keep (k:=k) hj * A (k:=k) hr hj t)

def step (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) :
    Matrix (Pair k j ⊕ Pair k c) (Labels k r) ℂ :=
  fromRows (success (k:=k) hr hj t) (failure (k:=k) hr hj t)

def ideal (hr : r ≤ j) (c : ℕ) :
    Matrix (Pair k j ⊕ Pair k c) (Labels k r) ℂ :=
  fromRows (block (k:=k) hr 1) 0

theorem backward_block (k : ℕ) (hr : r ≤ j) (ht : 0 < t) :
    (changeOfBasis k j t)ᴴ * block (k:=k) hr t = block (k:=k) hr 1 := by sorry

theorem success_eq (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    success (k:=k) hr hj t = block (k:=k) hr 1 * diagonal (scale (k:=k) r hj t) := by sorry

theorem split_gram {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Z ℂ) (K : Matrix Y X ℂ) (h : K * Kᴴ = 1) :
    (M - Kᴴ * (K * M))ᴴ * (M - Kᴴ * (K * M)) =
      Mᴴ * M - (K*M)ᴴ * (K*M) := by sorry

theorem success_gram (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (success (k:=k) hr hj t)ᴴ * success (k:=k) hr hj t =
      (keep (k:=k) hj * A (k:=k) hr hj t)ᴴ * (keep (k:=k) hj * A (k:=k) hr hj t) := by sorry

theorem step_iso (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (step (k:=k) hr hj t)ᴴ * step (k:=k) hr hj t = 1 := by sorry

theorem ideal_iso (k c : ℕ) (hr : r ≤ j) :
    (ideal (k:=k) hr c)ᴴ * ideal (k:=k) hr c = 1 := by sorry

theorem step_overlap (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (ideal (k:=k) hr c)ᴴ * step (k:=k) hr hj t = diagonal (scale (k:=k) r hj t) := by sorry

theorem halving (k : ℕ) (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (hl : 0 < L) :
    ‖(step (k:=k) (show r ≤ j by omega) (show j ≤ 2*j by omega) (parameter b j L) -
      ideal (k:=k) (show r ≤ j by omega) (2*j)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      2 * (k * Real.exp (-2*Real.pi*L^2)) := by sorry

end FourierSchur.InitStep

end
end

-- Query Segments Ham
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Realizing a sampled rectangle field by signed word Hamiltonians -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsParents
open Finset TransportBlocks TransportBracket TransportAdjoint QueryFlow WordCasimir
open QuerySegmentsWire

variable {S ι : Type} [DecidableEq S] [Fintype S] [Fintype ι] {k d : ℕ}
  (A B : ι → Finset S) (e : Fin k ≃ S) (o : S → Bool)

theorem part_action (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y) (a : Parent A B) (u v : Fin d) :
    global e (parts (blocks A B e) (tone A B o) a u v) = MixedConnection.block o a.val u v := by sorry

def mark {α : Type} [DecidableEq α] (i j : α) : ℂ := if i=j then 1 else 0

theorem mark_signed {α : Type} [DecidableEq α] (i : α) : Signed (mark i) := by sorry

theorem mark_mask {R α : Type} [Fintype α] [DecidableEq α] [Ring R] [Algebra ℂ R]
    (E : α → Fin d → Fin d → R) (z : α) (i j : Fin d) :
    Collective.mask E univ (mark z) i j = E z j i := by sorry

def shade (I J : Finset (Fin d)) (t : ℝ) (u : Fin d) : ℂ :=
  if u ∈ I then QuerySegmentsWire.phase J t u else 0

theorem shade_small (I J : Finset (Fin d)) (t : ℝ) : Small (shade I J t) := by sorry

def generator (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) (i : ι) :=
  ham (parts (blocks A B e) (tone A B o)) (D:ℂ)⁻¹
    (mark (left A B i)) (mark (right A B i)) (shade (I i) (J i) t) (star (shade (I i) (J i) t))

def level (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) :=
  ∑ i, generator A B e o D I J t i

theorem extend_sum {R : Type*} [AddCommMonoid R] (I : Finset (Fin d)) (f : Fin d → Fin d → R)
    (hh : ∀ u v, u ∉ I ∨ v ∉ I → f u v = 0) :
    ∑ u ∈ I, ∑ v ∈ I, f u v = ∑ u, ∑ v, f u v := by sorry

theorem generator_action (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y)
    (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) (i : ι) :
    global e (generator A B e o D I J t i) =
      (D:ℂ)⁻¹ • weighted o (A i) (B i) (I i) (J i) t := by sorry

theorem level_action (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y)
    {D : ℝ} (hD : 0 < D) (I J : ι → Finset (Fin d)) (h t : ℝ) :
    (∑ i, Connection.residue h (weighted o (A i) (B i) (I i) (J i) t)) =
    (-D*h) • (Complex.I • global e (level A B e o D I J t)) := by sorry

omit [Fintype S] in
theorem level_fixed (hT : Separate (blocks A B e))
    (hd : ∀ i, Disjoint (A i) (B i)) (ha : ∀ i, (A i).Nonempty)
    (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) :
    let H := level A B e o D I J t
    Adj H H ∧ TransportRectangles.Group (parts (blocks A B e) (tone A B o))
      (D:ℂ)⁻¹ (pair A B) (fun i => (I i : Set (Fin d))) H := by sorry

end FourierSchur.QuerySegmentsParents

end
end

-- Shear End Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The ideal occupation unitary on the degree cutoff

The target defined by the transformed wave determines a unique linear
isometry on the finite occupation space. The reverse gate estimate thus
applies to every target vector and its inverse image.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearEndUnitary

open Finset Matrix FiniteShears ShearGatesReference ShearGatesNumbers
open ShearEndAction ShearEndCircuit
open scoped Classical

variable {n l : ℕ}

abbrev Occupation (n l : ℕ) := EuclideanSpace ℂ ↥(cutoff n l)

def coefs (n l : ℕ) : Occupation n l →ₗ[ℂ] Coeff n where
  toFun x u := if h : u ∈ cutoff n l then x ⟨u,h⟩ else 0
  map_add' x y := by funext u; split <;> simp_all
  map_smul' c x := by funext u; split <;> simp_all

theorem coefs_on (x : Occupation n l) (u : ↥(cutoff n l)) :
    coefs n l x u = x u := by sorry

def collect (l : ℕ) : Coeff n →ₗ[ℂ] Occupation n l where
  toFun x := WithLp.toLp 2 (fun u => x u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem collect_norm (l : ℕ) (x : Coeff n) :
    ‖collect l x‖^2 = ∑ i ∈ cutoff n l, ‖x i‖^2 := by sorry

theorem collect_left (x : Occupation n l) : collect l (coefs n l x) = x := by sorry

theorem coefs_norm (x : Occupation n l) :
    ∑ i ∈ cutoff n l, ‖coefs n l x i‖^2 = ‖x‖^2 := by sorry

def evaluate (s : Finset (Levels n)) (z : Z n) : Coeff n →ₗ[ℂ] ℂ where
  toFun x := ShearGradient.wave s x z
  map_add' x y := by simp [ShearGradient.wave,add_mul,sum_add_distrib]
  map_smul' c x := by simp [ShearGradient.wave,mul_assoc,mul_sum]

theorem transfer_add {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (x y : Coeff n) :
    collect l (transfer l U (x+y)) = collect l (transfer l U x) + collect l (transfer l U y) := by sorry

theorem transfer_smul {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (c : ℂ) (x : Coeff n) :
    collect l (transfer l U (c • x)) = c • collect l (transfer l U x) := by sorry

def isometry {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (l : ℕ) :
    Occupation n l →ₗᵢ[ℂ] Occupation n l where
  toFun x := collect l (transfer l U (coefs n l x))
  map_add' x y := by rw [map_add,transfer_add hU]
  map_smul' c x := by rw [map_smul,transfer_smul hU]; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖collect l (transfer l U (coefs n l x))‖^2 = _
    rw [collect_norm,norm_transfer,coefs_norm]

def action {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (l : ℕ) :
    Occupation n l ≃ₗᵢ[ℂ] Occupation n l :=
  LinearIsometryEquiv.ofSurjective (isometry hU l)
    (LinearMap.injective_iff_surjective.mp (isometry hU l).injective)

theorem restrict_action {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (x : Coeff n) :
    action hU l (collect l x) = collect l (transfer l U x) := by sorry

def extended (l : ℕ) (U : Mat n) : Occupation n l ≃ₗᵢ[ℂ] Occupation n l :=
  if hu : U ∈ unitaryGroup (Fin n) ℂ then action hu l else LinearIsometryEquiv.refl ℂ _

theorem apply_extended (U : Mat n) (x : Coeff n) :
    extended l U (collect l x) = collect l (transfer l U x) := by sorry

end FourierSchur.ShearEndUnitary

end
end

-- Query Pulse Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Pulse programs over signed bit vectors

Reversal negates the already quantized angle. The precision estimate
for an approximate pulse can be limited to these digital inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QueryPulse
open Duhamel Pulse ElementaryFixed

variable {q k d L : ℕ} {A : ℝ}

abbrev RegisterWord (q k : ℕ) := List (Fin q × W k)

def encode (b : Bool) (k : ℕ) (w : Pulse.Word (Fin q)) : RegisterWord q k :=
  let u := w.map fun a => (a.1,quant k a.2)
  if b then u.reverse.map fun a => (a.1,(0 : W k) - a.2) else u

def decode (w : RegisterWord q k) : Pulse.Word (Fin q) :=
  w.map fun a => (a.1,val a.2)

theorem val_flip {x : W k} (h : |-val x| ≤ 1) : val ((0 : W k) - x) = -val x := by sorry

theorem decode_encode (b : Bool) (k : ℕ) (w : Pulse.Word (Fin q))
    (ha : ∀ a ∈ orient b (quantize k w), |a.2| ≤ 1) :
    decode (encode b k w) = orient b (quantize k w) := by sorry

variable {E U K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup K] [NormedSpace ℂ K]
  {Y : Fin q → End E}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K) (call : Fin q → W k → K → K)

def runRegisters (w : RegisterWord q k) (x : K) : K :=
  w.foldl (fun u a => call a.1 a.2 u) x

theorem signed_error (F : Flow Y) {ε : ℝ}
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤ ε * ‖v‖)
    (w : RegisterWord q k) (hw : ∀ a ∈ decode w, |a.2| ≤ 1) (x : K) (v : E) :
    ‖runRegisters call w x - j (e (evolve F (decode w) 1 v))‖ ≤
      ‖x - j (e v)‖ + w.length * (ε * ‖v‖) := by sorry

theorem signed_length (w : RegisterWord q k) : (decode w).length = w.length := by sorry

theorem signed_pattern (w : RegisterWord q k) : (decode w).map Prod.fst = w.map Prod.fst := by sorry

end FourierSchur.QueryPulse

end
end
