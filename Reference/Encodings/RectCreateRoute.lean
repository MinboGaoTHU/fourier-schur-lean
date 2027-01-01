import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.SchurTransform.TrimmingCost
import Reference.SchurTransform.TrimmingCircuit
import Reference.AlphabetCircuits.DensePair
import Reference.Foundations.Encodings
import Reference.Foundations.RegisterBlocks
import Reference.RowOperations.RowsRealize
import Reference.CircuitPrimitives.WidthSubset
import Reference.Interactions.AlphabetTransport
import Reference.Uniformity.LetterEncoding
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.HarmonicAnalysis.HaarDesign
import Reference.SchurTransform.MultisetShuffles
import Reference.QueryCircuits.QueryKeyCost
import Reference.QueryCircuits.QueryScanSort
import Reference.SchurTransform.LabelConversion
import Reference.Encodings.RectCorner
import Reference.Interactions.CommutatorIdentity
import Reference.Uniformity.ReversibleEvaluation
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.Hecke.InitialState
import Mathlib.Data.List.Forall2
import Reference.Interactions.QueryCapacity

-- Rect Create Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed-wire access and branch selection on a Fourier packet -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.RectCreate
open BitCircuit RoutingCircuit RectWire
variable {X A : Type} [Encoding A] {N m b : ℕ} {x : X → A}

def per (N : ℕ) := 100*(Nat.clog 2 (N+1)+1)

theorem assemble {p : X → Packet N} (h0 : From x (fun t => (p t).data 0) b)
    (h : ∀ j : Fin N, ∀ z : Fin 4,
      From x (fun t => (p t).data (finProdFinEquiv (j,z)).succ) b) :
    From x p ((N*4+1)*b) := by sorry

theorem unpack {p : X → Packet N} (h : From x p 0) :
    From x (fun t => (p t).data) 0 := by sorry

theorem raise (h : m ≤ N+1) :
    HasCost (Fin.castLE h) (width (Fin (N+1))*2) := by sorry

theorem branch {l a b c : X → Fin (N+1)} {u : ℕ} (j : Fin N)
    (hl : From x l 0) (ha : From x a 0) (hb : From x b u)
    (hu : u ≤ 2*Nat.clog 2 (N+1)+2)
    (h₁ : ∀ t, j.val < (l t).val → c t = a t)
    (h₂ : ∀ t, (l t).val ≤ j.val → c t = b t) :
    From x c (per N) := by sorry

end FourierSchur.RectCreate

end
end

-- Rect Replace Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Physical endpoints of the final tableau replacement
The first word and the middle sorted word are arbitrary and are preserved.
Only the second tableau and the completion controls are changed. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RectReplace
open RectRegisters RectWire Model NandCompiler BitCircuit
open Tableaux (Word SYT)
variable {N d v : ℕ}

abbrev Key (N d v : ℕ) := Σ i : Item N d v, Word i.l.val d × Word i.l.val d × SYT i.r

def source (hd : 2 ≤ d) (x : Key N d v) :=
  ket (join x.1.tag (join (SchurFront.variableWord hd x.1.l x.2.1)
    (fj x.1.l x.2.2.1 x.2.2.2 x.1.L.C)))

def target (hd : 2 ≤ d) (x : Key N d v) :=
  ket (join (SchurFront.variableWord hd x.1.l x.2.1)
    (fj x.1.l x.2.2.1 x.2.2.2 x.1.Q))

def withC (x : Key N d v) : Packet N := pkt ⟨x.1.l,x.1.r,x.2.2.2,x.1.L.C⟩
def withQ (x : Key N d v) : Packet N := pkt ⟨x.1.l,x.1.r,x.2.2.2,x.1.Q⟩

def fromData (hd : 2 ≤ d) (x : Key N d v) :=
  ((copy x.1,x.1.metaData), (x.1.l,SchurFront.zeroWord hd x.1.l x.2.1),
    x.1.l,pad x.1.l x.2.2.1,withC x)

def toData (hd : 2 ≤ d) (x : Key N d v) :=
  ((x.1.l,SchurFront.zeroWord hd x.1.l x.2.1),x.1.l,pad x.1.l x.2.2.1,withQ x)

theorem pair_code {A B : Type} [Encoding A] [Encoding B] (x : A) (y : B) :
    code (x,y) = join (code x) (code y) := by sorry

theorem source_eq (hd : 2 ≤ d) (x : Key N d v) :
    ket (code (fromData hd x)) = source hd x := by sorry

theorem target_eq (hd : 2 ≤ d) (x : Key N d v) :
    ket (code (toData hd x)) = target hd x := by sorry

end FourierSchur.RectReplace

end
end

-- Rect Wire Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Canonical ordered lists determined by the membership mask of Q -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWire
open RectRegisters RectSpec Tableaux

variable {N k n d v : ℕ}

theorem cells_strict {r : Shape k} (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (f : Fin n → Fin k) (hf : StrictMono f) (hm : Monotone (cols T hv ∘ f)) :
    StrictMono (fun j => toLex (cols T hv (f j),rows T hd (f j))) := by sorry

def frontCell (i : Item N d v) (j : Fin i.l.val) := (i.ms j,i.a j)
def backCell (i : Item N d v) (j : Fin i.n) := (i.us j,i.b j)

theorem front_strict (i : Item N d v) : StrictMono (toLex ∘ frontCell i) := by sorry

theorem back_strict (i : Item N d v) : StrictMono (toLex ∘ backCell i) := by sorry

theorem cover (i : Item N d v) :
    Function.Bijective (Fin.append (frontCell i) (backCell i)) := by sorry

theorem reverse_cover (i : Item N d v) :
    Function.Bijective (Fin.append (backCell i) (frontCell i)) := by sorry

def marked (i : Item N d v) (x : Fin v × Fin d) : Bool :=
  decide (∃ j, frontCell i j = x)

theorem marked_front (i : Item N d v) (j : Fin i.l.val) : marked i (frontCell i j) = true := by sorry

theorem marked_back (i : Item N d v) (j : Fin i.n) : marked i (backCell i j) = false := by sorry

def ranked (f : Fin v × Fin d → Bool) (x : Fin v × Fin d) :
    Bool ×ₗ (Fin v ×ₗ Fin d) := toLex (f x,toLex x)

theorem ranked_strict (f : Fin v × Fin d → Bool) (x : Fin k → Fin v × Fin d)
    (y : Fin n → Fin v × Fin d) (hx : StrictMono (toLex ∘ x)) (hy : StrictMono (toLex ∘ y))
    (fx : ∀ j, f (x j) = false) (fy : ∀ j, f (y j) = true) :
    StrictMono (ranked f ∘ Fin.append x y) := by sorry

def reverseOrder (i : Item N d v) (j : Fin N) : Fin v × Fin d :=
  Fin.append (backCell i) (frontCell i) (Fin.cast ((Nat.add_comm _ _).trans i.size).symm j)

theorem reverseOrder_left (i : Item N d v) (j : Fin N) (hj : j.val < i.n) :
    reverseOrder i j = (i.us ⟨j.val,hj⟩,i.b ⟨j.val,hj⟩) := by sorry

theorem order_eq (i : Item N d v) :
    order i = Fin.append (frontCell i) (backCell i) ∘ (finCongr i.size.symm) := by sorry

theorem order_spec (i : Item N d v) :
    Function.Bijective (order i) ∧ StrictMono (ranked (fun x => !marked i x) ∘ order i) := by sorry

theorem reverseOrder_spec (i : Item N d v) :
    Function.Bijective (reverseOrder i) ∧ StrictMono (ranked (marked i) ∘ reverseOrder i) := by sorry

end FourierSchur.RectWire

/-! # D.3. From the Q records to a mask of all cells in the rectangle -/
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Classical
namespace FourierSchur.RectWire
open RectRegisters RectSpec RoutingCircuit BitCircuit
open Tableaux (row col)

variable {N d v : ℕ}

def coord (z : Fin 4) (i : Item N d v) (j : Fin N) : Fin (N+1) :=
  (copy i).data (finProdFinEquiv (j,z)).succ

theorem length_from : From (copy (N:=N) (d:=d) (v:=v)) Item.l 0 := by sorry

theorem coord_from (z : Fin 4) : From (copy (N:=N) (d:=d) (v:=v)) (coord z) 0 := by sorry

theorem coord_val (i : Item N d v) (j : Fin N) (hj : j.val < i.l.val) :
    (coord 1 i j).val = (col (i.Q.val.symm ⟨j.val,hj⟩)).val ∧
    (coord 0 i j).val = (row (i.Q.val.symm ⟨j.val,hj⟩)).val := by sorry

def wide (hd : d ≤ N) (hv : v ≤ N) (x : Fin v × Fin d) : Fin (N+1) × Fin (N+1) :=
  ((x.1.castLE hv).castSucc,(x.2.castLE hd).castSucc)

theorem live (hd : d ≤ N) (hv : v ≤ N) (i : Item N d v)
    (j : Fin N) (hj : j.val < i.l.val) :
    (coord 1 i j,coord 0 i j) = wide hd hv (frontCell i
      (i.L.C.val (i.Q.val.symm ⟨j.val,hj⟩))) := by sorry

theorem mask_spec (hd : d ≤ N) (hv : v ≤ N) (i : Item N d v) (x : Fin v × Fin d) :
    (∃ j : Fin N, j.val < i.l.val ∧ (coord 1 i j,coord 0 i j) = wide hd hv x)
      ↔ ∃ t, frontCell i t = x := by sorry

theorem mask_from (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N)
    (q : Fin N → Fin v × Fin d) :
    From copy (fun i : Item N d v => marked i ∘ q) (RectMark.budget N) := by sorry

end FourierSchur.RectWire

end
end

-- Cut Insert Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Deleting aligned bottom steps from a residual word, including the
induced order-preserving renumbering of both masks. -/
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

def flat (y : Residual k r d) (b : Bool) (i : Fin k) :=
  Sum.map id (row y.2 b) ((chosenMask b y.1).val i)

theorem aligned_iff {p : Labels k (r+d+1)} {y : Residual k r (d+1)} :
    Aligned p y ↔ ∀ b i, row p b i = r+d ↔ flat y b i = Sum.inr d := by sorry

theorem flat_kept {y : Residual k r (d+1)} {z : Residual m r d}
    {e : Bool → Fin m → Fin k} {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hz : Deletes d y.2 z.2 f)
    (hm : ∀ b i, (chosenMask b y.1).val (e b i) =
      Sum.map id (f b) ((chosenMask b z.1).val i)) (b : Bool) (i : Fin m) :
    flat y b (e b i) = flat z b i := by sorry

theorem delete_any (ht : 1 < t) (p : Labels k (d+1)) :
    ∃ (m : ℕ) (a : Labels m d) (e : Bool → Fin m → Fin k), Deletes d p a e := by sorry

theorem reduce_mask {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a : Labels m (r+d)} {z : Labels n d}
    {e : Bool → Fin m → Fin k} {f : Bool → Fin n → Fin y.1.1.val}
    (ha : Deletes (r+d) p a e) (hz : Deletes d y.2 z f) (h : Aligned p y) (b : Bool) :
    ∃ u : Mask m r n, ∀ i, (chosenMask b y.1).val (e b i) = Sum.map id (f b) (u.val i) := by sorry

theorem mask_le (u : Mask m r n) : n ≤ m := by sorry

theorem aligned_exists (ht : 1 < t) {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) : ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d), Inserts p y a z := by sorry

end FourierSchur.CutInsert

end
end

-- Cut Ratio Unique
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniqueness of deleting and inserting the bottom row in Lemma 5.6. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioUnique
open Tableaux hiding row
open HeckeEncoding HeckeSplit CutRatioDelete
open AlphabetRestriction (lengths)
open BottomSort (rowAt)
open Finset

variable {k m n r c d : ℕ} {t : ℝ}

theorem column_number {s : Shape k} (P : SYT s) (i : Fin k) :
    (col (P.val.symm i)).val =
    (univ.filter fun j : Fin k => j < i ∧ rowAt P j = rowAt P i).card := by sorry

theorem tableau_rows {s : Shape k} {P Q : SYT s}
    (h : ∀ i, rowAt P i = rowAt Q i) : P = Q := by sorry

theorem row_ext {p q : Labels k c} (h : ∀ b i, row p b i = row q b i) : p = q := by sorry

variable {p q : Labels k (d+1)} {a a' : Labels m d} {e f : Bool → Fin m → Fin k}

theorem delete_size (h : Deletes d p a e) : m + lengths p.1.val d = k := by sorry

theorem kept_eq (h : Deletes d p a e) (h' : Deletes d q a' f)
    (hb : ∀ b i, row p b i = d ↔ row q b i = d) : e = f := by sorry

theorem deletes_unique (h : Deletes d p a e) (h' : Deletes d p a' f) : a = a' ∧ e = f := by sorry

theorem insert_unique (h : Deletes d p a e) (h' : Deletes d q a f)
    (hb : ∀ b i, row p b i = d ↔ row q b i = d) : p = q := by sorry

theorem formula (ht : 1 < t) (h : Deletes d p a e) : Formula t d p a e := by sorry

end FourierSchur.CutRatioUnique

end
end

-- Cut Ratio Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Commutation of an alphabet split with insertion of the prescribed
last letters, and the prefix support of the normalized columns. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioWord
open Tableaux (Word)
open HeckeEncoding HeckeFactor HeckeSplit CutRatioDelete
open PathMarginals (turn amplitude)
open ThresholdProject (chosenMask)
open AlphabetMask (Pair Mask Tag low mergePair)
open AlphabetRestriction (lengths)
open Finset

variable {k m n r c d : ℕ} {t : ℝ}

def pad (e : Fin m → Fin k) (x : Word m d) : Word k (d+1) :=
  fun i => if h : i ∈ Set.range e then (x h.choose).castSucc else Fin.last d

theorem pad_extends {e : Fin m → Fin k} (he : StrictMono e) (x : Word m d) :
    Extends e x (pad e x) := by sorry

def both (e : Bool → Fin m → Fin k) (x : Pair m d) : Pair k (d+1) :=
  (pad (e false) x.1,pad (e true) x.2)

def arg (b : Bool) (x : Pair k c) : Word k c := if b then x.2 else x.1

theorem at_side (b : Bool) (e : Bool → Fin m → Fin k) (x : Pair m d) :
    arg b (both e x) = pad (e b) (arg b x) := by sorry

theorem pad_bottom {p : Labels k (d+1)} {a : Labels m d} {e}
    (h : Deletes d p a e) (b : Bool) (x : Word m d) (i : Fin k) :
    pad (e b) x i = Fin.last d ↔ row p b i = d := by sorry

theorem split_side (b : Bool) (u : Tag k r) (x : Pair u.1.val d) :
    arg b (mergePair (low r d) ⟨u,x⟩) =
      Hecke.fill (low r d).l (low r d).r (chosenMask b u).val (arg b x) := by sorry

theorem commute {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a : Labels m (r+d)} {z : Residual m r d}
    {e : Bool → Fin m → Fin k} {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hp : Deletes (r+d) p a e) (hy : Deletes d y.2 z.2 f)
    (hm : ∀ b i, (chosenMask b y.1).val (e b i) = Sum.map id (f b) ((chosenMask b z.1).val i))
    (hal : Aligned p y) (x : Pair z.1.1.val d) (b : Bool) :
    Extends (e b) (arg b (mergePair (low r d) ⟨z.1,x⟩))
      (arg b (mergePair (low r (d+1)) ⟨y.1,both f x⟩)) := by sorry

theorem turned (ht : 0 < t) (p : Labels k c) (b : Bool) (x : Pair k c) :
    encode k c t x p =
      encode k c t (arg b x,arg (!b) x) (turn b p) := by sorry

theorem nonzero (ht : 0 < t) {p : Labels k c} {x : Pair k c} (b : Bool)
    (h : encode k c t x p ≠ 0) :
    HeckeCharacter.lift k c t (HeckeTensor.unit (turn b p).2.1 (turn b p).2.2)
      (arg b x) (arg (!b) x) ≠ 0 := by sorry

/-- For rows of the residual encoder whose paired words have last
letters at the prescribed times, no competing tableau can have more
last-row steps than the prescription in any prefix. -/
theorem minimum (ht : 0 < t) {p u : Labels k (d+1)} {a : Labels m d} {e}
    (h : Deletes d p a e) {x : Pair m d}
    (hu : encode k (d+1) t (both e x) u ≠ 0) (b : Bool) (j : ℕ) :
    CutLaw.input j b u d ≤ CutLaw.input j b p d := by sorry

end FourierSchur.CutRatioWord

end
end

-- Cut Law Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Tail and support of the iterated transition law -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open RowCut (mismatch supportSet supportSet_iff prob prob_nonneg prob_sum)
open Finset
variable {d i r : ℕ} {q : ℝ}

theorem expect_zero (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ)
    (r : ℕ) (l : RowCut.Shape) (hz : ∀ i, d+r ≤ i → l i = 0)
    (hg : ∀ m, (∀ i, l (r+i) ≤ m i ∧ m i ≤ l i) → g m = 0) :
    expect q d g r l = 0 := by sorry

theorem mismatch_expect (hq : 0 < q) (hq' : q < 1) (hi : i < d)
    (r : ℕ) (l : RowCut.Shape) (hl : Antitone l)
    (hz : ∀ j, d+r ≤ j → l j = 0) (b : ℕ) :
    expect q d (mismatch b i) r l ≤
      mismatch b (i+r) l + (r:ℝ)*(q^(i+1)/(1-q)) := by sorry

end FourierSchur.CutLaw

end
end

-- Cut Width Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The overwidth projection on the residual tableau register

The input includes every length up to M as a coherent direct sum.
The projection onto wide residual shapes is diagonal in the output
basis of the split, including both masks. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthProjection
open Matrix Tableaux HeckeEncoding HeckeSplit HeckeFactor
open AlphabetMask (Cut)
open AlphabetRestriction (lengths lengths_mono lengths_zero)
open RowCut (Words)
open CutWidthLaw (over)
variable {k d r u w M v : ℕ} {t q : ℝ}

theorem width_first (s : Shape k) : width s = lengths s 0 := by sorry

theorem size_eq (s : Shape k) (hs : height s ≤ u) :
    ∑ i ∈ Finset.range u, lengths s i = k := by sorry

abbrev Input (k u w : ℕ) := {p : Labels k u // width p.1.val ≤ w}
abbrev Inputs (M u w : ℕ) := Σ k : Fin (M+1), Input k.val u w
abbrev Outputs (M r d : ℕ) := Σ k : Fin (M+1), Residual k.val r d

def Q (k r d v : ℕ) : Matrix (Residual k r d) (Residual k r d) ℂ :=
  Matrix.diagonal fun z => if v < width z.2.1.val then 1 else 0

theorem Q_diag (k r d v : ℕ) :
    Q k r d v = Matrix.diagonal (fun z : Residual k r d =>
      (over v (lengths z.2.1.val) : ℂ)) := by sorry

theorem Q_star (k r d v : ℕ) : (Q k r d v)ᴴ = Q k r d v := by sorry

theorem Q_idem (k r d v : ℕ) : Q k r d v * Q k r d v = Q k r d v := by sorry

def bad (C : Cut r d u) (k w v : ℕ) (t : ℝ) :
    Matrix (Residual k r d) (Input k u w) ℂ :=
  (Q k r d v * U C k t).submatrix id Subtype.val

def direct (C : Cut r d u) (M w v : ℕ) (t : ℝ) :
    Matrix (Outputs M r d) (Inputs M u w) ℂ :=
  Matrix.blockDiagonal' fun k : Fin (M+1) => bad C k.val w v t

def mass (q : ℝ) (r d v : ℕ) (p : Labels k u) : ℝ :=
  CutLaw.expect q d (over v) r (lengths p.1.val)

theorem mass_le (hq : 0 < q) (hq' : q < 1) (hu : u = d+r) (hu' : 0 < u)
    (hd : 4*d ≤ u) (hm : k ≤ M) (p : Input k u w) :
    mass q r d (min w (Encoding.up (2*M) u)) p.val ≤ (M:ℝ) * q^((u+3)/4) := by sorry

theorem norm_diagonal {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℂ) (p : X → ℝ)
    (hA : Aᴴ * A = Matrix.diagonal fun i => (p i : ℂ)) (ψ : Words X) :
    ‖A.toEuclideanLin.toContinuousLinearMap ψ‖ ^ 2 = ∑ i, p i * ‖ψ i‖ ^ 2 := by sorry

theorem norm_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℂ) (p : X → ℝ)
    (hA : Aᴴ * A = Matrix.diagonal fun i => (p i : ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ i, p i ≤ R) : ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ R := by sorry

/-- The residual length promised by a width cutoff, including the empty shape. -/
theorem length_le (p : Labels k d) (hw : width p.1.val ≤ v) : k ≤ d*v := by sorry

def overflow (k r d v : ℕ) : Matrix (Residual k r d) (Residual k r d) ℂ :=
  Matrix.diagonal fun z => if d*v < z.1.1.val then 1 else 0

theorem overflow_star (k r d v : ℕ) : (overflow k r d v)ᴴ = overflow k r d v := by sorry

theorem overflow_idem (k r d v : ℕ) :
    overflow k r d v * overflow k r d v = overflow k r d v := by sorry

/-- The length overflow subspace lies in the overwidth subspace of §5.3. -/
theorem overflow_absorbs (k r d v : ℕ) :
    overflow k r d v * Q k r d v = overflow k r d v := by sorry

theorem bad_gram (C : Cut r d u) (k w v : ℕ) (t : ℝ)
    (h : (U C k t)ᴴ * Matrix.diagonal (fun z : Residual k r d =>
          (over v (lengths z.2.1.val) : ℂ)) * U C k t =
      Matrix.diagonal (fun p : Labels k u => (mass (t⁻¹^2) r d v p : ℂ))) :
    (bad C k w v t)ᴴ * bad C k w v t =
      Matrix.diagonal (fun p : Input k u w => (mass (t⁻¹^2) r d v p.val : ℂ)) := by sorry

theorem direct_gram (C : Cut r d u) (M w v : ℕ) (t : ℝ)
    (h : ∀ k : ℕ, (bad C k w v t)ᴴ * bad C k w v t =
      Matrix.diagonal (fun p : Input k u w => (mass (t⁻¹^2) r d v p.val : ℂ))) :
    (direct C M w v t)ᴴ * direct C M w v t =
      Matrix.diagonal (fun p : Inputs M u w => (mass (t⁻¹^2) r d v p.2.val : ℂ)) := by sorry

/-- All coherent lengths have the same cutoff and probability bound. -/
theorem direct_bound (C : Cut r d u) (M w : ℕ) (ht : 1 < t)
    (hu : u = d+r) (hu' : 0 < u) (hd : 4*d ≤ u)
    (h : ∀ k : ℕ, (bad C k w (min w (Encoding.up (2*M) u)) t)ᴴ *
      bad C k w (min w (Encoding.up (2*M) u)) t =
      Matrix.diagonal (fun p : Input k u w =>
        (mass (t⁻¹^2) r d (min w (Encoding.up (2*M) u)) p.val : ℂ))) :
    ‖(direct C M w (min w (Encoding.up (2*M) u)) t).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      (M:ℝ) * (t⁻¹^2)^((u+3)/4) := by sorry

end FourierSchur.CutWidthProjection

end
end

-- Shear End Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, the physical composite with both preparations discharged -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ShearEndCircuit

open Model Matrix CountLayout NandCompiler Finset
open ShearGatesWords (Block)
open ShearGatesPhysical ShearGatesReference ShearGatesNumbers
open ShearGatesDecode (lift recover sandwich)
open ShearEndAction ShearEndWires ShearEndLayout ShearEndAggregate ShearEndEncoder ShearEndRegister
open scoped Matrix.Norms.L2Operator Classical

variable {R : Type} [Fintype R] {n p κ l a t u : ℕ} {A c L : ℝ}

def transfer (l : ℕ) (U : Mat n) (x : Coeff n) : Coeff n :=
  if hu : U ∈ unitaryGroup (Fin n) ℂ then (ShearEndAction.action hu l x).choose else x

def output (l : ℕ) (U : Block n p → Mat n) (x : R → Block n p → Coeff n)
    (r : R) (h : Block n p) : Coeff n := transfer l (U h) (x r h)

theorem norm_transfer (U : Mat n) (x : Coeff n) :
    ∑ i ∈ cutoff n l, ‖transfer l U x i‖^2 = ∑ i ∈ cutoff n l, ‖x i‖^2 := by sorry

theorem formula {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (x : Coeff n) :
    FiniteShears.input (cutoff n l) (transfer l U x) = FiniteShears.ideal U (cutoff n l) x := by sorry

omit [Fintype R] in
theorem pullback (μ : R → Block n p → ℂ) (x : R → Block n p → Coeff n)
    (U : Block n p → Mat n) (hu : ∀ r h, μ r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ) :
    prepared (2*κ) (cutoff n l) μ (output l U x) =
      transformed (2*κ) (cutoff n l) μ x U := by sorry

def Applied (F : Block n p → Mat n) (S : Circuit (widthAll n p κ t + a)) : Prop :=
  ∀ v : Space (size n p (2*κ)), run S (embed (activeLayout n p κ t a) v) =
    embed (activeLayout n p κ t a) (quantum (bitPerm F (2*κ)) v)

theorem apply_exact {F : Block n p → Mat n}
    {S : Circuit (size n p (2*κ) + a)} (hS : Bennett.BothWays S (bitPerm F (2*κ))) (t : ℕ) :
    ∃ c : Circuit (widthAll n p κ t + a), c.length = S.length ∧
      Applied (κ:=κ) (a:=a) (t:=t) F c := by sorry

theorem staged_error {F : Block n p → Mat n} {S : Circuit (widthAll n p κ t + a)}
    (hS : Applied (κ:=κ) (a:=a) (t:=t) F S)
    (v w : R → Space (size n p (2*κ))) :
    ‖lift S (staged n p κ t a v) - staged n p κ t a w‖^2 =
      ∑ r, ‖quantum (bitPerm F (2*κ)) (v r) - w r‖^2 := by sorry

theorem simulate (hn : 1 ≤ n) (hl : l ≤ n^2) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hk : threshold A c * L ≤ (κ:ℝ))
    {F U : Block n p → Mat n} {G : Circuit (size n p (2*κ) + u)}
    (hG : Bennett.BothWays G (bitPerm F (2*κ)))
    (J : Circuit (SumWidth n κ t))
    (hJ : Tested (κ:=κ) (t:=t) (cutoff n l) (Real.exp (-A*L)/5) J)
    (S : Circuit (widthAll n p κ t + a)) (hS : Applied (κ:=κ) (a:=a) (t:=t) F S)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Coeff n)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ j ∈ cutoff n l, ‖x r h j‖^2 = 1)
    (hu : ∀ r h, μ r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, μ r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^(2*κ)) ^ 2) :
    ‖lift (sandwich (prepareGate n p κ t a J) S) (registered κ t a (cutoff n l) μ x) -
      registered κ t a (cutoff n l) μ (output l U x)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.ShearEndCircuit

end
end

-- Query Pulse Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Stability under imperfect implementations of pulse calls

Only the action on the embedded promise subspace is approximated.
On leakage vectors the physical calls need only be nonexpansive.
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

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  (j : U →ₗᵢ[ℂ] K) (call : Fin q → ℝ → K → K)

def execute (w : Pulse.Word (Fin q)) (x : K) : K :=
  w.foldl (fun u a => call a.1 a.2 u) x

omit [NormedSpace ℂ K] in
theorem execute_nonexpansive
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (x y : K) :
    ‖execute call w x - execute call w y‖ ≤ ‖x-y‖ := by sorry

theorem execute_error (F : Flow Y) {ε : ℝ}
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤ ε * ‖v‖)
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (v : E) :
    ‖execute call w (j (e v)) - j (e (evolve F w 1 v))‖ ≤ w.length * (ε * ‖v‖) := by sorry

theorem call_tolerance {N d : ℕ} (hN : N ≤ L^d) (A : ℝ) :
    (N:ℝ) * Real.exp (-(A+d)*L) ≤ Real.exp (-A*L) := by sorry

theorem three_errors (hL : 4 ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

theorem execute_tolerance (F : Flow Y)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (d : ℕ) (hL : 4 ≤ L) (w : Pulse.Word (Fin q))
    (hw : ∀ a ∈ w, |a.2| ≤ 1) (hl : w.length ≤ L^d)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+d)*L) * ‖v‖) {S T : R} (v : E)
    (hp : ‖e (evolve F w 1 v) - ρ S (e v)‖ ≤ Real.exp (-(A+1)*L) * ‖v‖)
    (ht : ‖ρ S (e v) - ρ T (e v)‖ ≤ Real.exp (-(A+1)*L) * ‖v‖) :
    ‖execute call w (j (e v)) - j (ρ T (e v))‖ ≤ Real.exp (-A*L) * ‖v‖ := by sorry

end FourierSchur.QueryPulse

end
end

-- C Build
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Uniform coefficient generation for all input lists

The circuit is independent of the coordinates, number of lists, and locations
of their boundaries. Its inputs are binary shifted coordinates in the two
directions and one continuation bit per direction. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuild
open COneLaw CBuildBase CBuildLists CBuildBlocks CBuildBand CBuildValues
open CBuildBlank CBuildDecode
open Finset Interpolation
variable {m n L : ℕ}

theorem band_ext {ι : Type} {A B : CTwoSystem.Band m ι}
    (hd : ∀ i q, A.diag i q = B.diag i q)
    (hl : ∀ i, A.lo i = B.lo i) (hh : ∀ i, A.hi i = B.hi i) : A = B := by sorry

variable (s : Lists m n)

def slice (L : ℕ) (b : Fin s.count) (j : Fin (s.len b)) : Context L :=
  contexts m L (encoded s L) (s.ix ⟨b,j⟩)

def systems (hN : 32*n ≤ 2^L) : Bands s (Lane L) :=
  fun b => band (sites s hN b) (weights (slice s L b))

theorem decoded (hN : 32*n ≤ 2^L) :
    CTwoBase.band (packed m L (encoded s L)) = fuse s (systems s hN) := by sorry

theorem list_valid (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CBuildModel.Valid (sites s hN b) (weights (slice s L b)) := by sorry

theorem change_bounds {X : Type} [Fintype X] {D D' : DecidableEq X} {M : Matrix X X ℝ}
    {B : ℝ} (h : @Bounds X _ D M B) : @Bounds X _ D' M B := by sorry

theorem list_bounds (hN : 32*n ≤ 2^L) (b : Fin s.count) (p : Bits (s.len b))
    (U J : Finset (Fin (s.len b))) (hJ : CFourRoute.Interval J) :
    Bounds (CTwoSystem.full (systems s hN b) p U J) (CTwoSystem.scale L) := by sorry

theorem list_stable (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CTwoSystem.Stable (systems s hN b) L := by sorry

theorem list_accurate (hN : 32*n ≤ 2^L) (b : Fin s.count)
    (p : Bits (s.len b)) (i : Fin (s.len b)) :
    |CTwoSystem.output (systems s hN b) p i (u false) v -
      estimate (s.nodes b) ((2^L:ℕ):ℝ) p (Ioi i) i| ≤ 1/((2^L:ℕ):ℝ)^20 := by sorry

theorem correct (hN : 32*n ≤ 2^L) :
    let A := CTwoBase.band (packed m L (encoded s L))
    CTwoSystem.Stable A L ∧ ∀ p i,
      |CTwoSystem.output A p i (u false) v - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by sorry

theorem interval (hN : 32*n ≤ 2^L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : CFourRoute.Interval J) :
    Bounds (CTwoSystem.full (CTwoBase.band (packed m L (encoded s L))) p U J)
      (CTwoSystem.scale L) := by sorry

end FourierSchur.CBuild

end
end

-- Small Probability Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Boolean circuits for signed content differences and the
truncating multiply. The product is widened before the low bits are
discarded, so no wraparound can reach the retained bits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallProbability
open SmallCornersBits BitCircuit RoutingCircuit ElementaryBits
variable {k p : ℕ}

def minusPrice (w : ℕ) := 2 + 16*(w+1)^3 + 8*(w+1)^2
def contentPrice (k : ℕ) := width k * 2 + width k * 2 + minusPrice (width k)
def deltaPrice (k : ℕ) := contentPrice k + contentPrice k + minusPrice (width k)

theorem minus_int (w : ℕ) (x y : ℤ) :
    BitVec.ofInt w (x-y) = BitVec.ofInt w x - BitVec.ofInt w y := by sorry

theorem coordinate (k : ℕ) : HasCost (fun i : Fin (k+1) => BitVec.ofInt (width k) i.val)
    (width k * 2) := by sorry

theorem content_cost (k : ℕ) : HasCost (fun a : Item k => BitVec.ofInt (width k) (value a))
    (contentPrice k) := by sorry

theorem delta_cost (k : ℕ) :
    HasCost (fun z : Item k × Item k => delta z.1 z.2) (deltaPrice k) := by sorry

def multPrice (p : ℕ) := (2*p+2)*2 + (2*p+2)*2 + 16*(2*p+2+1)^3

theorem mul_eq (p : ℕ) (a b : Word p) :
    mul p a b = ((a.setWidth (2*p+2)) * (b.setWidth (2*p+2))).extractLsb' p (p+1) := by sorry

theorem mul_cost (p : ℕ) :
    HasCost (fun z : Word p × Word p => mul p z.1 z.2) (multPrice p) := by sorry

end FourierSchur.SmallProbability

end
end

-- Exterior Power Wire Alt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Proposition I.1. Width and the diagonal action on the filled top wedge,
expressed directly on tensor words with a copy label at each site. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec SlotBlocks SiteWidth WordCasimir Finset
variable {k d r : ℕ} {m : Word k r} {f : Word k d → ℂ}

theorem alt_tensor (hf : alt m f) (U : Matrix (Fin d) (Fin d) ℂ) :
    alt m (tensor k U f) := by sorry

theorem width (hf : alt m f) : Width r ((vec k d).symm f) := by sorry

def total (i j : Fin d) (f : Word k d → ℂ) (x : Word k d) : ℂ :=
  ∑ p, if x p = i then f (Function.update x p j) else 0

theorem alt_total (hf : alt m f) (i j : Fin d) : alt m (total i j f) := by sorry

theorem full_of_alt {a : Word k d} (ha : full m a) (hf : alt m f)
    {x : Word k d} (hx : f x ≠ 0) : full m x := by sorry

theorem top (a : Word k d) (ha : full m a) (hf : alt m f) (i j : Fin d) (x : Word k d) :
    total i j f x = if i = j then (r : ℂ) * f x else 0 := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Rect Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. A single polylogarithmic cost for all non-Fourier operations -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.RectPrecision
open SchurFront (wiringBudget prec)

def fee (N d v : ℕ) (δ : ℝ) :=
  3*wiringBudget N d (δ/8) + HodgeCircuit.cost N d v (δ/8)

def depth (N : ℕ) (δ : ℝ) := Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊ + 1

variable {N d v : ℕ} {δ : ℝ}

theorem size (hδ : 0 < δ) (hδ' : δ ≤ 1) (N : ℕ) :
    N+2 ≤ ⌈((N:ℝ)+2)/δ⌉₊ := by sorry

theorem room (hδ : 0 < δ) (hδ' : δ ≤ 1) (N : ℕ) : 2 ≤ depth N δ := by sorry

theorem widths (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : d ≤ N) :
    Nat.clog 2 (N+1)+1 ≤ depth N δ ∧ Nat.clog 2 (d+N) ≤ depth N δ := by sorry

theorem precision (hδ : 0 < δ) (hδ' : δ ≤ 1) (N : ℕ) {η : ℝ}
    (hη : δ/16 ≤ η) : prec N η ≤ 8*depth N δ := by sorry

theorem controlled {p L b : ℕ} (h : ∀ (u : ℕ) (x : ℝ), 2 ≤ x → (u:ℝ) ≤ 8*x →
    (SchurBudget.price u:ℝ) ≤ x^p) (hL : 2 ≤ L) (hb : b ≤ 8*L) :
    CosetFirst.polynomial b ≤ L^p := by sorry

theorem arithmetic {D V W P Q L p : ℕ} (hn : 2 ≤ N) (hL : 2 ≤ L)
    (hd : D ≤ L) (hv : V ≤ L) (hw : W+1 ≤ L) (hp : P ≤ L^p) (hq : Q ≤ L^p) :
    3*(N*D*P + 6*N*D + 2715*N*W + 100000*N*(D+W+1)) +
      (100000000000000*(N+1)*(W+1)^3 + 2*(N*V*Q)) ≤
    1000000000000000 * N * L^(3+p) := by sorry

theorem bound : ∃ C c : ℕ, ∀ N d v : ℕ, 2 ≤ N → d ≤ N → v ≤ N → ∀ δ : ℝ,
    0 < δ → δ ≤ 1 → fee N d v δ ≤ C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c := by sorry

end FourierSchur.RectPrecision

end
end

-- Schur Variable Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical input through the height-restricted transform at all lengths -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.SchurVariable
open Model GateBounds SchurFront
open scoped Classical
variable {n d : ℕ} {δ g : ℝ}

def padKey (n d : ℕ) : R n d :=
  fun k μ => (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val

theorem injective (k : Fin (n+1)) : Function.Injective (padKey n d k) := by sorry

theorem front (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hf : (short Main.data n d).has g δ) :
    Routed (variableSource hd) (onLabels (padKey n d)) (↑(wiringBudget n d δ)+g) (δ+δ) := by sorry

end FourierSchur.SchurVariable

end
end

-- Rect FJ Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Rendering the joint Fourier image on the exact rectangle registers -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open scoped Classical
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux RectRegisters
open SchurFront SchurControl
open BitCircuit (code)
variable {n d v : ℕ}

abbrev Spectra (k d : ℕ) := Coset.Sorted k (Fin d) → Coset.Spectrum (SYT (k:=k))

def render (d : ℕ) (k : Fin (n+1)) : Spectra k.val d →ₗ[ℂ] Space (B n d) where
  toFun x := ∑ μ : Coset.Sorted k.val (Fin d), ∑ L : FourierLabel k.val,
    x μ L.1 L.2.1 L.2.2 • ket (fj k μ.val L.2.1 L.2.2)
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

theorem column (k : Fin (n+1)) (l : SchurLabel k.val d) :
    render d k (CosetJoint.joint l) = image k l := by sorry

theorem expand_dst (α : Branch n d v → ℂ) :
    (∑ i, α i • dst i) = ∑ k : Fin (n+1), render d k (CosetJoint.image (words α k)) := by sorry

def output (α : Branch n d v → ℂ) :=
  store (fun k : Fin (n+1) => code k)
    (fun k => store (fun μ => code (contents n d k μ)) (SchurVariableSlice.dst k (words α k)))

theorem render_output (α : Branch n d v → ℂ) :
    (∑ i, α i • dst i) = output α := by sorry

theorem norm_dst (α : Branch n d v → ℂ) :
    ‖∑ i, α i • dst i‖^2 = ∑ i, ‖α i‖^2 := by sorry

theorem source_amplitudes (hd : 2 ≤ d) (α : UnitVec n d v) :
    variableSource hd (input α) = ∑ i, α.val i • src hd i := by sorry

theorem target_amplitudes (α : UnitVec n d v) :
    SchurVariable.onLabels (contents n d) (input α) = ∑ i, α.val i • dst i := by sorry

end FourierSchur.RectFJ

end
end

-- Tensor Call Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Physical action on arbitrary joint amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorCall
open Model Matrix
open SchurFront (variableSource)
open scoped Classical

variable {I : Type} [Fintype I] {l a t : ℕ} {P : I → Mat a → Prop} {B δ : ℝ}

/-- No conditional normalization of the amplitude array is required. -/
structure Joint (l a : ℕ) (I : Type) [Fintype I] (P : I → Mat a → Prop) where
  U : I → Mat a
  x : I → Raw l a
  norm : ∑ i, ∑ k, ∑ y, ‖x i k y‖^2 = 1
  promise : ∀ i, x i ≠ 0 → P i (U i)
  unitary : ∀ i, x i ≠ 0 → U i ∈ unitaryGroup (Fin a) ℂ

def disintegrate (z : Joint l a I P) : Data l a I P :=
  Data.ofUnitary z.U (fun i => weight (z.x i)) (by simp only [weight_sq,z.norm])
    (fun i => normalize (z.x i)) (fun i hi => z.promise i ((weight_zero _).not.mp hi))
    (fun i hi => z.unitary i ((weight_zero _).not.mp hi))

theorem joint_input (ha : 2 ≤ a) (p : I → Bits t) (z : Joint l a I P) :
    controlled p (variableSource ha ∘ (disintegrate z).src) (disintegrate z).weight =
      physical ha p z.x := by sorry

theorem joint_output (ha : 2 ≤ a) (p : I → Bits t) (z : Joint l a I P) :
    controlled p (variableSource ha ∘ (disintegrate z).dst) (disintegrate z).weight =
      physical ha p (transform z.U z.x) := by sorry

theorem source_norm (ha : 2 ≤ a) (x : SchurFront.VariableInput l a) :
    ‖variableSource ha x‖^2 = 1 := by sorry

theorem normal (ha : 2 ≤ a) (p : I → Bits t) (hp : Function.Injective p)
    (z : Joint l a I P) :
    ‖physical ha p z.x‖ = 1 ∧ ‖physical ha p (transform z.U z.x)‖ = 1 := by sorry

theorem arbitrary (ha : 2 ≤ a) (p : I → Bits t)
    (h : RoutedBoth
      (fun w : Data l a I P => controlled p (variableSource ha ∘ w.src) w.weight)
      (fun w => controlled p (variableSource ha ∘ w.dst) w.weight) B δ) :
    RoutedBoth (fun z : Joint l a I P => physical ha p z.x)
      (fun z => physical ha p (transform z.U z.x)) B δ := by sorry

end FourierSchur.TensorCall

end
end

-- Small Cycle Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Binary retained digits and the entire cycle in a single bank of
temporary wires, including the inverse with the same phase convention. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallCycleControl
open Tableaux SmallFourier SmallYoung Model Control
open scoped Classical
variable {k : ℕ}

theorem chain (p : ℕ) (i : Digit k) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ (k-i.val)*budget k p ∧
      ∀ z : Amps k, ‖run c (clean _ _ (joint z)) -
        clean _ _ (joint (partialAction i z))‖ ≤
          ((k-i.val:ℕ):ℝ) * ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by sorry

def cycled (z : Amps k) : Amps k := fun d => action (cycle d) (z d)

theorem cycle_circuit (k p : ℕ) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ k * budget k p ∧
      (∀ z : Amps k, ‖run c (clean _ _ (joint z)) -
        clean _ _ (joint (cycled z))‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) ∧
      (∀ z : Amps k, ‖run (dagger c) (clean _ _ (joint (cycled z))) -
        clean _ _ (joint z)‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) := by sorry

theorem layer_circuit (k p : ℕ) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ k * budget k p ∧
      ∀ x : Perm (k+1) → ℂ,
        ‖run c (clean _ _ (joint (fun d => branch (source x d)))) -
          clean _ _ (joint (prepare x))‖ ≤
          k * ((2:ℝ)^p)⁻¹ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Perm (k+1)))‖ := by sorry

end FourierSchur.SmallCycleControl

end
end

-- Tensor Compress
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Two physical shuffles for simultaneous row compression -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.TensorCompress
open Model BitCircuit NandCompiler Coset TensorBundle TensorReframe
open scoped Classical
variable {l a : ℕ}

def routing (A : Type) [Encoding A] (l a : ℕ) :=
  price A l a + TensorStable.cost l a + 1000000000000 * a^2 * (Nat.clog 2 a + 1)^3

theorem circuit (A : Type) [Encoding A] (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun p : (A × Data l a) × RowWord l a => ket (code p))
      (fun p => ket (code (p.1.1,scatter p.1.2 p.2))) (routing A l a) := by sorry

variable {A X I : Type} [Encoding A] [Fintype I] {δ : ℝ}
  (q : I → A) (m : I → Tags l a) (f : X → I → Data l a → ℂ)

theorem route (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (TensorTwo.middle q m f) (TensorTwo.rotated q m f) (routing A l a) := by sorry

def cost (A : Type) [Encoding A] (l a : ℕ) (δ : ℝ) :=
  MultisetShuffle.budget l (a+1) δ + routing A l a + MultisetShuffle.budget l ((a+1)*a) δ

theorem compress (hq : Function.Injective q) (ha : 2 ≤ a) (hl : l ≤ a^2)
    (he : 0 < δ) (he' : δ ≤ 1/10) (hn : ∀ x, ∑ i, ∑ y, ‖f x i y‖^2 ≤ 1)
    (hf : ∀ x i, TensorFiber.Fixed (m i) (f x i)) :
    RoutedBoth (TensorTwo.start q m f) (TensorTwo.target q m f) (cost A l a δ) (δ+δ) := by sorry

end FourierSchur.TensorCompress

end
end

-- Tensor Payload
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Conversion from sorted joint symbols to occupation numbers -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.TensorPayload
open Model BitCircuit NandCompiler TensorPad TensorBundle
open TensorCall (header rows)
open SchurFront (VariableInput)
open TensorRows (flat counts)
open scoped Classical
variable {l a : ℕ} [NeZero l] [NeZero a]

def source (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a) : TensorRows.Source l a :=
  (t.val.1,rows ha t.val,val ∘ μ.val)

def coeff (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a) :=
  TensorFiber.compress row val (tag ha t) (f x t) μ

def registers (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ μ : Pairs l a, coeff ha x t μ •
    ket (code (header t.val,source ha t μ))

def numbers (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ μ : Pairs l a, coeff ha x t μ •
    ket (code (header t.val,flat (counts (source ha t μ))))

abbrev Support (l a : ℕ) [NeZero a] (ha : 2 ≤ a) :=
  {p : T l a × Pairs l a // ∃ x : VariableInput l a, coeff ha x p.1 p.2 ≠ 0}

theorem valid (ha : 2 ≤ a) (s : Support l a ha) :
    row ∘ s.val.2.val = (tag ha s.val.1).val ∧ TensorRows.Valid (source ha s.val.1 s.val.2) := by sorry

theorem lift {B M N : ℕ} (ha : 2 ≤ a) (u : T l a → Pairs l a → Space M)
    (v : T l a → Pairs l a → Space N)
    (h : Reach (fun s : Support l a ha => u s.val.1 s.val.2)
      (fun s => v s.val.1 s.val.2) B) :
    Reach (fun x => ∑ t, ∑ μ, coeff ha x t μ • u t μ)
      (fun x => ∑ t, ∑ μ, coeff ha x t μ • v t μ) B := by sorry

theorem count (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (registers (l:=l) ha) (numbers ha) (600*TensorRows.budget a) := by sorry

end FourierSchur.TensorPayload

end
end

-- Refinement Pad Src
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. The padded decoder input in physical coordinates -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux

variable {k n d : ℕ} {s : Shape k}

theorem mu_eq (h : k ≤ n) (G : SSYT s d) :
    SchurBasis.μ (ssyt h G) = CosetPad.sorted h (SchurBasis.μ G) := by sorry

theorem src_eq (h : k ≤ n) (l : SchurLabel k d) :
    DecodePhysical.src (SchurPadLabel.extend h l) =
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
        SchurBack.physical (CosetPad.sorted h (SchurBasis.μ l.2.1))
          (SchurPadLabel.pair h ⟨l.1,T,l.2.2⟩) := by sorry

end FourierSchur.RefinementPad

end
end

-- Schur Pad Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 3.1. Bound both exact conversions and the padded decoder
with one budget for the coherent-length register. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPadBack
open Model NandCompiler BitCircuit GateBounds Control
open Tableaux hiding width
open SchurTrim (Label)
open ShuffleLift (slot slot_ket)
open GridFlagAux (pack_turn turn)
open SchurPadLabel (extend)
variable {n k d B K : ℕ} {δ : ℝ}

open SchurPad (routePrice)

def budget (n d K : ℕ) :=
  routePrice n d + SchurBack.budget n (d+n) K + SchurTrim.budget n d

theorem route_le (hn : 2 ≤ n) (d : ℕ) :
    routePrice n d ≤ SchurTrim.budget n d := by sorry

theorem alphabet (n : ℕ) (hd : 2 ≤ d) :
    Nat.clog 2 (d+n) ≤ 8*Nat.clog 2 d*(Nat.clog 2 n+1) := by sorry

theorem budget_le (hn : 2 ≤ n) (hd : 2 ≤ d) (K : ℕ) :
    budget n d K ≤ 50000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^4 + 4*K := by sorry

end FourierSchur.SchurPadBack

end
end

-- Schur Pad Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 3.1. Use the same capacity-n decoder on a superposition of
all the lengths, including zero and one. Its error does not grow with
the number of lengths. -/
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

abbrev D (n d : ℕ) := DecodePhysical.W n (d+n)
abbrev T (n : ℕ) := width (Fin (n+1))

def amp (a : VariableInput n d) (x : Label n d) :=
  Canonical.transform (a.val x.1) x.2

def padded (x : Label n d) : SchurLabel n (d+n) :=
  extend (Nat.le_of_lt_succ x.1.isLt) x.2

def reg (x : Label n d) : Bits (T n) := code x.1

def controlled (f : SchurLabel n (d+n) → Space (D n d)) (a : VariableInput n d) :=
  ∑ x : Label n d, amp a x • slot (turn (flat (T n) (D n d))) (reg x) (f (padded x))

theorem extend_injective (h : k ≤ n) :
    Function.Injective (extend (d:=d) h) := by sorry

theorem tagged_injective (n d : ℕ) :
    Function.Injective (fun x : Label n d => (reg x,padded x)) := by sorry

theorem norm_amp (a : VariableInput n d) :
    ‖WithLp.toLp 2 (amp a)‖ = 1 := by sorry

theorem decoded (hδ : 0 ≤ δ) (hp : DecodePhysical.Decoded n (d+n) B δ) :
    Close (controlled (n:=n) (d:=d) DecodePhysical.src)
      (controlled DecodePhysical.dst) B δ := by sorry

def plain (a : VariableInput n d) :=
  ∑ x : Label n d, amp a x •
    ket (join (reg x) ((SchurCode.code n (d+n)).output (padded x)))

theorem drop (n d : ℕ) :
    Reach (controlled (n:=n) (d:=d) DecodePhysical.dst) plain (DecodeBridge.gap n (d+n)) := by sorry

end FourierSchur.SchurPadBack

end
end

-- Schur Reduction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.1 on the wires of Theorem 1.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FourierSchur.SchurReduction
open scoped Classical
open Model Tableaux GateBounds SchurMiddle
variable {n d K : ℕ} {g δ : ℝ}

theorem composition (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hp : RefineCode.Prepared n d K δ) (hf : (short Main.data n d).has g δ) :
    Routed (fun a : UnitInput n d => load (SchurCode.code n d).input a.val)
      (fun a => load (SchurCode.code n d).output (Canonical.transform a.val))
      (↑(SchurFront.budget n d δ) + g + ↑(SchurBack.budget n d K)) (δ+δ+δ) := by sorry

theorem physical (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hp : RefineCode.Prepared n d K δ) (hf : (short Main.data n d).has g δ) :
    (schur Main.data n d).both (↑(SchurFront.budget n d δ) + g + ↑(SchurBack.budget n d K))
      (δ+δ+δ) := by sorry

theorem precision {η : ℝ} (hp : RefineCode.Prepared n d K η) (h : η ≤ δ) :
    RefineCode.Prepared n d K δ := by sorry

theorem cost (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hp : RefineCode.Prepared n d K (δ/3)) (hf : (short Main.data n d).has g (δ/3))
    {b : ℝ} (hb : ((SchurFront.budget n d (δ/3) +
      5000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^3 + 4*K : ℕ):ℝ) ≤ b) :
    (schur Main.data n d).both (g+b) δ := by sorry

end FourierSchur.SchurReduction

end
end

-- TM Search
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Polynomial-time candidate selection and table compression

The first accepted word is selected in the given order. An empty list of
accepted words yields the empty circuit. The address set for compression
is finite and independent of the input precision.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.TMSearch
open Model Model.Generation Library SKCompiler TMList TMNet EffectiveLibraryBits

theorem fast_check (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : Access) (hy : Reliable G Y) (hp : SKInput.Supplied G Y) (t : ℕ) :
    Fast (fun z : (List Bool × Numerators n) × W G n =>
      TMNet.check (source Y n) z.1.1.length t z.1.2 z.2) := by sorry

theorem fast_find (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : Access) (hy : Reliable G Y) (hp : SKInput.Supplied G Y) (t : ℕ) :
    Fast (fun z : List Bool × Numerators n × Book G n =>
      TMNet.find (source Y n) z.1.length t z.2.1 z.2.2) := by sorry

theorem fast_squeeze (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : Access) (hy : Reliable G Y) (hp : SKInput.Supplied G Y) :
    Fast (fun z : List Bool × Book G n =>
      TMNet.squeeze (source Y n) z.1.length z.2) := by sorry

end FourierSchur.TMSearch

end
end

-- TM Adjoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Uniform generation of inverse circuits and concatenations

The inverse generator calls the forward printer once at the original
precision. It splits its output into escaped records, reverses that list,
and takes the conjugate transpose of each local numerator matrix. The
width and all active addresses survive unchanged. Neither routine needs
the output length as an input to its machine.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMAdjoint
open Computability Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits
open TMList TMAdjointGate SKInput
open Polynomial (X eval_X)
variable {n : ℕ} {ι : Type}

def packet (s : Slot n) (p : ℕ) : Entry := ⟨n,s.g,s.read p⟩

def rows (L : List (Slot n)) (p : ℕ) : ℕ × Rows Entry :=
  (n,Rows.mk (L.map fun s => packet s p))

theorem code_rows (L : List (Slot n)) (p : ℕ) :
    code (n,Rows.mk (L.map fun s => s.tape p)) = code (rows L p) := by sorry

def invert (z : ℕ × Rows Entry) := unsigned z.1 ++ (z.2.vals.reverse.map output).flatten

theorem fast_invert : Fast invert := by sorry

theorem writes_inverse {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => invert (rows (L i) (p i))) := by sorry

theorem records (L : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (L.map (fun s => s.g.dagger))
      (L.map (fun s => output (packet s p))) := by sorry

theorem inverse_records (L : List (Slot n)) (p : ℕ) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) (dagger (L.map Slot.g)) ts ∧
      invert (rows L p) = unsigned n ++ ts.flatten := by sorry

variable {params : Encoding ι Bool} {width : ι → ℕ} {C D : ∀ i, Circuit (width i)}

theorem uniform_dagger (h : Generation.Uniform params width C) :
    Generation.Uniform params width (fun i => dagger (C i)) := by sorry

theorem involutive (L : Circuit n) : dagger (dagger L) = L := by sorry

theorem uniform_dagger_iff :
    Generation.Uniform params width (fun i => dagger (C i)) ↔
      Generation.Uniform params width C := by sorry

theorem uniform_append (hC : Generation.Uniform params width C)
    (hD : Generation.Uniform params width D) :
    Generation.Uniform params width (fun i => C i ++ D i) := by sorry

end FourierSchur.TMAdjoint

end
end

-- TM Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time word production, given the sequence of target records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMRun
open Model Generation Library EffectiveLibraryBits TMIndex TMStage TMList TMNet SKSelect TMAdvance
open Polynomial
variable {G : Alphabet} {n : ℕ} {M : Read n}

abbrev Task (n : ℕ) := List Bool × Input n

def runStep (hc : Closed G) (M : Read n) (T : Book G n) (z : S G n) : S G n :=
  (z.1, advance hc M T z.1 z.2)

theorem iter (hc : Closed G) (M : Read n) (T : Book G n) (A : Input n) (j : ℕ) :
    (runStep hc M T)^[j] (A, initial G n) = (A,stage hc M T A j) := by sorry

def word (hc : Closed G) (M : Read n) (T : Book G n) (z : Task n) :=
  (stage hc M T z.2 (z.1.length + 1)).2

theorem fast_word (hc : Closed G) (hm : Checks G M) (T : Book G n)
    (P : Polynomial ℕ) (hb : ∀ A k, size (stage hc M T A k) ≤ P.eval k) :
    Fast (word hc M T) := by sorry

def input (a : ℕ → Numerators n) (k : ℕ) : Input n :=
  ⟨(List.range (k+33)).map a⟩

theorem word_eq (hc : Closed G) (M : Read n) (T : Book G n) (a : ℕ → Numerators n)
    (k : ℕ) :
    out (word hc M T (u k,input a k)) = SKProgram.program M (view T) a k := by sorry

end FourierSchur.TMRun

end
end

-- A2 TM Coeff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Coefficients of polynomial families on a Turing machine -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits Finset Polynomial
open ElementaryFunctions (rescale)
open ElementarySeries (primitive)

variable {α β : Type} [Data α] [Data β] {n m : α → ℕ}
variable {P Q : α → ℝ[X]} {f g : α → ℝ}

/-- One machine computes arbitrary coefficients from the family
parameters and the requested unary index. -/
def Coeffs (P : α → ℝ[X]) : Prop :=
  Exact (fun v : α × Ix => (P v.1).coeff v.2.val)

theorem Coeffs.get {h : β → α} {k : β → ℕ} (hp : Coeffs P)
    (hh : Fast h) (hk : Small k) : Exact (fun b => (P (h b)).coeff (k b)) := by sorry

theorem Coeffs.mono (hf : Exact f) (hn : Small n) :
    Coeffs (fun a => C (f a) * X^(n a)) := by sorry

theorem Coeffs.const (hf : Exact f) : Coeffs (fun a => C (f a)) := by sorry

theorem Coeffs.sub (hp : Coeffs P) (hq : Coeffs Q) : Coeffs (fun a => P a - Q a) := by sorry

theorem Coeffs.scale (hf : Exact f) (hp : Coeffs P) : Coeffs (fun a => C (f a) * P a) := by sorry

theorem Coeffs.rescaled (hn : Small n) (hp : Coeffs P) :
    Coeffs (fun a => rescale (n a) (P a)) := by sorry

theorem Coeffs.sum (hn : Small n) (P : α → ℕ → ℝ[X])
    (hp : Coeffs (fun v : α × Ix => P v.1 v.2.val)) :
    Coeffs (fun a => ∑ i ∈ range (n a), P a i) := by sorry

theorem binomial (n m : ℕ) (x y : ℝ) :
    (C x * X^m + C y : ℝ[X])^n =
      ∑ i ∈ range (n+1), C (x^i * y^(n-i) * n.choose i) * X^(m*i) := by sorry

theorem Coeffs.binomial (hn : Small n) (hm : Small m) (hf : Exact f) (hg : Exact g) :
    Coeffs (fun a => (C (f a) * X^(m a) + C (g a))^(n a)) := by sorry

theorem primitive_sum (P : ℝ[X]) (n : ℕ) (hp : P.natDegree ≤ n) :
    primitive P = ∑ i ∈ range (n+1), C (P.coeff i / ((i:ℝ)+1)) * X^(i+1) := by sorry

theorem Coeffs.integrate (hn : Small n) (hp : Coeffs P) (hd : ∀ a, (P a).natDegree ≤ n a) :
    Coeffs (fun a => primitive (P a)) := by sorry

end FourierSchur.A2TM

end
end

-- Query Capacity Conclusion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. A static capacity schedule for the mixed-word transport

The factorization keeps the physical rotations in chronological order.
The bisection matrices use the product order inside each commuting row.
A row is indexed by the interval sizes allowed at its alphabet depth.
The schedule is independent of the word passing through the circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryCapacity
open PrefixCoordinates Finset TwistTree HilbertConnection MixedConnection

variable {α : Type*} [LinearOrder α] {I : Finset α}

theorem width_range {t : TwistTree.Tree I} (ht : Balanced t) (hI : 0 < I.card) (i : ℕ) :
    ∀ j ∈ widths t i, 0 < j ∧ j ≤ I.card := by sorry

theorem plan_range {t : TwistTree.Tree I} (ht : Balanced t) (hI : 0 < I.card) (n : ℕ) :
    ∀ B ∈ plan t n, ∀ j ∈ B, 0 < j ∧ j ≤ I.card := by sorry

variable {k M : ℕ}

theorem plan_bill {t : TwistTree.Tree I} (ht : Balanced t) (hI : 0 < I.card)
    (hM : 0 < M) (n : ℕ) :
    ∀ B ∈ plan t n, ((requests M B).map Prod.fst).sum ≤ 2*((Nat.clog 2 M+1)*(4*M)) ∧
      ∀ K j, (K,j) ∈ requests M B → 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ I.card := by sorry

variable [Fintype α] [Nonempty α]

theorem factor (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (t : TwistTree.Tree I) (s : Site (Sites k))
      (ls : List (List (Op (Space (Sites k) α)))) (xs : List (List (Wire (Sites k) α))),
      TwoGroupsSibling.Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card ∧
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Round I h l) ∧
      xs.length = (Nat.clog 2 k + 2) * Nat.clog 2 I.card ∧
      List.Forall₂ (Batch Prod.fst h univ I) (plan t (Nat.clog 2 k+2)) xs ∧
      (xs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
        eval Prod.fst h t (comb k) := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Synchronizing the site pairs in every letter-bisection layer

A single layer never uses two different overlapping pairs of site blocks.
Each block has constant orientation. All cuts with an empty alphabet or
an empty arm disappear before the physical call budget is charged. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.QueryCut
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {h : ℝ} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

def Solid (d : S → Bool) (A : Finset S) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, d i = d j

def Arms (d : S → Bool) : Site S → Prop
  | .empty | .leaf _ => True
  | .node a b => Solid d a.support ∧ Solid d b.support

omit [Fintype S] in
theorem arms_of_solid {s : Site S} (h : Solid d s.support) : Arms d s := by sorry

def Aligned (g z : Rect S α) : Prop :=
  Disjoint g.sites z.sites ∨ g.A = z.A ∧ g.B = z.B

structure Batch (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α)
    (B : Finset ℕ) (xs : List (Wire S α)) : Prop where
  base : QueryCapacity.Batch d h E I B xs
  solid : ∀ g ∈ xs, Solid d g.1.A ∧ Solid d g.1.B
  aligned : xs.Pairwise (fun g z => Aligned g.1 z.1)
  live : ∀ g ∈ xs, g.1.sites.Nonempty ∧ g.1.I.Nonempty
  sides : ∀ g ∈ xs, g.1.A.Nonempty ∧ g.1.B.Nonempty

variable {xs ys : List (Wire S α)}

theorem Batch.combine (hx : Batch d h E I B xs) (hy : Batch d h F J B ys)
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ g ∈ xs, ∀ z ∈ ys, Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    Batch d h T K B (xs ++ ys) := by sorry

/-- The temporary predicate fixes both arms during an alphabet recursion. -/
def TrackFor (P : Rect S α → Prop) (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) :
    List (Finset ℕ) → Op (Space S α) → Prop
  | [], X => X = 1
  | B :: bs, X => ∃ xs Y, Batch d h E I B xs ∧ (∀ g ∈ xs, P g.1) ∧
      TrackFor P d h E I bs Y ∧ X = Y * (xs.map Prod.snd).prod

abbrev Track (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) :=
  TrackFor (fun _ => True) d h E I

variable {P : Rect S α → Prop} {bs cs : List (Finset ℕ)} {X Y : Op (Space S α)}

theorem idle (P : Rect S α → Prop) (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α)
    (bs : List (Finset ℕ)) : TrackFor P d h E I bs 1 := by sorry

theorem TrackFor.base (hx : TrackFor P d h E I bs X) :
    QueryCapacity.Track d h E I bs X := by sorry

theorem TrackFor.erase (hx : TrackFor P d h E I bs X) : Track d h E I bs X := by sorry

theorem TrackFor.par (hx : TrackFor P d h E I bs X) (hy : TrackFor P d h F J bs Y)
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ g z, InBox d h E I g → InBox d h F J z → P g.1 → P z.1 → Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    TrackFor P d h T K bs (X*Y) := by sorry

theorem TrackFor.seq (hx : TrackFor P d h E I bs X) (hy : TrackFor P d h E I cs Y) :
    TrackFor P d h E I (bs ++ cs) (Y*X) := by sorry

theorem Track.base (hx : Track d h E I bs X) :
    QueryCapacity.Track d h E I bs X := by sorry

theorem Track.rows (hx : Track d h E I bs X) :
    ∃ ls : List (List (Wire S α)), List.Forall₂ (Batch d h E I) bs ls ∧
      (ls.map fun xs => (xs.map Prod.snd).prod).reverse.prod = X := by sorry

open Filter Topology Connection ConnectionCommute SiteConnection
variable {A Z : Finset S}

theorem empty_letters (hab : Disjoint A Z) (hu : C d A Z (∅ : Finset α) J h X) : X = 1 := by sorry

def Fixed (A Z : Finset S) (r : Rect S α) := r.A = A ∧ r.B = Z

theorem single (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hw : C d A Z I J h X) (hb : I.card ∈ B) :
    TrackFor (Fixed A Z) d h (A ∪ Z) I [B] X := by sorry

theorem alphabet {t : TwistTree.Tree I} (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hu : TwistTree.Product d A Z h t X) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    TrackFor (Fixed A Z) d h (A ∪ Z) I bs X := by sorry

theorem sites [Nonempty α] (d : S → Bool) (h : ℝ) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (hArms : Arms d s) (n : ℕ) (hn : height s ≤ n) :
    Track d h s.support I (plan t n) (eval d h t s) := by sorry

end FourierSchur.QueryCut

end
end
