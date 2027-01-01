import Reference.SchurTransform.RefinementCircuit
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Hecke.PhaseCorrection
import Reference.SchurTransform.Padding
import Reference.RowOperations.RowsRealize
import Reference.QueryCircuits.QueryKeyCost
import Reference.Encodings.RectCreateRoute
import Reference.Uniformity.LetterEncoding
import Reference.CircuitPrimitives.DyadicFlag
import Reference.SchurTransform.TrimmingCost
import Reference.Hecke.InitialState
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Reference.Encodings.RectCorner
import Reference.CircuitPrimitives.WidthSubset
import Reference.QueryCircuits.QueryScanSort
import Reference.Arithmetic.ConditionalProbabilities
import Reference.RowOperations.LastRow
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Interactions.QueryCapacity
import Reference.CircuitPrimitives.CFourBlocks
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.CapacityInput
import Reference.CircuitPrimitives.CountPhase

-- Query Cut Level
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The ordered balanced tree agrees with integer bisection -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace FourierSchur.QueryCutLevel
open Finset TwistSites QueryKey
variable {S : Type*} [DecidableEq S] {d k m : ℕ} {I J : Finset (Fin d)}

def step (x : ℕ) (p : ℕ × ℕ) :=
  if x < (p.1+p.2)/2 then (p.1,(p.1+p.2)/2) else ((p.1+p.2)/2,p.2)

theorem locate_step (x n lo hi : ℕ) :
    locate x (n+1) lo hi = step x (locate x n lo hi) := by sorry

theorem window_step (k : ℕ) (j : Fin d) :
    window (k+1) j = step j.val (window k j) := by sorry

theorem interval_sub (hkm : k ≤ m) (j : Fin d) : interval m j ⊆ interval k j := by sorry

def At (k : ℕ) (I : Finset (Fin d)) : Prop :=
  ∃ lo hi, lo ≤ hi ∧ hi ≤ d ∧ I = region d lo hi ∧
    ∀ j ∈ I, window k j = (lo,hi)

theorem At.root (d : ℕ) : At 0 (univ : Finset (Fin d)) := by sorry

theorem At.cell (h : At k I) (j : Fin d) (hj : j ∈ I) : I = interval k j := by sorry

theorem At.leaf (h : At k I) (hc : I.card ≤ 1) (hm : k ≤ m)
    (A Z : Finset S) : Local A Z I m [] := by sorry

theorem lower_half {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ d) (he : I = region d lo hi)
    (hs : ∀ i ∈ left I J, ∀ j ∈ right I J, i < j)
    (hc : (left I J).card = I.card / 2) :
    left I J = region d lo ((lo+hi)/2) := by sorry

theorem At.split (h : At k I) (hs : ∀ i ∈ left I J, ∀ j ∈ right I J, i < j)
    (hc : (left I J).card = I.card / 2) :
    At (k+1) (left I J) ∧ At (k+1) (right I J) ∧
      ∀ j ∈ I, j ∈ right I J ↔ (window k j).1 + I.card / 2 ≤ j.val := by sorry

theorem At.single {A Z : Finset S} (h : At k I) (ha : A.Nonempty) (hz : Z.Nonempty)
    (hc : 2 ≤ I.card) (hl : (left I J).card = I.card / 2)
    (hr : (right I J).card = (I.card+1)/2)
    (hs : ∀ j ∈ I, j ∈ right I J ↔ (window k j).1 + I.card / 2 ≤ j.val) :
    Local A Z I k [(⟨A,Z,I⟩,right I J)] := by sorry

end FourierSchur.QueryCutLevel

/-! # Lemma 6.1. Generating one entire bisection at each depth -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QueryCutLevel
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
open TwoGroupsSibling (Ordered)
open QuerySegmentsWire (weighted phase)
variable {S : Type*} [Fintype S] [DecidableEq S] {a n : ℕ}
  {d : S → Bool} {A Z : Finset S} {I J : Finset (Fin a)} {B : Finset ℕ}
  {X : ℝ → Op (Space S (Fin a))}

/-- The branch mask is allowed to include arbitrary letters outside the
parent interval. Restricting it leaves the differential equation unchanged. -/
theorem restrict_mask (hab : Disjoint A Z) {h : ℝ} {U : Op (Space S (Fin a))}
    (hu : C d A Z I J h U) : C d A Z I (right I J) h U := by sorry

theorem single (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hw : ∀ h, C d A Z I J h (X h)) (hb : I.card ∈ B) (hi : At n I)
    (hc : 2 ≤ I.card) (hl : (left I J).card = I.card / 2)
    (hr : (right I J).card = (I.card+1)/2)
    (hs : ∀ j ∈ I, j ∈ right I J ↔ (QueryKey.window n j).1 + I.card / 2 ≤ j.val) :
    Track (Local A Z I) (Fixed A Z) d (A ∪ Z) I n [B] X := by sorry

theorem alphabet {t : TwistTree.Tree I} (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hi : At n I) (ho : Ordered t) (hbal : TwistTree.Balanced t)
    (hu : ∀ h, Product d A Z h t (X h)) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    Track (Local A Z I) (Fixed A Z) d (A ∪ Z) I n bs X := by sorry

/-- The index resets to zero each time a new site level begins. -/
theorem schedule [Nonempty (Fin a)] (d : S → Bool) (t : TwistTree.Tree (univ : Finset (Fin a)))
    (ho : Ordered t) (hbal : TwistTree.Balanced t) {s : Site S} (hs : s.Valid) (hArms : Arms d s)
    (n : ℕ) (hn : height s ≤ n) :
    Track (fun i => Level (i % depth t)) (fun _ => True) d s.support univ 0 (plan t n)
      (fun h => eval d h t s) := by sorry

end FourierSchur.QueryCutLevel

/-! # Lemma 6.1. Exact placement of all active alphabet intervals -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FourierSchur.QueryCutLevel
open Finset PrefixCoordinates TwistTree
open QueryCapacity (Rect Wire plan plan_length template zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_at (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (List (Rect (Sites k) (Fin d) × Finset (Fin d)))),
      rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ i (hi : i < rows.length), Level (i % Nat.clog 2 d) rows[i]) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by sorry

theorem factor (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (List (Rect (Sites k) (Fin d) × Finset (Fin d)))),
      rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by sorry

variable {S : Type*} [DecidableEq S] [Fintype S] {d n : ℕ} {o : S → Bool} {h : ℝ}
  {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ} {row : Row S d}
  {zs : List (Wire S (Fin d))}

section
open QueryKey
variable {r : Entry S d}

omit [Fintype S] in
theorem Level.offset (hl : Level n row) (hr : r ∈ row) (i : Fin d) (hi : i ∈ r.1.I) :
    (window n i).1 + (i.val - (window n i).1) = i.val ∧
    i.val - (window n i).1 < r.1.I.card ∧
    (i ∈ r.2 ↔ r.1.I.card / 2 ≤ i.val - (window n i).1) := by sorry

omit [Fintype S] in
/-- Each child prepared at the following depth has the same boundaries
as the half specified by the current cut. -/
theorem Level.child (hl : Level n row) (hr : r ∈ row) (i : Fin d) (hi : i ∈ r.1.I) :
    interval (n+1) i = if i ∈ r.2 then r.2 else TwistSites.left r.1.I r.2 := by sorry

end

theorem matches_fst (hm : List.Forall₂ (Matches o h) row zs) :
    row.map Prod.fst = zs.map Prod.fst := by sorry

theorem matches_apart (hm : List.Forall₂ (Matches o h) row zs)
    (hb : QueryCut.Batch o h E I sizes zs) :
    row.Pairwise (fun g z => QueryCapacity.Apart g.1 z.1) := by sorry

/-- Even when the same site occurs in many cuts, an active letter of that site
is sent to exactly one slot. The witness is a position, so repeated entries
cannot satisfy this statement. -/
theorem Level.cover_unique (hl : Level n row) (hm : List.Forall₂ (Matches o h) row zs)
    (hb : QueryCut.Batch o h E I sizes zs) (r : Entry S d) (hr : r ∈ row) (s : S)
    (hs : s ∈ r.1.sites) (j : Fin d) (hj : 2 ≤ (QueryKey.interval n j).card) :
    ∃! i : Fin row.length, s ∈ (row.get i).1.sites ∧ j ∈ (row.get i).1.I := by sorry

end FourierSchur.QueryCutLevel

end
end

-- Query Key Correct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Exact fibers of the dynamic query keys -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryKey
open Finset QueryCapacity QueryCutLevel
open scoped Classical
variable {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {row : Layer S d} {r t : Item S d}

def cell (k : ℕ) (I : Finset (Fin d)) :=
  if h : I.Nonempty then window k h.choose else (0,0)

def payload (d : ℕ) (a : ℕ × ℕ) : BitVec (bits d) × BitVec (bits d) :=
  (BitVec.ofNat (bits d) a.1,BitVec.ofNat (bits d) a.2)

def key (e : Fin n ≃ S) (k : ℕ) (r : Item S d) : RoutingRecord.Word (keyBits n d) :=
  RectMark.addr (((true,index e r.1.sites),payload d (cell k r.1.I)) : Raw n d)

def idle (d : ℕ) (i : Fin n) : RoutingRecord.Word (keyBits n d) :=
  RectMark.addr (((false,i.castSucc),0,0) : Raw n d)

theorem live_test (k : ℕ) (j : Fin d) :
    ((registers k j).2.1+1).ult (registers k j).2.2 = true ↔
      2 ≤ (interval k j).card := by sorry

theorem idle_injective (d n : ℕ) : Function.Injective (@idle n d) := by sorry

omit [Fintype S] in
theorem idle_ne (e : Fin n ≃ S) (k : ℕ) (r : Item S d) (i : Fin n) :
    idle d i ≠ key e k r := by sorry

omit [Fintype S] in
theorem cell_eq (hl : Level k row) (hr : r ∈ row) {j : Fin d} (hj : j ∈ r.1.I) :
    cell k r.1.I = window k j := by sorry

theorem unpayload (k : ℕ) (j : Fin d) :
    Prod.map BitVec.toNat BitVec.toNat (payload d (window k j)) = window k j := by sorry

omit [Fintype S] in
theorem payload_eq (hl : Level k row) (hr : r ∈ row) (ht : t ∈ row)
    (h : payload d (cell k r.1.I) = payload d (cell k t.1.I)) : r.1.I = t.1.I := by sorry

omit [Fintype S] in
theorem mask_eq (hl : Level k row) (hr : r ∈ row) (ht : t ∈ row)
    (hi : r.1.I = t.1.I) : r.2 = t.2 := by sorry

omit [Fintype S] in
theorem key_injective (e : Fin n ≃ S) (hl : Level k row) (hs : Static row)
    (hr : r ∈ row) (ht : t ∈ row) (he : key e k r = key e k t) : r = t := by sorry

def Hit (e : Fin n ≃ S) (x : Fin n → Fin d) (i : Fin n) (r : Item S d) : Prop :=
  e i ∈ r.1.sites ∧ x i ∈ r.1.I

variable (e : Fin n ≃ S) (x : Fin n → Fin d) (i : Fin n)
theorem encode_live (hl : Level k row) (hs : Static row) (hr : r ∈ row) (hi : Hit e x i r) :
    (encode e row k x i).1 = key e k r := by sorry

theorem encode_idle (hl : Level k row) (hh : ¬∃ r ∈ row, Hit e x i r) :
    (encode e row k x i).1 = idle d i := by sorry

theorem encode_iff (hl : Level k row) (hs : Static row) (hr : r ∈ row) :
    (encode e row k x i).1 = key e k r ↔ Hit e x i r := by sorry

theorem encode_key_iff (j : Fin n) (hl : Level k row) (hs : Static row) :
    (encode e row k x i).1 = (encode e row k x j).1 ↔
      i = j ∨ ∃ r ∈ row, Hit e x i r ∧ Hit e x j r := by sorry

theorem encode_side (k : ℕ) (row : Layer S d) :
    (encode e row k x i).2 = side row (e i) := by sorry

theorem encode_false_iff (hl : Level k row) (hs : Static row) (hr : r ∈ row) :
    (encode e row k x i).1 = key e k r ∧ (encode e row k x i).2 = false ↔
      e i ∈ r.1.A ∧ x i ∈ r.1.I := by sorry

theorem encode_true_iff (hl : Level k row) (hs : Static row) (hr : r ∈ row) :
    (encode e row k x i).1 = key e k r ∧ (encode e row k x i).2 = true ↔
      e i ∈ r.1.B ∧ x i ∈ r.1.I := by sorry

end FourierSchur.QueryKey

end
end

-- Query Segments Child
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Monotonicity of a local width ceiling under arbitrary site restriction -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsWidth
open Finset WordCasimir TransportBlocks BlockWidth SiteWidth

variable {k d w : ℕ} {B C : Finset (Fin k)}

def forget (h : B ⊆ C) (x : Outside B d) : Outside C d :=
  fun i => x ⟨i.val,mem_compl.mpr fun h' => mem_compl.mp i.property (h h')⟩

theorem restrict_twice (h : B ⊆ C) (x : Outside B d) (f : Fin B.card → Fin d → ℂ) :
    restricted B x f = restricted C (forget h x)
      (fun i => restricted B x f (C.orderIsoOfFin rfl i).val) := by sorry

def includeIn (h : B ⊆ C) (i : Fin B.card) : Fin C.card :=
  (C.orderIsoOfFin rfl).symm ⟨(B.orderIsoOfFin rfl i).val,h (B.orderIsoOfFin rfl i).property⟩

theorem included (h : B ⊆ C) (i : Fin B.card) :
    (C.orderIsoOfFin rfl (includeIn h i)).val = (B.orderIsoOfFin rfl i).val := by sorry

theorem child (h : B ⊆ C) {v : V k d} (hv : Bound C w v) : Bound B w v := by sorry

theorem descent (h : B ⊆ C) : localSpace C d w ≤ localSpace B d w := by sorry

end FourierSchur.QuerySegmentsWidth

end
end

-- Rect Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. The controlled middle stage, including variable cuts -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RectMiddle
open Tableaux RectRegisters RectSpec RectShift Model NandCompiler
open HodgeCode (ordered reg)
open HodgeData (Config)
open SchurFront (variableWord zeroWord)
open BitCircuit (code width)
variable {N d v K : ℕ} {δ : ℝ}

theorem ordered_rows {k : ℕ} {r : Shape k} (T : SYT r) (hd : height r ≤ d)
    (hv : Tableaux.width r ≤ v) : ordered (cols T hv) (rows T hd) := by sorry

def cfg (i : Item N d v) : Config N d v where
  k := i.l.val
  n := i.n
  hk := Nat.le_of_lt_succ i.l.isLt
  hn := by have := i.size; omega
  size := i.size
  m := i.ms
  u := i.us
  a := i.a
  b := i.b
  hm := fun _ _ h => i.L.cm h
  hu := i.L.sm
  ha := ordered_rows i.L.C i.hd i.hv
  hb := by
    intro a b h e
    exact ordered_rows i.L.S i.L.hr i.L.wr (Fin.natAdd _ a) (Fin.natAdd _ b)
      (by simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using h) e
  hf := RectImage.perfect i.L

abbrev Row (N d v : ℕ) := Σ i : Item N d v, Word i.l.val d

def slice (i : Item N d v) (x : Word i.l.val d) (z : Word i.n d) :=
  schur i.L.S i.L.hr (Fin.append x z)

def batch (q : Row N d v) : RectBatch.Batch N d v :=
  RectBatch.single (cfg q.1) (slice q.1 q.2)
    (RectDet.tail_alt q.1.P q.1.hd q.1.hv q.1.L q.2)

def spectator (hd : 2 ≤ d) (q : Row N d v) :=
  join q.1.copyQ (variableWord hd q.1.l q.2)

def full (hd : 2 ≤ d) (i : Item N d v) :=
  front i.tag (basis hd i.last ⟨i.L.R,i.top,i.L.S⟩)

def left (hd : 2 ≤ d) (i : Item N d v) :=
  ∑ x, ∑ z, slice i x z • ket (code (RectCut.after hd ⟨i,x,z⟩))

abbrev Pair (N d v : ℕ) := Σ i : Item N d v, Word i.l.val d × Word i.l.val d

def split (hd : 2 ≤ d) (q : Pair N d v) : RectCut.Cut N d v :=
  ((⟨q.1.copyQ⟩,q.1.l,zeroWord hd q.1.l q.2.1),q.1.metaData,q.1.l,zeroWord hd q.1.l q.2.2)

def right (hd : 2 ≤ d) (i : Item N d v) :=
  ∑ x, ∑ y, RectImage.stage i.L x y • ket (code (split hd ⟨i,x,y⟩))

def lower (hd : 2 ≤ d) (i : Item N d v) :=
  front i.tag (∑ x, ∑ y, RectTrace.W1 i.P i.L.C i.hd x y •
    ket (join (variableWord hd i.l x) (variableWord hd i.l y)))

theorem front_sum {s t : ℕ} (b : Bits t) {α : Type} [Fintype α] (u : α → Space s) :
    front b (∑ i, u i) = ∑ i, front b (u i) := by sorry

theorem front_smul {s t : ℕ} (b : Bits t) (c : ℂ) (u : Space s) :
    front b (c • u) = c • front b u := by sorry

theorem split_code (hd : 2 ≤ d) (i : Item N d v) (x y : Word i.l.val d) :
    code (split hd ⟨i,x,y⟩) = join (join i.copyQ (variableWord hd i.l x))
      (join (code i.metaData) (variableWord hd i.l y)) := by sorry

theorem congr_move {X : Type} {a b : ℕ} {x x' : X → Space a} {y y' : X → Space b}
    {B : ℝ} (h : Move x y B δ) (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i) :
    Move x' y' B δ := by sorry

theorem row_start (hd : 2 ≤ d) (q : Row N d v) :
    RectBatch.start hd (batch q) = ∑ z, slice q.1 q.2 z •
      ket (join (code q.1.metaData) (variableWord hd q.1.short z)) := by sorry

theorem row_finish (hd : 2 ≤ d) (q : Row N d v) :
    RectBatch.finish hd (batch q) = ∑ y, RectImage.stage q.1.L q.2 y •
      ket (join (code q.1.metaData) (variableWord hd q.1.l y)) := by sorry

theorem middle (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    Move (left (N:=N) (v:=v) hd) (right hd) K δ := by sorry

def firstBill (N d v : ℕ) :=
  192*(RectSlide.splitBill N d + (2+RectSlide.splitBill N d)) +
    3*(BitCircuit.width (RectCut.Start N d v)+BitCircuit.width (RectCut.Cut N d v))

def lastBill (N d v : ℕ) :=
  3*(BitCircuit.width (RectCut.Cut N d v)+BitCircuit.width (RectCut.Final N d v))

theorem top_expansion (hd : 2 ≤ d) (i : Item N d v) :
    full hd i =
      ∑ x, ∑ z, slice i x z • ket (code (RectCut.before hd ⟨i,x,z⟩)) := by sorry

theorem first (hd : 2 ≤ d) :
    Move (full (N:=N) (v:=v) hd) (left hd) (firstBill N d v) 0 := by sorry

theorem last (hd : 2 ≤ d) :
    Move (right (N:=N) (v:=v) hd) (lower hd) (lastBill N d v) 0 := by sorry

theorem implement (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    Move (full (N:=N) (v:=v) hd) (lower hd)
      ((firstBill N d v : ℝ)+K+lastBill N d v) δ := by sorry

end FourierSchur.RectMiddle

end

/-! # Lemma 5.2. Three Fourier-Jordan calls on the rectangular subspace -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWalk
open Tableaux RectRegisters RectShift Model NandCompiler
open RectMiddle (front_sum front_smul)
open HighestWeight (highest)
open SchurFront (variableWord)
variable {N d v K k : ℕ} {r : Shape k} {B δ : ℝ}

theorem unique (hd : height r ≤ d) (T : SYT r) (ht : Refines (highest r hd) T) :
    T = standardize (highest r hd) := by sorry

theorem top_dst (i : Item N d v) :
    image i.last ⟨i.L.R,i.top,i.L.S⟩ = ket i.first := by sorry

def top (i : Item N d v) : Branch N d v :=
  ⟨⟨i.last,i.L.R,i.top,i.L.S⟩,i.L.wr⟩

def initial (i : Item N d v) := ket (join i.tag i.first)

theorem prepare (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (src (N:=N) (v:=v) hd) dst B δ) :
    Move initial (RectMiddle.full (N:=N) (v:=v) hd) B δ := by sorry

abbrev Keys (i : Item N d v) := Word i.l.val d × SSYT i.r d

def amp (i : Item N d v) (a : Keys i) :=
  Canonical.basis ⟨i.r,a.2,i.P⟩ a.1 / (Real.sqrt (Fintype.card (SSYT i.r d)) : ℂ)

def branch (i : Item N d v) (T : SYT i.r) (a : Keys i) : Branch N d v :=
  ⟨⟨i.l,i.r,a.2,T⟩,i.hv⟩

theorem at_src (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) (a : Keys i) :
    src hd (branch i T a) = ∑ y : Word i.l.val d, Canonical.basis ⟨i.r,a.2,T⟩ y •
      ket (variableWord hd i.l y) := by sorry

theorem at_dst (i : Item N d v) (T : SYT i.r) (a : Keys i) :
    dst (branch i T a) = ∑ U : SYT i.r, ((Canonical.vectors i.r a.2).coeff U:ℂ) •
      ket (fj i.l (SchurBasis.μ a.2).val U T) := by sorry

def columns (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) :=
  ∑ x, ∑ y, RectTrace.W1 i.P T i.hd x y • ket (join
    (variableWord hd i.l x) (variableWord hd i.l y))

theorem expand (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) :
    ∑ a : Keys i, amp i a • front (variableWord hd i.l a.1) (src hd (branch i T a)) =
      columns hd i T := by sorry

def projected (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) :=
  ∑ a : Keys i, amp i a • front (variableWord hd i.l a.1) (dst (branch i T a))

theorem project (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (src (N:=N) (v:=v) hd) dst B δ) (T : ∀ i : Item N d v, SYT i.r) :
    Move (fun i => columns hd i (T i)) (fun i => projected hd i (T i)) B δ := by sorry

def key (i : Item N d v) (a : Keys i × SYT i.r) : RectReplace.Key N d v :=
  ⟨i,a.1.1,(SchurBasis.μ a.1.2).val,a.2⟩

def weight (i : Item N d v) (a : Keys i × SYT i.r) :=
  amp i a.1 * ((Canonical.vectors i.r a.1.2).coeff a.2 : ℂ)

theorem replace (hd : 2 ≤ d)
    (h : Reach (RectReplace.source (N:=N) (v:=v) hd) (RectReplace.target hd) K) :
    Move (fun i : Item N d v => front i.tag (projected hd i i.L.C))
      (fun i => projected hd i i.Q) K 0 := by sorry

theorem change_column (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (src (N:=N) (v:=v) hd) dst B δ)
    (r : Reach (RectReplace.source (N:=N) (v:=v) hd) (RectReplace.target hd) K) :
    Move (RectMiddle.lower (N:=N) (v:=v) hd) (fun i => i.final hd)
      (B+K+B) (δ+δ) := by sorry

end FourierSchur.RectWalk

end

/-! # Lemma 5.2. Cost of the physical register conversions -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RectBudget
open RectSlide RectMiddle RectCut BitCircuit
open Tableaux (Word)
variable {N d v : ℕ}

theorem raw (n : ℕ) : width (FisherParallel.Raw n) = n := by sorry

theorem registers (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    width (Start N d v) + 2*width (Cut N d v) + width (Final N d v) ≤
      60*N*(Nat.clog 2 (N+1)+1) := by sorry

theorem barrel (hN : 2 ≤ N) (hd : d ≤ N) :
    splitBill N d ≤ 40*N*(Nat.clog 2 (N+1)+1)^2 := by sorry

theorem cut (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    firstBill N d v + lastBill N d v ≤ 20000*N*(Nat.clog 2 (N+1)+1)^3 := by sorry

def static (N d v : ℕ) : ℕ :=
  if d = 1 then RectOne.budget N else
  RectCreate.fee N d v + (firstBill N d v + lastBill N d v) + RectReplace.budget N

theorem static_bound : ∃ C : ℕ, ∀ N d v : ℕ, N = d*v → 1 ≤ d → 1 ≤ v →
    static N d v ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by sorry

end FourierSchur.RectBudget

end

/-! # Lemma 5.2. Canonical endpoint registers, including the empty shape -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.RectEncoder
open Tableaux RectRegisters Model NandCompiler RectShift
variable {N d v t : ℕ} {g g' δ δ' : ℝ}

abbrev Label (N d v : ℕ) :=
  {q : GateBounds.Pairs N // height q.2.1 ≤ d ∧ width q.2.1 ≤ v}

def input (q : Label N d v) : Bits (W N) := (FourierCode.code N).output q.val

def output (hd : 1 ≤ d) (q : Label N d v) : Space (A N d + A N d) :=
  ∑ x, ∑ y, RectTrace.W1 q.val.2.2.1 q.val.2.2.2 q.property.1 x y •
    ket (join (RectOne.variableWord hd q.val.1 x) (RectOne.variableWord hd q.val.1 y))

theorem injective : Function.Injective (input (N:=N) (d:=d) (v:=v)) := by sorry

theorem complete (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v) (q : Label N d v) :
    ∃ i : Item N d v, i.input = input q ∧ RectOne.final hd i = output hd q := by sorry

theorem restrict (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (h : Move (fun i : Item N d v => ket i.input) (RectOne.final hd) g δ) :
    Move (fun q : Label N d v => ket (input q)) (output hd) g δ := by sorry

theorem masks (hd : 1 ≤ d)
    (h : Move (fun q : Label N d v => ket (input q)) (output hd) g δ) (hδ : 0 ≤ δ)
    {X : Type} (e : X → Label N d v) (mask : X → Bits t) :
    Move (fun i => ket (join (mask i) (input (e i))))
      (fun i => front (mask i) (output hd (e i))) g δ := by sorry

theorem weaken {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : Move x y g δ) (hg : g ≤ g') (hδ : δ ≤ δ') : Move x y g' δ' := by sorry

end FourierSchur.RectEncoder

end

/-! # Lemma 5.2. Joining the three Fourier calls, complement, and exact reversible wiring -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.RectEncoder
open Model NandCompiler RectRegisters RectShift
open SchurFront (wiringBudget)
open GateBounds (narrow)
variable {N d v K : ℕ} {δ g : ℝ}

theorem join_three (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10)
    (f : (narrow Main.data N v).has g δ)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    Move (fun i : Item N d v => ket i.input) (fun i => i.final hd)
      (3*g + ↑(RectBudget.static N d v + (3*wiringBudget N d δ+K))) (7*δ) := by sorry

theorem one (he : N = 1*v) (hv : 1 ≤ v) (hδ : 0 ≤ δ)
    (f : (narrow Main.data N v).has g (δ/8)) (K : ℕ) :
    Move (fun i : Label N 1 v => ket (input i)) (output (by decide : 1 ≤ 1))
      (3*g + ↑(RectBudget.static N 1 v + K)) δ := by sorry

end FourierSchur.RectEncoder

end
end

-- Exterior Power Wire Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The layout of one exterior group for I.1. The r² sites are ordered first
by copy and then by position. The set-1 word and its set-0 mate give the
reference orientation of the signed complement. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec HodgeData HodgeCode
variable {r : ℕ}

def copies (r : ℕ) : Word (r*r) r := fun p => p.divNat
def index (r : ℕ) : Word (r*r) r := fun p => p.modNat
def low (r : ℕ) : Word (r*r) (r+r) := fun p => Fin.castAdd r (index r p)
def high (r : ℕ) : Word (r*r) (r+r) := fun p => Fin.natAdd r (index r p)

theorem sorted (r : ℕ) : Monotone (copies r) := by sorry

theorem slots (r : ℕ) : ordered (copies r) (index r) := by sorry

theorem low_ordered (r : ℕ) : ordered (copies r) (low r) := by sorry

theorem high_ordered (r : ℕ) : ordered (copies r) (high r) := by sorry

theorem fill (r : ℕ) : RectHodge.fills (copies r) (copies r) (low r) (high r) := by sorry

abbrev capacity (r : ℕ) := r*r + r*r

def frame (r : ℕ) : Config (capacity r) (r+r) r where
  k := r*r
  n := r*r
  hk := Nat.le_add_right _ _
  hn := Nat.le_add_right _ _
  size := rfl
  m := copies r
  u := copies r
  a := low r
  b := high r
  hm := sorted r
  hu := sorted r
  ha := low_ordered r
  hb := high_ordered r
  hf := fill r

theorem capacity_eq (r : ℕ) : capacity r = (r+r)*r := by sorry

theorem capacity_ge (hr : 0 < r) : 2 ≤ capacity r := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Insert Iso
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The insertion construction preserves every isometry whose support
satisfies the required lower interlacing inequality. -/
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

theorem V_of_A_iso (ht : 1 < t) (k r d : ℕ) (A : Family r d)
    (hs : ∀ m ≤ k, ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (hi : ∀ m ≤ k, (A m)ᴴ * A m = 1) :
    (V_of_A k r d A)ᴴ * V_of_A k r d A = 1 := by sorry

end FourierSchur.CutInsert

end
end

-- Append Route Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable sorting implements the original insertion clock

The zero keys are the retained positions followed by the unused padding.
Consequently inverse routing a compact register puts each retained step at
its original time. The two cases also identify the reverse sort keys from
the output, with no need for a copy of the untransformed tableau.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AppendRoute
open Finset HeckeEncoding HeckeSplit CutRatioDelete CutInsert
variable {k m r c d M : ℕ}

theorem stable_slot (lo : Reg M) (e : Fin m → Fin M) (he : StrictMono e)
    (hz : ∀ j, lo (e j) = 0)
    (hfront : ∀ j i, i < e j → lo i = 0 → i ∈ Set.range e) (j : Fin m) :
    ((Tuple.sort lo).symm (e j)).val = j.val := by sorry

def put (hi lo : Reg M) : Reg M :=
  fun i => if 0 < lo i then lo i else hi ((Tuple.sort lo).symm i)

def bottom (u : Digit M) (v : Reg M) : Reg M :=
  fun i => if u < v i then v i else 0

def middle (u : Digit M) (v : Reg M) : Reg M :=
  fun i => if u < v i then 0 else v i

def recover (u : Digit M) (v : Reg M) : Reg M :=
  middle u v ∘ Tuple.sort (bottom u v)

def Aligned (u : Digit M) (hi lo v : Reg M) : Prop :=
  ∀ i, (lo i = 0 ∧ v i ≤ u ∧ v i = hi ((Tuple.sort lo).symm i)) ∨
    (u < lo i ∧ v i = lo i ∧ hi ((Tuple.sort lo).symm i) = 0)

variable {u : Digit M} {hi lo v : Reg M}

theorem Aligned.put_eq (h : Aligned u hi lo v) : put hi lo = v := by sorry

theorem Aligned.bottom_eq (h : Aligned u hi lo v) : bottom u v = lo := by sorry

theorem Aligned.recover_eq (h : Aligned u hi lo v) : recover u v = hi := by sorry

structure Entry (M r d c : ℕ) where
  k : ℕ
  m : ℕ
  hk : k ≤ M
  p : Labels k (r+c)
  a : Labels m (r+d)
  y : Residual k r c
  z : Residual m r d
  h : Recorded p y a z

def encoded (M : ℕ) (W : Fin k → ℕ) : Reg M :=
  fun i => if h : i.val < k then digit M (W ⟨i.val,h⟩ + 1) else 0

theorem encoded_at (W : Fin k → ℕ) (hW : ∀ i, W i < 2*M) (hk : k ≤ M) (i : Fin k) :
    (encoded M W (Fin.castLE hk i)).val = W i + 1 := by sorry

theorem aligned_of_upper {u : ℕ} {p : Labels k c} {a : Labels m u}
    {e : Bool → Fin m → Fin k} (he : Upper p a e) (hk : k ≤ M) (hd : u ≤ c)
    (hc : c ≤ 2*M) (b : Bool) {W : Fin k → ℕ} {Z : Fin m → ℕ}
    (hW : ∀ i, W i < 2*M) (hZ : ∀ i, Z i < u)
    (hz : ∀ i, W (e b i) = Z i) (hl : ∀ i, u ≤ row p b i → W i = row p b i) :
    Aligned (digit M u) (encoded M Z) (sparse M u p b) (encoded M W) := by sorry

theorem aligned {p : Labels k (r+c)} {a : Labels m (r+d)}
    {y : Residual k r c} {z : Residual m r d} (h : Recorded p y a z)
    (hk : k ≤ M) (hd : d ≤ c) (hc : r+c ≤ 2*M) (b : Bool) :
    Aligned (digit M (r+d)) (stream M z b) (sparse M (r+d) p b) (stream M y b) := by sorry

def path (M : ℕ) (p : Labels k c) (b : Bool) : Reg M :=
  encoded M (row p b)

def paths (M : ℕ) (p : Labels k c) : Reg M × Reg M := (path M p false,path M p true)

theorem aligned_rows {u : ℕ} {p : Labels k c} {a : Labels m u}
    {e : Bool → Fin m → Fin k} (he : Upper p a e) (hk : k ≤ M) (hd : u ≤ c)
    (hc : c ≤ 2*M) (b : Bool) :
    Aligned (digit M u) (path M a b) (sparse M u p b) (path M p b) := by sorry

end FourierSchur.AppendRoute

end

/-! # Algorithm 5.2. Clean insertion of the lower rows

The same circuit acts on all valid branches of both tableaux, with
variable numbers of retained steps. Stable routing uses the sparse lower
rows as keys. The backward circuit recomputes these keys by thresholding
the merged stream and sorts the remaining upper records back into time
order. The reversible compiler then clears all temporary registers.
-/
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.AppendRoute
open BitCircuit RoutingCircuit NandCompiler
open LinearOccupationSort (front back)
variable {X A : Type} [Encoding A] {r d c M : ℕ}

theorem branch_gate {x : X → A} {v a b : X → Digit M} (u : Digit M)
    (hv : From x v 0) (ha : From x a 2) (hb : From x b 2) :
    From x (fun i => if u < v i then a i else b i) (branch M) := by sorry

theorem put_gate (hM : 0 < M) (hi lo : X → Reg M) :
    From (fun i => (hi i,lo i)) (fun i => put (hi i) (lo i)) (charge M) := by sorry

theorem bottom_gate (u : Digit M) (v : X → Reg M) :
    From v (fun i => bottom u (v i)) (M*branch M) := by sorry

theorem middle_gate (u : Digit M) (v : X → Reg M) :
    From v (fun i => middle u (v i)) (M*branch M) := by sorry

theorem recover_gate (hM : 0 < M) (u : Digit M) (v : X → Reg M) :
    From v (fun i => recover u (v i)) (charge M) := by sorry

variable {hi lo v : X → Reg M} {u : Digit M}

theorem forward (hM : 0 < M) (h : ∀ i, Aligned u (hi i) (lo i) (v i)) :
    From (fun i => (hi i,lo i)) v (charge M) := by sorry

theorem backward_hi (hM : 0 < M) (h : ∀ i, Aligned u (hi i) (lo i) (v i)) :
    From v hi (charge M) := by sorry

theorem backward_lo (hM : 0 < M) (h : ∀ i, Aligned u (hi i) (lo i) (v i)) :
    From v lo (charge M) := by sorry

theorem reach_pair (hM : 0 < M) {hi lo v : X → Reg M × Reg M}
    (h : ∀ i, Aligned u (hi i).1 (lo i).1 (v i).1)
    (g : ∀ i, Aligned u (hi i).2 (lo i).2 (v i).2) :
    Reach (fun i => ket (code (hi i,lo i))) (fun i => ket (code (v i))) (fee M) := by sorry

theorem reach (hM : 0 < M) (hd : d ≤ c) (hc : r+c ≤ 2*M) :
    Reach (fun i : Entry M r d c => ket (code (residual M i.z,lower M (r+d) i.p)))
      (fun i => ket (code (residual M i.y))) (fee M) := by sorry

open HeckeEncoding
open CutInsert (Upper)

structure Split (M u c : ℕ) where
  k : ℕ
  m : ℕ
  hk : k ≤ M
  p : Labels k c
  a : Labels m u
  e : Bool → Fin m → Fin k
  h : Upper p a e

theorem split_rows {a : ℕ} (hM : 0 < M) (ha : a ≤ c) (hc : c ≤ 2*M) :
    Reach (fun i : Split M a c => ket (code (paths M i.p)))
      (fun i => ket (code (paths M i.a,lower M a i.p))) (fee M) := by sorry

theorem split_entry (hM : 0 < M) (hd : d ≤ c) (hc : r+c ≤ 2*M) :
    Reach (fun i : Entry M r d c => ket (code (paths M i.p)))
      (fun i => ket (code (paths M i.a,lower M (r+d) i.p))) (fee M) := by sorry

end FourierSchur.AppendRoute

end
end

-- Cut Law Layers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Iterating deletion, splitting and reinsertion on the coherent length register -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeFactor (U)
open AlphabetMask (low)
open CutInsert (Family V V_of_A)
variable {k r d Δ M : ℕ} {t : ℝ}

/-- Append h lower rows to a split leaving d residual upper rows.
Each step removes its own bottom row, preserves both position sets and
inserts at exactly those positions. -/
def append (t : ℝ) (r d : ℕ) : (h : ℕ) → Family r (d+h)
  | 0 => fun k => U (low r d) k t
  | h+1 => fun k => V_of_A k r (d+h) (append t r d h)

theorem append_step (t : ℝ) (r d h k : ℕ) :
    append t r d (h+1) k = V_of_A k r (d+h) (append t r d h) := by sorry

theorem append_entry {h m : ℕ}
    {p : HeckeEncoding.Labels k (r+(d+h)+1)} {y : HeckeSplit.Residual k r (d+h+1)}
    {a : HeckeEncoding.Labels m (r+(d+h))} {z : HeckeSplit.Residual m r (d+h)}
    (hins : CutRatioDelete.Inserts p y a z) :
    append t r d (h+1) k y p = append t r d h m z a := by sorry

/-- A uniform estimate for each new row, across every input length. -/
def Uniform (t : ℝ) (r Δ M : ℕ) : Prop :=
  ∀ d k, 2*Δ ≤ d → r+d ≤ 2*M → k ≤ M →
    ‖act (U (low r (d+1)) k t) - act (V k r d t)‖ ≤ (cost M:ℝ) * scale t Δ

set_option maxHeartbeats 800000 in
theorem iterate_bound (hs : Uniform t r Δ M) (hd : 2*Δ ≤ d) (h : ℕ)
    (hh : r+(d+h) ≤ 2*M) (hk : k ≤ M) :
    ‖act (U (low r (d+h)) k t) - act (append t r d h k)‖ ≤
      (h:ℝ) * ((cost M:ℝ) * scale t Δ) := by sorry

def full (M w r d h : ℕ) (t : ℝ) :=
  act (boundedInput M w (r:=r) (d:=d+h) (fun k => U (low r (d+h)) k t))

def inserted (M w r d h : ℕ) (t : ℝ) :=
  act (boundedInput M w (append t r d h))

theorem inserted_error (ht : 1 < t) (hs : Uniform t r Δ M) (hd : 2*Δ ≤ d)
    (h : ℕ) (hh : r+(d+h) ≤ 2*M) (w : ℕ) :
    ‖full M w r d h t - inserted M w r d h t‖ ≤
      (2*(M:ℝ)) * ((cost M:ℝ) * scale t Δ) := by sorry

theorem component_bound (ht : 1 < t) (hΔ : 1 ≤ Δ)
    (hu : 8*Δ ≤ r + 2*Δ) (M w : ℕ) :
    ‖CutWidth.component (low r (2*Δ)) M w t‖ ≤ ((M:ℝ)+1) * scale t Δ := by sorry

def polynomial (M : ℕ) : ℕ := 2*M*cost M + M + 1

theorem combine (ht : 1 < t) (hs : Uniform t r Δ M) (hΔ : 1 ≤ Δ)
    (hu : 8*Δ ≤ r+2*Δ) (h : ℕ) (hh : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    ‖full M w r (2*Δ) h t - inserted M w r (2*Δ) h t‖ +
      ‖CutWidth.component (low r (2*Δ)) M w t‖ ≤
      (polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) := by sorry

end FourierSchur.CutLaw

end
end

-- Init Array
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Computing the live digit bounds and stripping the workspace -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitArray
open Model BitCircuit RoutingCircuit NandCompiler InitLayout InitPacking InitUniform
open RoutingRecord (Word)
open GateBounds (bits)
open SchurFront (from_const from_congr)

variable {M d b : ℕ} {X A : Type} [Encoding A] {u : X → A}

def lineCost (M d : ℕ) := 4*bits (M+1)+20+3*w d

theorem set_bound {k : X → Fin (M+1)} (hk : From u k 0) (d : ℕ) (i : Fin M)
    {y : X → Word (w d)} (hy : From u y 2) (b : ℕ) :
    From u (fun x => row (m b) (boundDigit d (k x) i) (y x)) (lineCost M d) := by sorry

abbrev Carrier (M d b : ℕ) := Data M × Digits M d b
abbrev Values (M d : ℕ) := Data M × (Fin M → Word (w d))

def first (d b : ℕ) (z : Index M) : Carrier M d b := (data z,start d b z.1)
def last (b : ℕ) (z : Sample M d) : Carrier M d b := (data z.1,dest b z.1.1 z.2)
def digits (z : Sample M d) : Values M d := (data z.1,value z.1.1 z.2)

theorem batch {k : X → Fin (M+1)} (hk : From u k 0) (d b : ℕ)
    {y : X → Fin M → Word (w d)} (hy : From u y 2) :
    From u (fun x i => row (m b) (boundDigit d (k x) i) (y x i)) (M*lineCost M d) := by sorry

theorem attach {L R : Type} [Encoding L] [Encoding R] {x : X → L} {y : X → R} {s : ℕ}
    (hx : From u x 0) (hy : From u y s) : From u (fun z => (x z,y z)) s := by sorry

theorem enter (M d b : ℕ) :
    From (@data M) (first d b) (M * lineCost M d) := by sorry

theorem exit (M d b : ℕ) :
    From (last (M:=M) (d:=d) b) digits 0 := by sorry

theorem restore (M d b : ℕ) :
    From (@digits M d) (last b) (M * lineCost M d) := by sorry

def cost (M d b : ℕ) :=
  192*(M*lineCost M d) + 3*(width (Carrier M d b)+width (Values M d))

theorem prepare (M d b : ℕ) :
    Reach (fun z : Index M => ket (code (data z)))
      (fun z => ket (join (code (data z)) (code (start d b z.1))))
      (cost M d b) := by sorry

theorem unroll (M d b : ℕ) :
    Reach (fun z : Sample M d => ket (join (code (data z.1)) (code (dest b z.1.1 z.2))))
      (fun z => ket (code (digits z))) (cost M d b) := by sorry

end FourierSchur.InitArray

end
end

-- Init Flatten
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.3. Removing both auxiliary alphabets

The length, flag and collision witness are retained exactly. All inactive
word coordinates become zero, including in the collision branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.InitFlatten
open Model NandCompiler BitCircuit RoutingCircuit SchurFront
open Tableaux (Word)
open FisherParallel (Raw)
open GateBounds (bits)
open InitPacking (Out)
variable {M d : ℕ}

abbrev Output (M d : ℕ) :=
  Fin (M+1) × Word M d × Word M d × Bool × CosetRoute.V M

def words (hd : 2 ≤ d) (i : Fin (M+1)) :
    InitFlag.Register i.val d → Word M d × Word M d × Bool × CosetRoute.V M
  | .inl (y,x) => (zeroWord hd i y,zeroWord hd i x,false,fun _ => 0)
  | .inr (g,y,x) => (zeroWord hd i y,zeroWord hd i x,true,
      CosetCode.images (CosetPad.perm (Nat.le_of_lt_succ i.isLt) g))

def frame (hd : 2 ≤ d) (z : Out M d) : Output M d := (z.1,words hd z.1 z.2)

def firstWord (z : Out M d) : VarWord M d :=
  ⟨z.1,z.2.elim Prod.fst (fun t => t.2.1)⟩

def secondWord (z : Out M d) : VarWord M d :=
  ⟨z.1,z.2.elim Prod.snd (fun t => t.2.2)⟩

abbrev Fields (M d : ℕ) := Fin M → Raw (bits d)
abbrev Pack (M d : ℕ) := Fin (M+1) × Fields M d × Fields M d × Bool × CosetRoute.V M

def expand (z : Out M d) : Pack M (d+M) :=
  (z.1,(tailRow (firstWord z)).2,(tailRow (secondWord z)).2,(InitPacking.frame z).2.2.2)

def compact (hd : 2 ≤ d) (z : Out M d) : Pack M d :=
  (z.1,(zerosRow hd (firstWord z)).2,(zerosRow hd (secondWord z)).2,(InitPacking.frame z).2.2.2)

theorem expand_code (z : Out M d) :
    code (expand z) = code (InitPacking.frame z) := by sorry

theorem compact_code (hd : 2 ≤ d) (z : Out M d) :
    code (compact hd z) = code (frame hd z) := by sorry

def cost (M d : ℕ) := M*recordCost M (bits d) + M*recordCost M (bits d)

theorem forward (M d : ℕ) (hd : 2 ≤ d) :
    From (@expand M d) (compact hd) (cost M d) := by sorry

theorem backward (M d : ℕ) (hd : 2 ≤ d) :
    From (@compact M d hd) expand (cost M (d+M)) := by sorry

theorem frame_injective (hd : 2 ≤ d) : Function.Injective (@frame M d hd) := by sorry

def encoding (M d : ℕ) (hd : 2 ≤ d) :
    Out M d ↪ Bits (width (Fin (M+1) × Word M d × Word M d × Bool × CosetRoute.V M)) :=
  ⟨fun z => code (frame hd z),fun _ _ e => frame_injective hd (Encoding.inj e)⟩

theorem pack_width (M d : ℕ) :
    width (Pack M d) = bits (M+1)+(M*bits d+(M*bits d+(1+CosetCode.m M))) := by sorry

def budget (M d : ℕ) :=
  192*(cost M d + cost M (d+M)) + 3*(width (Pack M (d+M)) + width (Pack M d))

theorem convert (M d : ℕ) (_hm : 2 ≤ M) (hd : 2 ≤ d) :
    Reach (fun z => ket (InitPacking.enc M d z))
      (fun z => ket (encoding M d hd z)) (budget M d) := by sorry

theorem bounded (M d : ℕ) (hm : 2 ≤ M) (hd : 2 ≤ d) :
    budget M d ≤ 1000000*M*(Nat.clog 2 (d+M)+1) := by sorry

end FourierSchur.InitFlatten

end
end

-- Init Promise
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.3. Common coefficients at every alphabet on the Fourier support -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitPromise
open Tableaux Matrix InitLayout HeckePermutation
open InitCoherent (Inputs Length)
open HeckeEncoding (Labels)
open GateBounds (qft)
open YoungForm (young)

variable {M k d r v j B : ℕ} {L : ℝ}

def support (r v : ℕ) (x : Input M) : Prop :=
  ∀ l : GateBounds.Pairs M, (r < height l.2.1 ∨ v < width l.2.1) → qft young x.val l = 0

def restrict (M r : ℕ) : Matrix (Inputs M r) (Index M) ℂ :=
  blockDiagonal' fun i : Length M => Q i.val r

def coeff (r : ℕ) (x : Input M) := restrict M r *ᵥ x.val

theorem rows (M r : ℕ) : restrict M r * (restrict M r)ᴴ = 1 := by sorry

theorem value (x : Input M) (l : Inputs M r) :
    coeff r x l = qft young x.val ⟨l.1,includeLabel l.2⟩ := by sorry

theorem narrow {x : Input M} (h : support r v x) (l : Inputs M r)
    (hw : v < width l.2.1.val) : coeff r x l = 0 := by sorry

theorem recover {x : Input M} (h : support r v x) :
    (restrict M r)ᴴ *ᵥ coeff r x = x.val := by sorry

theorem norm {x : Input M} (h : support r v x) :
    ‖WithLp.toLp 2 (coeff r x)‖ = 1 := by sorry

theorem common (k : ℕ) (hd : r ≤ d) :
    V k d * (Q k r)ᴴ = InitHalving.block hd 1 := by sorry

def clean (M : ℕ) (hd : r ≤ d) : Matrix (InitPacking.Out M d) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => InitFlag.clean (InitHalving.block (k:=i.val) hd 1)

theorem coefficients {x : Input M} (h : support r v x) (hd : r ≤ d) :
    InitCoherent.target M d *ᵥ x.val = clean M hd *ᵥ coeff r x := by sorry

theorem halving {x : Input M} (h : support r v x) (hb : 1 ≤ B) (hj : 0 < j)
    (hr : r + Encoding.up r B ≤ j) (hl : 0 < L) :
    let hd : r ≤ j := by omega
    let D := InitCoherent.nextStage M hd -
      InitCoherent.halve M hd (InitDecay.parameter B j L)
    ‖WithLp.toLp 2 (D *ᵥ coeff r x)‖^2 ≤ 2 * (M * Real.exp (-2*Real.pi*L^2)) := by sorry

end FourierSchur.InitPromise

end
end

-- Init Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. The image list, flag and two physical letter registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitScatter
open Model NandCompiler BitCircuit RoutingCircuit InitLayout InitPacking
open Tableaux (Word Perm)

variable {M d : ℕ}

def live (q : Sample M d) : Perm M × Word M (d+M) :=
  (CosetPad.perm (Nat.le_of_lt_succ q.1.1.isLt) q.1.2,(padded q).2)

theorem payload_eq (q : Sample M d) :
    InitRoute.payload (live q).1 (live q).2 = (frame (addr q)).2 := by sorry

def finish (q : Sample M d) : Output M d := frame (addr q)

theorem forward (hm : 2 ≤ M) (hd : 2 ≤ d) :
    From (@padded M d) finish (InitRoute.budget M (d+M)) := by sorry

theorem backward (hm : 2 ≤ M) (hd : 2 ≤ d) :
    From (@finish M d) padded (InitRoute.budget M (d+M)) := by sorry

def cost (M d : ℕ) := 192 * (InitRoute.budget M (d+M) + InitRoute.budget M (d+M)) +
  3*(width (Wide M d) + width (Output M d))

theorem scatter (hm : 2 ≤ M) (hd : 2 ≤ d) :
    Reach (fun q : Sample M d => ket (code (padded q)))
      (fun q => ket (code (frame (addr q)))) (cost M d) := by sorry

end FourierSchur.InitScatter

end
end

-- Interaction Layer Width Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The mask tests are shift, parity and end-of-word comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset PrefixCoordinates QueryRotation QueryCapacity DyadicPrefix
open InteractionLayerLedger.Comb (Dyadic)
variable {k n t : ℕ} {r : Row (Sites k)} (h : Dyadic r t) (hl : r.n ≤ 2^n)

/-- The quotient giving a chunk index before pairing. -/
def ix (t : ℕ) (a : Sites k) := a.2.val / 2^t

def live (t : ℕ) (b : Bool) (a : Sites k) :=
  a.1 = b ∧ (2*(ix t a / 2)+1)*2^t < k

theorem mem_blocks (P : Fin (2^n) → Sites k → ℂ) (j : Fin (2^n)) (a : Sites k) :
    a ∈ blocks P j ↔ P j a ≠ 0 := by sorry

theorem active_iff {m : ℕ} (A : Fin m → Finset (Sites k)) (a : Sites k) :
    active A a ≠ 0 ↔ ∃ i, a ∈ A i := by sorry

theorem nz (p : Prop) [Decidable p] (a : ℂ) :
    (if p then a else 0) ≠ 0 ↔ p ∧ a ≠ 0 := by sorry

include h
theorem live_a (a : Sites k) : (∃ i, a ∈ r.A i) ↔ live t r.b a ∧ ix t a % 2 = 0 := by sorry

theorem live_b (a : Sites k) : (∃ i, a ∈ r.B i) ↔ live t r.b a ∧ ix t a % 2 = 1 := by sorry

theorem live_iff (a : Sites k) : (∃ i, a ∈ r.A i ∪ r.B i) ↔ live t r.b a := by sorry

theorem live_address (a : Sites k) (ha : live t r.b a) :
    (label hl (fun i => r.A i ∪ r.B i) a).val = ix t a / 2 := by sorry

theorem sibling_addresses (j : Fin (2^n)) (a : Sites k) :
    (a ∈ left hl r.A r.B 0 j ↔ live t r.b a ∧ ix t a = 2*j.val) ∧
    (a ∈ right hl r.A r.B 0 j ↔ live t r.b a ∧ ix t a = 2*j.val+1) := by sorry

theorem interval_addresses (l : Fin n) (j : Fin (2^n)) (a : Sites k) :
    (a ∈ left hl r.A r.B l.succ j ↔ live t r.b a ∧ ix t a / 2 / 2^l.val = 2*j.val) ∧
    (a ∈ right hl r.A r.B l.succ j ↔
      live t r.b a ∧ ix t a % 2 = 0 ∧ ix t a / 2 / 2^l.val = 2*j.val+1) := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Tensor Action Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Restriction to active rows of the padded counts -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAction
open Tableaux TensorPad TensorCall Finset
open scoped Classical
variable {l a : ℕ}

def active (ha : 2 ≤ a) (t : T l a) : Word t.val.1.val a :=
  rows ha t.val ∘ Fin.castLE (fits t.val)

theorem count_pad [NeZero a] (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a)
    (i j : Fin a) :
    (tagcount (fits t.val) (active ha t) z).val (Sum.inl (i,j)) =
      #{b : Fin l | (tag ha t).val b = i.castSucc ∧ pad t z b = j} := by sorry

end FourierSchur.TensorAction

end
end

-- Tensor Action Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Gaussian polynomial for an arbitrary joint tensor

For each tagged word the normalizing factor separates into one factorial
per row and one per occupied mode. The substitution rule follows by
expanding a product of sums over letters without assuming row symmetry.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorAction
open Matrix Finset Tableaux ShearGatesFactors ShearEndAction ShearEndUnitary
open scoped Classical
variable {k l a : ℕ}

theorem row_total (hk : k ≤ l) (r z : Word k a) (i : Fin a) :
    ∑ j, (tagcount hk r z).val (Sum.inl (i,j)) = Shears.counts r i := by sorry

def factor (r : Word k a) : ℂ := Real.sqrt (∏ i, (Shears.counts r i).factorial : ℕ)

theorem factor_eq (hk : k ≤ l) (r z : Word k a) :
    factor r = (Real.sqrt (∏ j, (Shears.counts (fun b => (r b,z b)) j).factorial : ℕ) : ℂ) *
      weight hk r z := by sorry

def polynomial (r : Word k a) (f : Word k a → ℂ) (z : Field a) : ℂ :=
  ∑ t : Word k a, (∏ b, z (r b,t b)) * f t

theorem polynomial_action (r : Word k a) (f : Word k a → ℂ)
    (U : Matrix (Fin a) (Fin a) ℂ) (z : Field a) :
    polynomial r (SlotBlocks.tensor k U f) z = polynomial r f (FiniteShears.rows Uᵀ z) := by sorry

theorem occupied_eq (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ) (z : Field a) :
    occupied (cutoff a l) (coefs a l (compress hk r f)) z =
      Shears.vacuum z * polynomial r f z / factor r := by sorry

theorem vacuum_rows {U : Matrix (Fin a) (Fin a) ℂ}
    (hU : U ∈ unitaryGroup (Fin a) ℂ) (z : Field a) :
    Shears.vacuum (FiniteShears.rows Uᵀ z) = Shears.vacuum z := by sorry

theorem occupied_injective {x y : Occupation a l}
    (h : ∀ z, occupied (cutoff a l) (coefs a l x) z =
      occupied (cutoff a l) (coefs a l y) z) : x = y := by sorry

theorem intertwine (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ)
    {U : Matrix (Fin a) (Fin a) ℂ} (hU : U ∈ unitaryGroup (Fin a) ℂ) :
    extended l U (compress hk r f) = compress hk r (SlotBlocks.tensor k U f) := by sorry

theorem operator_apply {R : Type} [Fintype R] {p : ℕ} (hk : k ≤ l)
    (r : Word k a) (f : Word k a → ℂ)
    {U : ShearGatesWords.Block a p → Matrix (Fin a) (Fin a) ℂ}
    (x : ShearEndJoint.State R a p l) (s : R) (h : ShearGatesWords.Block a p)
    (hU : U h ∈ unitaryGroup (Fin a) ℂ) (hx : x s h = compress hk r f) :
    ShearEndJoint.operator U x s h = compress hk r (SlotBlocks.tensor k (U h) f) := by sorry

end FourierSchur.TensorAction

end
end

-- Tensor Shear Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. The externally visible Hamiltonian, tableau, and count registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control NandCompiler BitCircuit
open ShearGatesWords (Block)
open ShearEndWires (controlWidth)
open ShearEndAction (cutoff)
open ShearGatesTensor (Joint)
open ShearEndJoint (State)
open TensorCall (Header header store tag)
open TensorPad (T)
open GridFlagAux (turn)
open ShuffleLift (slot slot_block)
open LinearOccupationParallel (Labels)

variable {a l p m : ℕ} [NeZero l]

abbrev widthOut (l a p : ℕ) :=
  controlWidth a p + (width (Header l) + width (Labels (a*a)))

def encode (v : State (T l a) a p l) : Space (widthOut l a p) :=
  ∑ h : Block a p, ∑ r : T l a, ∑ u : ↥(cutoff a l),
    v r h u • ket (join (code h) (join (code (header r.val)) (code (label u))))

def embed (v : Joint (T l a) m) : Space (width (Header l) + m) :=
  ∑ r : T l a, store r.val (v r)

theorem embed_norm (v : Joint (T l a) m) : ‖embed v‖ = ‖v‖ := by sorry

theorem embed_sub (x y : Joint (T l a) m) : embed (x-y) = embed x - embed y := by sorry

theorem embed_run (c : Circuit m) (v : Joint (T l a) m) :
    run (place (turn (flat (width (Header l)) m)) c) (embed v) =
      embed (ShearGatesDecode.lift c v) := by sorry

end FourierSchur.TensorShear

end
end

-- Tensor Shear Labels Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Static data/auxiliary reindexing and the exact zero
extension and truncation of the two occupation widths. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TensorShear
open LabelConversion LinearOccupationParallel LinearOccupationSort
open ShearEndWires (modes order)
open RoutingCircuit BitCircuit Finset
variable {l a : ℕ}

theorem label_nat (ha : 2 ≤ a) (hl : l ≤ a^2)
    (u : ↥(ShearEndAction.cutoff a l)) (j r : Fin a) :
    (label u (slot j r)).toNat = u.val (Sum.inl (r,j)) := by sorry

theorem label_injective (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Function.Injective (label (a:=a) (l:=l)) := by sorry

theorem bits_le (a : ℕ) : bits (a*a) ≤ bits (modes a) := by sorry

theorem forward (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a) := by sorry

theorem backward (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val)
      (label (a:=a) (l:=l)) (fee a) := by sorry

theorem fee_bound : ∃ C : ℕ, ∀ a, 2 ≤ a → fee a ≤ C*a^2*(Nat.clog 2 (a+1)+1) := by sorry

end FourierSchur.TensorShear

end
end

-- Query Pulse Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The doubled site count and actual generator counts -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.QueryPulseThreshold

open QuerySegmentsFlow QuerySegments QueryPhysical QuerySegmentsBank

variable {k L d r w M t b G R f : ℕ} {A C D h δ : ℝ}

theorem data (hA : 1 ≤ A) (hC : 1 ≤ C) (hL : threshold A C r ≤ L)
    (hD : 1 ≤ D) (hk : (k:ℝ) ≤ D^2) (hd : (d:ℝ) ≤ D) (hw : (w:ℝ) ≤ D)
    (hD' : D ≤ Real.exp (C*L)) (hk' : (k:ℝ) ≤ Real.exp (C*L))
    (h₀ : -1 ≤ h) (h₁ : h ≤ 0) (hs : D*|h| ≤ (L:ℝ)^r) :
    Data (2*k) d w L 2 r (C+1) D (A+1) h ∧
    ((Nat.clog 2 k + 1:ℕ):ℝ) ≤ (L:ℝ)^2 ∧ (3:ℝ) ≤ (L:ℝ)^2 := by sorry

def pulseDegree (A C : ℝ) (r : ℕ) :=
  lengthExponent 2 9 r (A+1) (5*(C+1)+1)

def callBits (L : ℕ) (A C : ℝ) (r : ℕ) :=
  bits L A C (pulseDegree A C r)

def callExponent (A C : ℝ) (r : ℕ) :=
  A + 1 + pulseDegree A C r + 2*C + 6

theorem precision {D : ℕ} (hL : threshold A C r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hd : (d:ℝ) ≤ Real.exp (C*L)) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent A C r * L)) :
    accuracy (callBits L A C r) M d D δ ≤
      Real.exp (-(A+1+lengthExponent 2 9 r (A+1) (5*(C+1)+1))*L) := by sorry

theorem gate_cost (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t) (hf : f ≤ M*L^t) :
    L^lengthExponent 2 9 r (A+1) (5*(C+1)+1) * price M b G R f ≤
      M * L^(pulseDegree A C r + 4*t+12) := by sorry

end FourierSchur.QueryPulseThreshold

end
end

-- Query Segments Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reusing the forward transport at every retained parameter of the phase script -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsFlags
open PrefixCoordinates QueryPhysical QueryPulse Model
open PhaseLogCalls PhaseLogRetained

variable {k d n B : ℕ} {X J : Type} {δ : ℝ}
  (h : J → ℝ) (S : ℝ → Mat k d)

def branch (q : Query) (j : J) := scale (-(h j)) q

def next (q : Query) (v : X → J → U k d) : X → J → U k d :=
  fun x j => op k d (gate S (branch h q j)) (v x j)

def source (q : Query) (v : X → J → U k d) : X → J → U k d :=
  fun x j => start (branch h q j) S (v x j)

/-- The promise is checked on the forward input, also in inverse and
conjugate positions of the chronological script. -/
def Ready (domain : Query → (X → J → U k d) → Prop) :
    List Query → (X → J → U k d) → Prop
  | [], _ => True
  | q::l,v => domain q (source h S q v) ∧ Ready domain l (next h S q v)

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

theorem program (hP : RealEncoding P) (l : List Query)
    (hs : ∀ q ∈ l, ∀ j, S (branch h q j).parameter ∈ unitary (Mat k d))
    {domain : Query → (X → J → U k d) → Prop}
    (hc : ∀ q ∈ l, ∀ v, domain q v →
      TwoWay (fun x => pack P (v x)) (fun x => pack P (fun j =>
        op k d (S (branch h q j).parameter) (v x j))) B δ)
    (v : X → J → U k d) (hr : Ready h S domain l v) :
    TwoWay (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.run S (l.map (scale (-(h j))))) (v x j)))
      (l.length * B) (l.length * δ) := by sorry

end FourierSchur.QuerySegmentsFlags

end
end

-- Interaction Layer Layout Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every unoccupied address in a static bank executes the genuine
zero-time query. Both physical masks are empty, so the two width promises
hold independently of the size of the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical BitCircuit QueryPrecision ElementaryFixed
open NandCompiler (ket zeros join clean_ket expand)
variable {p K j D n m b : ℕ} {X : Type} {x y : X → Space n}

local instance finiteWords (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

def off (p K : ℕ) : Controls p K := (0,false,zeros K,zeros K)

def firstWord (K : ℕ) (hj : 0 < j) : Tableaux.Word (K+K) j := fun _ => ⟨0,hj⟩

theorem zero_bits (K : ℕ) : code (zeros K) = zeros (width (Bits K)) := by sorry

theorem first_code (K : ℕ) (hj : 0 < j) :
    code (firstWord K hj) = zeros (width (Tableaux.Word (K+K) j)) := by sorry

theorem idle_code (p K : ℕ) (hj : 0 < j) :
    code (off p K,firstWord K hj) = zeros (wiresCount p K j) := by sorry

theorem fits_empty (D : ℕ) (v : Words K j) : fits D ∅ v := by sorry

def idleSection (p K : ℕ) (hj : 0 < j) (a : ℂ) : Sections p K j :=
  fun c => if c = off p K then EuclideanSpace.single (firstWord K hj) a else 0

theorem idle_state (p K : ℕ) (hj : 0 < j) (a : ℂ) :
    state (idleSection p K hj a) = a • ket (zeros (wiresCount p K j)) := by sorry

theorem idle_ideal (p K D : ℕ) (hj : 0 < j) (a : ℂ) :
    idealStep p K j D (a • ket (zeros (wiresCount p K j))) (a • ket (zeros (wiresCount p K j))) := by sorry

end FourierSchur.InteractionLayerLayout

end
end

-- Interaction Layer Layout Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A time word, sign and two independent masks on a physical pulse.
The register of reference labels is coherent. The control appearing in
the pre- and post-layouts is the same, including on a zero-amplitude
branch. No measurement of the support or width is used. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical BitCircuit QueryPrecision ElementaryFixed
open RoutingCircuit ShuffleLift
open GridFlagAux (turn)
open NandCompiler (ket join)
variable {p K j D n t B : ℕ} {X J : Type} [Fintype J]
local instance finiteControls (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

def sectionAt (c : Controls p K) (v : Words K j) : Sections p K j :=
  fun a => if a = c then v else 0

theorem section_state (c : Controls p K) (v : Words K j) :
    state (sectionAt c v) = ∑ w, v w • ket (code (c,w)) := by sorry

def act (D : ℕ) (c : Controls p K) (s : ℝ) (v : Words K j) :=
  evolution (interaction j (left c) (right c) c.2.1) D s v

theorem section_ideal (c : Controls p K) (v : Words K j) (s : ℝ)
    (hs : |s| ≤ 1) (hq : quant p s = c.1)
    (hv : fits D (left c) v ∧ fits D (right c) v) :
    idealStep p K j D (state (sectionAt c v)) (state (sectionAt c (act D c s v))) := by sorry

def loaded (τ : J → Bits t) (v : J → EuclideanSpace ℂ (Tableaux.Word n j)) :=
  ∑ z : J × Tableaux.Word n j, v z.1 z.2 • ket (join (τ z.1) (code z.2))

def prepared (τ : J → Bits t) (c : J → Controls p K) (v : J → Words K j) :=
  ∑ z : J × Tableaux.Word (K+K) j, v z.1 z.2 • ket (join (τ z.1) (code (c z.1,z.2)))

theorem prepared_eq (τ : J → Bits t) (c : J → Controls p K) (v : J → Words K j) :
    prepared τ c v =
      ∑ i, slot (turn (flat t (wiresCount p K j))) (τ i) (state (sectionAt (c i) (v i))) := by sorry

theorem prepared_split (τ : J → Bits t) (c : J → Controls p K) (v : J → Words K j)
    (z : Bits t) :
    split (turn (flat t (wiresCount p K j))) (prepared τ c v) z =
      ∑ i, if z = τ i then state (sectionAt (c i) (v i)) else 0 := by sorry

theorem prepared_step {τ : J → Bits t} (hτ : Function.Injective τ)
    (c : J → Controls p K) (s : J → ℝ) (v : X → J → Words K j)
    (hs : ∀ a, |s a| ≤ 1) (hq : ∀ a, quant p (s a) = (c a).1)
    (hv : ∀ i a, fits D (left (c a)) (v i a) ∧ fits D (right (c a)) (v i a)) :
    Step p K j D (fun i => prepared τ c (v i))
      (fun i => prepared τ c (fun a => act D (c a) (s a) (v i a))) := by sorry

def writeCost (t p K j B : ℕ) :=
  192*B + 3*((t+width (Tableaux.Word (K+K) j))+(t+wiresCount p K j))

theorem prepare {τ : J → Bits t} {c : J → Controls p K}
    (hc : From (fun a => FisherParallel.Raw.mk (τ a)) c B) (v : X → J → Words K j) :
    Reach (fun i => loaded τ (v i)) (fun i => prepared τ c (v i)) (writeCost t p K j B) := by sorry

end FourierSchur.InteractionLayerLayout

end
end

-- Row Halving Scale Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From a charged circuit for the unit sphere of coefficients to a
charged coherent move. Repeated input labels are added first, so the
relative error is measured against the norm after all cancellations. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical InteractionLayerPrice
open RectShift (UnitVec group)
variable {X : Type} [Fintype X] {n m B F : ℕ} {H δ : ℝ}
  {lib : Library} {x : X → Space n} {y : X → Space m}

def vec (x : X → Space n) (a : X → ℂ) := ∑ q, a q • x q

def Iso (x : X → Space n) : Prop :=
  ∀ a : X → ℂ, ‖vec x a‖^2 = ∑ q, ‖a q‖^2

theorem paid_move (hx : Iso x) (hy : Iso y)
    (hp : Paid lib (fun a : UnitVec X => vec x a.val) (fun a => vec y a.val) B F H δ) :
    ∃ l, squares l ≤ F ∧ (∀ b ∈ l, (b:ℝ) ≤ H) ∧ TracedMove lib x y B δ l := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Price Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the actual slot placements of a digital pulse. The external
denominator D stays unchanged even when the local alphabet is very small. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open Model QueryPhysical Control
open QuerySegmentsBank (Bank Layout price)
open QueryCapacity (requests requests_mem requests_bill bucket_spec bucket_pos)
variable {X : Type} {n p M d D G R K j b f : ℕ} {δ : ℝ} {lib : QueryPhysical.Library}
    {x y : X → Space n}

def peak (M D G : ℕ) : ℝ := max 1 ((M:ℝ)/D)*G

theorem slot (hB : Bank lib p M d D G R δ)
    (hK : 0 < K) (hk : K ≤ M) (hj : 0 < j) (hd : j ≤ d)
    (hs : Step p K j D x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid lib x y (K*G) (K*G) (peak M D G) (δ + roundoff p M d D) := by sorry

theorem assemble (hB : Bank lib p M d D G R δ) {q : List (ℕ × ℕ)}
    (hq : Suitable M d q) (hs : Schedule p D q x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid lib x y (work q*G) (work q*G) (peak M D G)
      (q.length * (δ + roundoff p M d D)) := by sorry

theorem pulse (hB : Bank lib p M d D G R δ)
    (hl : QuerySegmentsBank.Layout p M d D b f x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid lib x y (price M b G 0 f) (capBill M*G) (peak M D G) (accuracy p M d D δ) := by sorry

theorem pulse_close (hB : Bank lib p M d D G R δ)
    (hl : QuerySegmentsBank.Layout p M d D b f x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Close x y (price M b G R f) (accuracy p M d D δ) := by sorry

end FourierSchur.InteractionLayerPrice

end
end

-- Query Pulse Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Circuit composition and accumulated error on the retained sector -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryPulse
open Model ElementaryFixed Duhamel QuerySegments

variable {E U K κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [Fintype κ] [Nonempty κ]
  {q L p m r n N : ℕ} {Y : Fin q → End E} {A Z : ℝ}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K)

theorem retained_circuit (F : Flow Y) (hL : 4 ≤ L)
    (call : Fin q → W (segmentBits L p m r (A+1) Z) → K → K)
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (T : κ → U →L[ℂ] U) (hu : ∀ i, Compiled e F L p m r n (A+1) Z (T i))
    (b : Bool) :
    ∃ z : κ → RegisterWord q (segmentBits L p m r (A+1) Z),
      (∀ i, (z i).map Prod.fst =
          orientedPattern b L p q (n * meshSize L p m r (A+1) Z) ∧
        (z i).length ≤ L^lengthExponent p m r (A+1) Z ∧ (∀ a ∈ z i, |val a.2| ≤ 1)) ∧
      ∀ (P : PiLp 2 (fun _ : κ => K) →ₗᵢ[ℂ] Space N) (G : ℕ), Priced P call z G →
        ∃ c : Circuit N, c.length ≤ L^lengthExponent p m r (A+1) Z * G ∧
          ∀ v : κ → E, ‖run c (pack P (fun i => j (e (v i)))) -
            pack P (fun i => j (target b (T i) (e (v i))))‖ ≤
              Real.exp (-A*L) * Real.sqrt (square v) := by sorry

end FourierSchur.QueryPulse

end
end

-- Refine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Preparing and erasing standard refinements

Two runs of the key algorithm are compared on the same set of wires.
The second run uses consecutive contents and is reversed. This clears
the sorted keys up to the collision error and the two arithmetic errors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Classical
namespace FourierSchur.Refine
open RefineCode RefineRepeat Model BitCircuit Polynomial
open DecodePhysical (Decoded)
variable {n d L : ℕ}

theorem physical (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Prepared n d (prepCost n d L) (2*(n:ℝ)/((2:ℝ)^L)^2) := by sorry

theorem prepare (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Prepared n d (n*Nat.clog 2 d*tariff.eval L) (2*(n:ℝ)/((2:ℝ)^L)^2) := by sorry

theorem decode (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Decoded n d (n*Nat.clog 2 d*tariff.eval L) (2*(n:ℝ)/((2:ℝ)^L)^2) := by sorry

/-- The two physical maps in (4.1), with a common polynomial and the
least admissible binary precision as in Algorithm 4.2. -/
theorem at_precision (hn : 2 ≤ n) (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) :
    Prepared n d (price n d ε) ε ∧ Decoded n d (price n d ε) ε := by sorry

theorem theorem_4_2 :
    ∃ c : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      (price n d ε : ℝ) ≤ n * (Nat.clog 2 d:ℝ) * Real.log (2*n/ε)^c ∧
      Prepared n d (price n d ε) ε ∧ Decoded n d (price n d ε) ε := by sorry

end FourierSchur.Refine

end
end

-- Small Batch Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Range test for the binary digit and the cycle's flag. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallBatch
open BitCircuit Model NandCompiler SmallReflection RoutingCircuit Control SmallLayer
open SmallCycleControl (Digit bits registers off)
open scoped Classical
variable {k m : ℕ}

theorem all_bits (m : ℕ) :
    Function.Surjective (code (A:=BitVec m) : BitVec m → Bits m) := by sorry

def good (k : ℕ) (x : BitVec (bits k)) : Bool :=
  !((toBits (Fin.last k)).ult x)

theorem good_cost (k : ℕ) : HasCost (good k) (4*bits k+10) := by sorry

theorem good_iff (x : BitVec (bits k)) :
    good k x = isWord (code (A:=Digit k)) (code (A:=BitVec (bits k)) x) := by sorry

theorem digit_test (k : ℕ) : Realizes (isWord (code (A:=Digit k)))
    (16*(4*bits k+10)) (192*(4*bits k+10)+1) := by sorry

def digitRoom (k : ℕ) := room (16*(4*bits k+10)) 64
def digitPrice (k : ℕ) := price (192*(4*bits k+10)+1) 769

theorem off_test (k : ℕ) : Realizes (isWord (@off k)) (digitRoom k) (digitPrice k) := by sorry

theorem blank_test (k : ℕ) :
    Realizes (isWord (fun _ : Unit => SmallErase.blank k))
      (16*(2*registers k+2)) (192*(2*registers k+2)+1) := by sorry

end FourierSchur.SmallBatch

end
end

-- Small Rows Render
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. The generated entries are exactly those of the two mathematical
corner lists, including the shifted index of each addable corner. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup
open LabelConversion (idx digits idx_val Index)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ}

theorem narrow_row (s : Shape k) (j : Fin (k+1)) :
    narrow (idx k (lengths s j.val)) = SmallCornersBits.rows s j := by sorry

theorem narrow_next (i : Fin k) :
    narrow (idx k (i.val+1)) = i.succ := by sorry

theorem read_entry (hk : 0 < k) (s : Shape k) (i : Fin (cap k)) (b : Bool) :
    unpack (packet hk (profile s)) b i = entry s b i.val := by sorry

theorem render_profile (hk : 0 < k) (s : Shape k) :
    render (packet hk (profile s)) = book s := by sorry

def diagram (hk : 0 < k) (x : SmallValid.Path k) := render (packet hk (lengthsOf hk x))

theorem diagram_path (hk : 0 < k) {s : Shape k} (T : SYT s) :
    diagram hk (SmallValid.path T) = book s := by sorry

end FourierSchur.SmallRows

end
end

-- Small Digits One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At length one the normalized Young coefficient is positive one.
Both encodings have no wires, hence no phase correction is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.SmallDigits
open Tableaux Model NandCompiler BitCircuit
open SmallLayer (Vec)
open scoped Classical

theorem at_one (l : FourierLabel 1) (g : Perm 1) :
    fourier (YoungForm.young 1) l g = 1 := by sorry

theorem one (x : Vec 1) : input x = SmallLayer.fourier 1 x := by sorry

end FourierSchur.SmallDigits

end
end

-- TM Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform, phase-sensitive finite-gate synthesis with effective library access -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.TMUniform
open Computability Model Generation Library EffectiveLibrary EffectiveLibraryTime
open EffectiveLibraryLoop EffectiveLibraryBits SKCompiler SKInput TMPiece TMPrint
variable {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
  {C : ∀ i, Circuit (width i)} {G : Alphabet} {B : SKCompiler.Data G} {Y : Access}

def output (B : SKCompiler.Data G) (Y : Access) (L : ∀ i, List (Slot (width i)))
    (t : ι × ℕ) := SKComplete.render B Y (L t.1) t.2

theorem size_error (hc : Closed G) (B : SKCompiler.Data G) (hy : Reliable G Y)
    (L : ∀ i, List (Slot (width i))) (hL : ∀ i, (L i).map Slot.g = C i) (t : ι × ℕ) :
    Witness G (B.b+2) 26 t.2 (C t.1) (output B Y L t) := by sorry

theorem machine (hc : Closed G) (B : SKCompiler.Data G) (hy : Reliable G Y)
    (hp : Supplied G Y) (L : ∀ i, List (Slot (width i))) (hL : ∀ i, (L i).map Slot.g = C i)
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2)) :
    Generation.Uniform (requests params) (fun t => width t.1 + 1) (output B Y L) := by sorry

/-- One machine for the target family handles all synthesis requests
and all output precisions. -/
theorem uniform (hG : Good G) :
    ∃ c : ℕ, ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
      (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1 + 1),
      Generation.Uniform (requests params) (fun t => width t.1 + 1) D ∧
      ∀ t, Witness G c 26 t.2 (C t.1) (D t) := by sorry

theorem lemma_A_6 : EffectiveLibrary.Claim := by sorry

end FourierSchur.TMUniform

end
end
