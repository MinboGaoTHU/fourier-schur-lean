import Reference.CircuitPrimitives.CBuildPadding
import Reference.Interactions.QueryCapacity
import Reference.TensorPowers.ControlledTransform
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Interactions.PriceChecked
import Reference.RowOperations.RowRecursionSplitLength
import Reference.CircuitPrimitives.SmallAmplify
import Reference.RowOperations.RowRecursionPathRead
import Reference.AlphabetCircuits.DensePair
import Reference.Uniformity.LetterEncoding
import Reference.RowOperations.RowsRealize
import Reference.Uniformity.ReversibleEvaluation
import Reference.CircuitPrimitives.WidthSubset
import Reference.Synthesis.UniformSynthesis
import Reference.Arithmetic.ConditionalProbabilities
import Reference.SchurTransform.RefinementCircuit
import Reference.RowOperations.RowCutBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Floor.Semiring

-- Interaction Layer Ledger Chosen
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact row witnesses for the turn and cut portions of the narrow path. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open QueryNarrow
open QueryCapacity QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites TransportLevel
open QuerySegmentsRotation (source)
open QuerySegmentsLayer QuerySegmentsRows

variable {k d w L p r : ℕ} {D C A h : ℝ}

def turnAt (D : ℝ) (d : ℕ) (z : QueryCapacity.Row (Sites k)) (hl : z.n ≤ 2^Nat.clog 2 k) :
    Stage k d :=
  turn z.b (axisFor (source k) Prod.fst (D:ℂ)⁻¹ d hl z.A z.B)

def Chosen (D : ℝ) (s : Stage k d) : Prop :=
  (∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k,
    z.Valid (zone k z.b) ∧ s = turnAt D d z hl ∧
    ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (zone k z.b) Prod.fst (D:ℂ)⁻¹ ((turnAt D d z hl).H j)) ∨
  ∃ xs, s = cut D xs ∧ QueryCutLevelRows.Cuts xs ∧
    ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, QuerySegmentsAncestry.Timed (tree k) (Nat.clog 2 d) i xs

theorem Chosen.allowed {s : Stage k d} (h : Chosen D s) : Allowed D s := by sorry

theorem rotate (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (rs : List (QueryCapacity.Row (Sites k)))
    (hZ : ∀ z ∈ rs, z ∈ rotations k)
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b)) :
    ∃ ss : List (Stage k d), ss.length = rs.length ∧
      (∀ s ∈ ss, Chosen D s ∧ IsTurn s) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {A C : ℝ} {ls : List (List (O k d))},
        Data (2*k) d w L p r C D A h → Capacity k L p →
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls →
        ∃ Ws, List.Forall₂ (fun s W => Works w L p r A C s W ∧ Keeps w W) ss Ws ∧
          Ws.reverse.prod = ls.flatten.reverse.prod := by sorry

end FourierSchur.InteractionLayerLedger.Comb
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsAncestry
open Finset PrefixCoordinates TwistTree QueryCutLevel
open QueryCapacity (Rect Wire plan plan_length zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_timed (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (QueryCutLevel.Row (Sites k) d)),
      rs = rotations k ∧ rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧ Later rows ∧
      (∀ xs ∈ rows, ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, Timed (tree k) (Nat.clog 2 d) i xs) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Route Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rectangular schedules with a separate physical slot per occurrence.
The coefficient function is unrestricted. A pulse can therefore act on
states entangled with all other slots, the retained registers and a
reference system. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical QueryCapacity
open CountVacuum (tensor at_pack)
open GridFlagAux (turn pack_turn)
variable {n m p D M r b : ℕ} {X I : Type} [Fintype I]

structure Slot where
  K : ℕ
  j : ℕ
  index : ℕ
  deriving DecidableEq

def Slot.key (g : Slot) := (g.K,g.j)
abbrev Slot.Data (g : Slot) := Packet g.K g.j
abbrev Slot.width (p : ℕ) (g : Slot) := wiresCount p g.K g.j

def table (M : ℕ) (sizes : Finset ℕ) : List Slot :=
  sizes.toList.flatMap fun j => (buckets M).toList.flatMap fun K =>
    (List.range (4*M/K)).map fun i => ⟨K,j,i⟩

theorem table_map (M : ℕ) (sizes : Finset ℕ) :
    (table M sizes).map Slot.key = requests M sizes := by sorry

theorem table_mem {sizes : Finset ℕ} {g : Slot} :
    g ∈ table M sizes ↔ g.K ∈ buckets M ∧ g.j ∈ sizes ∧ g.index < 4*M/g.K := by sorry

def span (p n : ℕ) : List Slot → ℕ
  | [] => n
  | g::l => g.width p + span p n l

def frame (p : ℕ) (u : ∀ g : Slot, Space (g.width p)) (z : Space n) :
    (l : List Slot) → Space (span p n l)
  | [] => z
  | g::l => tensor (u g) (frame p u z l)

abbrev BankData (I : Type) := ∀ g : Slot, I → g.Data

def start (p : ℕ) (s : Bool → ℝ) (u : BankData I) (z : I → Space n)
    (l : List Slot) (i : I) := frame p (fun g => (u g i).before p s) (z i) l
def finish (p D : ℕ) (s : Bool → ℝ) (u : BankData I) (z : I → Space n)
    (l : List Slot) (i : I) := frame p (fun g => (u g i).after p D s) (z i) l

theorem head_split (x : Space m) (y : Space n) (z : Bits n) :
    split (flat m n) (tensor x y) z = y z • x := by sorry

theorem tail_split (x : Space m) (y : Space n) (z : Bits m) :
    split (turn (flat m n)) (tensor x y) z = x z • y := by sorry

theorem restore (x : Space (m+n)) :
    SchurControl.store (id : Bits m → Bits m) (fun z => split (turn (flat m n)) x z) = x := by sorry

theorem tail_schedule {l : List (ℕ × ℕ)} {x y : X → Space (m+n)}
    (h : Schedule p D l (fun z : X × Bits m => split (turn (flat m n)) (x z.1) z.2)
      (fun z : X × Bits m => split (turn (flat m n)) (y z.1) z.2)) :
    Schedule p D l x y := by sorry

theorem linear_head (x : I → Space m) (y : I → Space n) (a : I → ℂ) (k : Bits n) :
    split (flat m n) (∑ i, a i • tensor (x i) (y i)) k = ∑ i, (a i * y i k) • x i := by sorry

theorem linear_tail (x : I → Space m) (y : I → Space n) (a : I → ℂ) (k : Bits m) :
    split (turn (flat m n)) (∑ i, a i • tensor (x i) (y i)) k = ∑ i, (a i * x i k) • y i := by sorry

theorem simultaneous (p : ℕ) (s : Bool → ℝ) (hs : ∀ b, |s b| ≤ 1)
    (l : List Slot) (u : BankData I) (z : I → Space n)
    (hu : ∀ g ∈ l, ∀ i, (u g i).good D) (a : X → I → ℂ) :
    Schedule p D (l.map Slot.key)
      (fun x => ∑ i, a x i • start p s u z l i)
      (fun x => ∑ i, a x i • finish p D s u z l i) := by sorry

theorem scheduled {sizes : Finset ℕ} (p : ℕ) (s : Bool → ℝ) (hs : ∀ b, |s b| ≤ 1)
    (u : BankData I) (z : I → Space n)
    (hu : ∀ g ∈ table M sizes, ∀ i, (u g i).good D) (a : X → I → ℂ) :
    Schedule p D (requests M sizes)
      (fun x => ∑ i, a x i • start p s u z (table M sizes) i)
      (fun x => ∑ i, a x i • finish p D s u z (table M sizes) i) := by sorry

theorem bank_layout {sizes : Finset ℕ} (p b : ℕ) (s : Bool → ℝ) (hs : ∀ c, |s c| ≤ 1)
    (hc : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    (u : BankData I) (z : I → Space n)
    (hu : ∀ g ∈ table M sizes, ∀ i, (u g i).good D) (a : X → I → ℂ) :
    QuerySegmentsBank.Layout p M r D b (0+BitCircuit.width (Raw (2*M) b))
      (fun x => ∑ i, a x i • start p s u z (table M sizes) i)
      (fun x => ∑ i, a x i • finish p D s u z (table M sizes) i) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Evolve Arms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stable scan fibers are exactly the active physical arms. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset
open QueryScan (Input len)
open QueryPhysical (left right)
open QueryCapacityPack (Sector)
variable {S : Type} [DecidableEq S] {M K w p d j : ℕ}
  {z : Input (2*M) w} {i : Fin (2*M)}
  {e : Fin (2*M) ≃ S} {α : Fin j ↪ Fin d} {x : S → Fin d}
  {A B : Finset S} {I : Finset (Fin d)}

def Arms (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (x : S → Fin d)
    (A B : Finset S) (I : Finset (Fin d)) : Prop :=
  (∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = false ↔ e m ∈ A ∧ x (e m) ∈ I)) ∧
  (∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = true ↔ e m ∈ B ∧ x (e m) ∈ I))

omit [DecidableEq S] in
theorem side {L : Finset (Fin (K+K))} {b : Bool}
    (hI : univ.map α = I) (hK : len z i ≤ K)
    (ha : ∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = b ↔ e m ∈ A ∧ x (e m) ∈ I))
    (hb : ∀ m, ((z m).1 = (z i).1 ∧ (z m).2 = !b ↔ e m ∈ B ∧ x (e m) ∈ I))
    (hd : Disjoint A B) (u : Fin j)
    (hL : ∀ a, a ∈ L ↔ a ∈ active z i K ∧ (lane K a).1 = b) :
    (chart z i e K α x u).Side A L := by sorry

omit [DecidableEq S] in
theorem Arms.sides (h : Arms z i e x A B I) (hI : univ.map α = I)
    (hK : len z i ≤ K) (hd : Disjoint A B) (u : Fin j) (t : ElementaryFixed.W p) (neg : Bool) :
    (chart z i e K α x u).Side A (left (control z i K t neg)) ∧
    (chart z i e K α x u).Side B (right (control z i K t neg)) := by sorry

variable [Fintype S] {o : S → Bool} {a b : Bool}

theorem Arms.pulse (h : Arms z i e x A B I) (hI : univ.map α = I)
    (hK : len z i ≤ K) (hd : Disjoint A B) (u : Fin j) (t : ElementaryFixed.W p)
    (ha : ∀ l ∈ A, o l = a) (hb : ∀ l ∈ B, o l = b)
    (D : ℕ) (s : ℝ) (v : Sector S d) :
    let c := chart z i e K α x u
    c.slice (QueryPrecision.evolution (MixedConnection.coupling o A B I) D s v) =
      InteractionLayerLayout.act D (control z i K t (a ^^ b))
        (if a ^^ b then -s else s) (c.slice v) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-alphabet slot words in physical order. The formulas expose the
stable ranks and allow changing a selected word while every other slot
is retained. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset
open QueryScan (Input)
open QueryCapacityPack (Sector)
open Tableaux (Word)
variable {S : Type} {M w d : ℕ}
  (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
  (blank : Fin d) (x : S → Fin d)

def full : Chart S (K+K) d d :=
  chart z i e K (Function.Embedding.refl _) x blank

def word (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
    (blank : Fin d) (x : S → Fin d) : Word (K+K) d := (full z i e K blank x).take x

theorem full_word (a : Fin (K+K)) :
    word z i e K blank x a =
      if h : a ∈ active z i K then x (e (address z i ⟨a,h⟩)) else blank := by sorry

theorem full_ready (y : S → Fin d) : (full z i e K blank x).Ready y := by sorry

theorem fixed_word {l : Fin (2*M)} (hn : (z l).1 ≠ (z i).1) (K' : ℕ)
    (u : Word (K+K) d) :
    word z l e K' blank ((full z i e K blank x).restore u) = word z l e K' blank x := by sorry

theorem occupied_word (u : Word (K+K) d) (hu : (full z i e K blank x).Padded u) :
    word z i e K blank ((full z i e K blank x).restore u) = u := by sorry

variable [Fintype S] [DecidableEq S] {E : Type} [AddCommMonoid E] [Module ℂ E]

def seed (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
    (blank : Fin d) := full z i e K blank (fun _ => blank)

abbrev Outside (z : Input (2*M) w) (i : Fin (2*M)) (e : Fin (2*M) ≃ S) (K : ℕ)
    (blank : Fin d) := (seed z i e K blank).Kept (fun _ => True)

theorem fixed_expand (v : Sector S d) (f : (S → Fin d) → E) :
    (∑ x, v x • f x) =
      ∑ y : Outside z i e K blank, ∑ u : Word (K+K) d,
        (full z i e K blank y.val).slice v u • f ((full z i e K blank y.val).restore u) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Chip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical row, including the clock multiplexer, the masked
sign, both occupancy masks and the shifted, zero-padded alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open ElementaryFixed (W)
open InteractionLayerEvolve (lane)
open QueryPhysical (Controls)
variable {K b p j : ℕ}

def switch : Bool × Bool ≃ Word 2 :=
  Equiv.ofBijective RectMark.addr ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨RectMark.addr_inj,by simp [Word]⟩)

theorem switch_cost : HasCost switch 0 := by sorry

theorem unswitch_cost : HasCost switch.symm 0 := by sorry

abbrev Cell (b : ℕ) := Bool × Word b
abbrev Patch (K b : ℕ) := Cell 2 × (Fin K → Cell b) × (Fin K → Cell b)
abbrev ClockPair (p : ℕ) := W p × W p
abbrev Loaded (p K j : ℕ) := Controls p K × (Fin (K+K) → Fin j)

def enable (h : Cell 2) := h.1 && (switch.symm h.2).1

def sign (h : Cell 2) := enable h && (switch.symm h.2).2

def field (r : Patch K b) (i : Fin (K+K)) :=
  if (lane K i).1 then r.2.2 (lane K i).2 else r.2.1 (lane K i).2

def readDigit (hj : 0 < j) (r : Patch K b) (i : Fin (K+K)) :=
  if enable r.1 then digit hj (field r i).2 else (⟨0,hj⟩ : Fin j)

def build (hj : 0 < j) (t : ClockPair p) (r : Patch K b) : Loaded p K j :=
  (((if sign r.1 then t.2 else t.1),sign r.1,
      fun i => enable r.1 && (r.2.1 i).1,
      fun i => enable r.1 && (r.2.2 i).1),readDigit hj r)

theorem build_empty (hj : 0 < j) (t : ClockPair p) (r : Patch K b) (he : enable r.1 = false) :
    build hj t r = ((t.1,false,NandCompiler.zeros K,NandCompiler.zeros K),
      fun _ => (⟨0,hj⟩ : Fin j)) := by sorry

theorem enable_cost : HasCost enable 1 := by sorry

theorem sign_cost : HasCost sign 2 := by sorry

theorem field_cost (i : Fin (K+K)) (b : ℕ) :
    HasCost (fun r : Patch K b => field r i) 0 := by sorry

def pieceFee (j : ℕ) := 1 + (digitFee j + 2) + width (Fin j)*3

def chipFee (p K j : ℕ) := (2 + width (W p)*3) + (2+(K*2+K*2)) + (K+K)*pieceFee j

theorem build_from (hj : 0 < j) (p K b : ℕ) :
    From (fun q : ClockPair p × Patch K b => q)
      (fun q => build hj q.1 q.2) (chipFee p K j) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Small Growth Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unconditional physical induction step with explicit finite resource
bounds. The digit is a coherent input, even in the forward direction. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model BitCircuit SmallLayer SmallCycleControl
open SmallCornersBits (cap)
open SmallValid (Label)
open scoped Classical
variable {k n : ℕ}

def bankSize (k L p : ℕ) := max (room k L) (width (Label (k+1)) + budget k p)
def widthLayer (k L p : ℕ) := registers k + bankSize k L p
def spaceLayer (k L p : ℕ) := widthLayer k L p + aux k (widthLayer k L p)
def costLayer (k L p : ℕ) := walkCost k (widthLayer k L p) p (cost k L)
def errorLayer (k L p : ℕ) := 8 * (calls k : ℝ) * (loss k L + err k p)

theorem walk_mono {g G : ℕ} (p : ℕ) (h : g ≤ G) :
    walkCost k n p g ≤ walkCost k n p G := by sorry

def Implements (k N G : ℕ) (δ : ℝ) : Prop :=
  ∃ hx : before k ≤ N, ∃ hy : wires k ≤ N,
    ∃ c : Circuit N, c.length ≤ G ∧
    (∀ x : Vec (k+1), ‖run c (ReachPad hx (first k x)) - ReachPad hy (goal k x)‖ ≤ δ * ‖x‖) ∧
    (∀ x : Vec (k+1), ‖run (dagger c) (ReachPad hy (goal k x)) - ReachPad hx (first k x)‖ ≤ δ * ‖x‖)

theorem pad_out {m a : ℕ} {h : m ≤ n} (x : Space m) :
    clean n a (ReachPad h x) = ReachPad (h.trans (Nat.le_add_right _ a)) x := by sorry

theorem finish {a G : ℕ} {δ : ℝ}
    {hx : before k ≤ n} {hy : wires k ≤ n} (c : Circuit (n+a)) (hc : c.length ≤ G)
    (ec : ∀ x, ‖run c (clean n a (src hx x)) - clean n a (dst hy x)‖ ≤ δ * ‖x‖)
    (ed : ∀ x, ‖run (dagger c) (clean n a (dst hy x)) - clean n a (src hx x)‖ ≤ δ * ‖x‖) :
    Implements k (n+a) G δ := by sorry

theorem stage_at (hk : 0 < k) (L p : ℕ) (h : cap k ≤ 2^L)
    (hn : room k L ≤ n) (hx : before k ≤ registers k+n) (hy : wires k ≤ registers k+n)
    (ht : wires k+budget k p ≤ registers k+n) :
    Implements k (registers k+n+aux k (registers k+n))
      (walkCost k (registers k+n) p (cost k L)) (errorLayer k L p) := by sorry

theorem plus_tail {a b c d : ℕ} (h : b+c ≤ d) : a+b+c ≤ a+d := by sorry

theorem stage (hk : 0 < k) (L p : ℕ) (h : cap k ≤ 2^L) :
    Implements k (spaceLayer k L p) (costLayer k L p) (errorLayer k L p) := by sorry

end FourierSchur.SmallGrowth

end
end

-- Small Cost Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Price the integer table separately from its coherent readout.
Only one score evaluation needs temporary storage at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize BitCircuit
open SmallPrepare (precision)
open SmallCornersBits (cap)
open SmallRows (opSize storeSize)
open SmallValid (Path)
open SmallColumn (tableCost labelCost labelSpace)
open LabelConversion (digits)
variable {k L : ℕ}

def buffer (L : ℕ) := precision L+1 + (16*score L + tree L)
def columns (L : ℕ) := 2*(192*score L+(precision L+1)) + tree L

theorem buffer_poly : IsPolynomial buffer := by sorry

theorem columns_poly : IsPolynomial columns := by sorry

theorem slot_digits (h : digits k ≤ L) : SmallPrepare.digits (cap k) ≤ L := by sorry

theorem buffer_le (h : digits k ≤ L) :
    SmallColumn.space k L ≤ cap k * buffer L := by sorry

theorem columns_le (h : digits k ≤ L) :
    SmallColumn.cost k L ≤ cap k ^ 2 * columns L := by sorry

theorem product_le (a b : ℕ) : a*b ≤ a^2 + b^2 := by sorry

theorem ca_space {a b c t u e f k : ℕ} (h₁ : a ≤ b^2+f) (h₂ : b^2 ≤ 4*k+2)
    (h₃ : k+1 ≤ e) (h₄ : c ≤ 6*e) (h₅ : t ≤ 2*e) (h₆ : u ≤ 11000000000*e) :
    c+max (t+(16*0+u)) a ≤ 12000000000*e+f := by sorry

theorem ca_cost {a b c t u v : ℕ} (h₁ : a ≤ v) (h₂ : b ≤ 2*t)
    (h₃ : t ≤ u) (h₄ : c ≤ 4000000000000*u) :
    2*(2*(192*0+b)+c)+a ≤ 9000000000000*u+v := by sorry

theorem label_space_le (h : digits k ≤ L) :
    labelSpace k L ≤ 12000000000*storeSize k + buffer L ^ 2 := by sorry

theorem label_cost_le (h : digits k ≤ L) :
    labelCost k L ≤ 9000000000000*opSize k + 4*(k+1)*columns L := by sorry

end FourierSchur.SmallCost

end
end

-- Interaction Layer Next Acts Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent port estimates indexed by the actual gate list.
Auxiliary lines are all included in the norm. -/
set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section
namespace FourierSchur.InteractionLayerNext
open Model SmallUniform
open scoped Classical
variable {X : Type} {n m k N P : ℕ} {ε δ : ℝ}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}
    {c d : Circuit N}

def PortAction (c : Circuit N) (x : X → Space n) (y : X → Space m) (ε : ℝ) : Prop :=
  ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∀ (I : Type) [Fintype I] (f : I → X) (a : I → ℂ),
    let u := ∑ i, a i • x (f i)
    let v := ∑ i, a i • y (f i)
    ‖u‖ = ‖v‖ ∧ ‖run c (ReachPad hn u) - ReachPad hm v‖ ≤ ε*‖u‖

namespace PortAction

theorem move (h : PortAction c x y ε) : RectShift.Move x y c.length ε := by sorry

theorem of_exact (hn : n ≤ N) (hm : m ≤ N)
    (h : ∀ i, run c (ReachPad hn (x i)) = ReachPad hm (y i)) :
    PortAction c x y 0 := by sorry

theorem symm (h : PortAction c x y ε) : PortAction (dagger c) y x ε := by sorry

theorem pad (h : PortAction c x y ε) (hw : N ≤ P) :
    PortAction (widen hw c) x y ε := by sorry

theorem seq (h : PortAction c x y ε) (g : PortAction d y z δ) :
    PortAction (c++d) x z (ε+δ) := by sorry

theorem normalized [Fintype X] (hn : n ≤ N) (hm : m ≤ N)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (he : ∀ a : RectShift.UnitVec X, ‖run c (ReachPad hn (∑ i, a.val i • x i)) -
      ReachPad hm (∑ i, a.val i • y i)‖ ≤ ε) :
    PortAction c x y ε := by sorry

end PortAction
end FourierSchur.InteractionLayerNext

end
end

-- Small Uniform Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A binary-parameter generator for concatenation over a bounded range

The left component of the paired input determines the original parameter
and the right component selects the row. The row count is cheap to expand
to unary when charged against the resulting circuit. No table of circuits
is included in the encoding.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SKInput (Slot description)
open EffectiveLibraryScan (poly_id)
open EffectiveLibraryLoop (unary unary_length)
open Polynomial (eval_add eval_mul eval_ofNat eval_one)

variable {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_reindex (hC : Uniform parameters w C) {f : ℕ → ℕ} (hf : Fast f) :
    Uniform parameters (fun k => w (f k)) (fun k => C (f k)) := by sorry

theorem slot_stream (S : List (Slot n)) (p : ℕ) :
    Stream p (S.map Slot.g) (S.flatMap fun s => s.tape p) := by sorry

theorem stream_list (D : ℕ → Circuit n) (f : ℕ → Tape) (p : ℕ)
    (h : ∀ j, Stream p (D j) (f j)) (l : List ℕ) :
    Stream p (l.flatMap D) (l.flatMap f) := by sorry

theorem length_member (D : ℕ → Circuit n) {l : List ℕ} (h : j ∈ l) :
    (D j).length ≤ (l.flatMap D).length := by sorry

def rows (D : ∀ k, ℕ → Circuit (w k)) (r : ℕ → ℕ) (k : ℕ) :=
  (List.range (r k)).flatMap (D k)

def indexed (D : ∀ k, ℕ → Circuit (w k)) (z : ℕ) :=
  D z.unpair.1 z.unpair.2

theorem uniform_range (D : ∀ k, ℕ → Circuit (w k)) (hw : Fast w)
    {r : ℕ → ℕ} (hr : Fast r) (hl : ∀ k, r k ≤ (rows D r k).length)
    (hD : Uniform parameters (fun z => w z.unpair.1) (indexed D)) :
    Uniform parameters w (rows D r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Spatial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform placement at the physical addresses of the QFT induction -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model BinaryQFT SmallCycleControl SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (wires)

def block {m N : ℕ} (a : ℕ) (h : a+m ≤ N) (C : Circuit m) : Circuit N :=
  widen h (SchurControl.carry a C)

theorem block_length (a : ℕ) (h : a+m ≤ N) (C : Circuit m) :
    (block a h C).length = C.length := by sorry

theorem uniform_block {w a u : ℕ → ℕ} {C : ∀ i, Circuit (w i)}
    (hC : Uniform parameters w C) (ha : Fast a) (hu : Fast u) (h : ∀ i, a i+w i ≤ u i) :
    Uniform parameters u (fun i => block (a i) (h i) (C i)) := by sorry

variable {a b u W : ℕ}

def localLayout (a : ℕ) (h : a+m ≤ N) :=
  nest (widenLayout h) (turn (flat a m))

theorem localLayout_val (h : a+m ≤ N) (i : Fin m) :
    (localLayout a h (.inl i)).val = a+i.val := by sorry

theorem block_run (h : a+m ≤ N) (c : Circuit m) :
    run (block a h c) = extend (localLayout a h) (run c) := by sorry

theorem block_zero (h : 0+m ≤ m) (c : Circuit m) : run (block 0 h c) = run c := by sorry

theorem block_nested (h : a+m ≤ N) (g : b+N ≤ W) (h' : u+m ≤ W) (he : u = b+a)
    (c : Circuit m) :
    run (block b g (block a h c)) = run (block u h' c) := by sorry

theorem block_append (h : a+m ≤ N) (c d : Circuit m) :
    block a h (c++d) = block a h c ++ block a h d := by sorry

theorem block_top (h : 0+m ≤ N) (c : Circuit m) :
    run (block 0 h c) = run (widen (by omega : m ≤ N) c) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Length Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single ordered phase script for all positive lengths. Apply it
in the actual binary registers and leave the vacuum component unchanged.
The error depends on the norm of the entire input, with no length factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler Matrix
open HeckeEncoding (Labels)
open HeckeFactor (encode)
open CutWidthProjection (Inputs)
open AppendPort (column)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open PhaseLogCoherent (Wref)
open TwoGroupsCoherent (family)
variable {M d w L : ℕ} {h A ε : ℝ}

abbrev UnitInput (M d w : ℕ) := RectShift.UnitVec (Inputs M d w)

def basis (hd : 1 ≤ d) (t : ℝ) (x : UnitInput M d w) :=
  ∑ q, x.val q • column hd t q

theorem basis_norm (hd : 2 ≤ d) (ht : 0 < h) (x : UnitInput M d w) :
    ‖basis (by omega) h x‖ = 1 := by sorry

theorem lift_change (hd : 2 ≤ d) (ht : 0 < h) {G : ℕ}
    (hc : Close (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1) (basis (by omega) h) G ε) :
    AppendPort.Change M d w (by omega) h G ε := by sorry

variable [Nonempty (Fin d)]

def applied (l : List Query) (x : Coeff M d) : Amps M d :=
  fun k => if k.val = 0 then encoded 1 x k
    else PhaseLogCalls.run (family k.val d) l *ᵥ encoded 1 x k

def result (hd : 1 ≤ d) (l : List Query) (x : UnitInput M d w) :=
  load hd (applied l (extend x.val))

theorem vacuum (l : List Query) (x : Coeff M d) (k : Fin (M+1)) (hk : k.val = 0) :
    applied l x k = encoded h x k := by sorry

theorem ideal_error (hd : 2 ≤ d) (n p : ℕ)
    (x : UnitInput M d w) (acc :
      (∑ k : Fin (M+1), ∑ i, ‖(TwoGroupsCoherent.act k.val d n p h *ᵥ
        (Wref k.val d 0 *ᵥ extend x.val k) - Wref k.val d h *ᵥ extend x.val k) i‖ ^ 2) ≤
      Real.exp (-A*L)^2 * ∑ k, ∑ a, ‖extend x.val k a‖^2) :
    ‖result (by omega) (program n p h) x - basis (by omega) (Real.exp (-Real.pi*h)) x‖ ≤
      Real.exp (-A*L) := by sorry

theorem common_script (hA : 0 ≤ A) : ∃ B : ℝ, 0 < B ∧
    ∀ L : ℕ, 1 ≤ L → B ≤ L → ∃ n p : ℕ, Odd p ∧
      (program n p (-1)).length ≤ L^3 ∧ Inside (-1) (program n p (-1)) ∧
      ∀ {M d w : ℕ} [Nonempty (Fin d)], ∀ hd : 2 ≤ d,
        (M:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
        ∀ h ∈ Set.Icc (-1:ℝ) 0,
        Close (result (M:=M) (w:=w) (d:=d) (by omega)
          ((program n p (-1)).map (scale (-h))))
          (basis (by omega) (Real.exp (-Real.pi*h))) 0 (Real.exp (-A*L)) := by sorry

theorem finish (hd : 2 ≤ d) {l : List Query} {G : ℕ} {δ : ℝ}
    (hs : Close (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1) (result (by omega) l) G δ)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h))) 0 ε) :
    AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h)) G (δ+ε) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary Wide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 5, using the second change in the shared
capacity-M list. Apply the adjoint before changing the capacity. Only
the three Fourier calls use the boundary area d*v. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionBoundary
open Model NandCompiler RectShift
open AppendPort (column Change)
open GateBounds (narrow)

/-- The change acts on the original variable words of capacity M. -/
theorem decode_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
      Move (column (M:=M) (v:=v) hd t) (fun q => ket (path q))
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) := by sorry

/-- Retain both clocks, both masks, and the sparse lower paths.
The source width W is independent of the Fourier width w, which may
be chosen to equal v. -/
theorem projected_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      Move (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) := by sorry

/-- The same bound holds for the controlled decoder and its adjoint
after charging the physical cost of control. -/
theorem controlled_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      Controlled (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (22*(G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c))))
        (δ + Real.exp (-(A*L))) := by sorry

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 3 on the actual encoded upper columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler BitCircuit AppendInsert Matrix RectShift
open RowCut (Words)
open CutLaw (act act_apply)
open CutWidthProjection (Inputs)
open RectMiddle (front_sum front_smul)
variable {M r d h w v : ℕ} {t : ℝ}

open RowRecursionSplit (mergedBits split_superposition)
open RowRecursionBoundary (block_column)
open AlphabetMask (low mergePair pair_injective Pair)

def initial (hu : 1 ≤ r+d) (t : ℝ) (x : Source M r d h w) :=
  front (code (lowerClock (key (r+d) x))) (AppendPort.column hu t (restrict r d h x))

theorem pair_column (hu : 1 ≤ r+d) (ht : 0 < t) (s : Key M) (q : Inputs M (r+d) w) :
    (∑ z, splitWords M w r d t z q • ket (mergedBits hu (⟨s,z⟩ : Upper M r d))) =
      front (code (lowerClock s)) (AppendPort.column hu t q) := by sorry

theorem unsplit (hu : 1 ≤ r+d) (ht : 0 < t) (x : Source M r d h w) :
    (∑ i, upperWords M w r d h t i x • ket (mergedBits hu i)) = initial hu t x := by sorry

def start (hu : 1 ≤ r+d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • initial hu t x

theorem start_eq (hu : 1 ≤ r+d) (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    liftWords (mergedBits hu) (act (upperWords M w r d h t) ψ) = start hu t ψ := by sorry

theorem split_exact (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w : ℕ) :
    Reach (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (input (by omega) t) (2 * AppendRoute.fee M) := by sorry

theorem split_and_test (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w v : ℕ) :
    Reach (start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (tested (by omega) t v) (2 * AppendRoute.fee M + 5000*M*(Nat.clog 2 (M+1)+1)) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Path Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete physical wiring overhead for either side of Insert
fits in one ordinary routing allowance, including both stable scans. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace FourierSchur.RowRecursionPath
open AppendRoute (Reg size size_le)
open RowRecursionSplit (unitPrice readPrice)
open BitCircuit (width width_product width_function)
open PulseRoute (rankCost widthN stepCost)
open StableRouting (count)
variable {M N : ℕ}

theorem rank_le (hm : 1 ≤ M) :
    192*rankFee M ≤ 410000*(M*(Nat.clog 2 (M+1)+1)^3) := by sorry

theorem digit_le (M : ℕ) :
    unitPrice M ≤ 800*(Nat.clog 2 (M+1)+1)^3 := by sorry

theorem clockFee_le (hm : 1 ≤ M) (hn : N ≤ M) (d : ℕ) :
    clockFee M N d ≤ AppendRoute.fee M := by sorry

theorem fee_le (hm : 1 ≤ M) (hn : N ≤ M) (d : ℕ) : fee M N d ≤ AppendRoute.fee M := by sorry

end FourierSchur.RowRecursionPath

end
end

-- Half Physical Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify the coefficients used by each physical halving with the
narrow columns of the reference Hecke basis. The width promise applies
to either arm, with the other word retained. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.HalfPhysical
open Tableaux InitPromise InitLaunch HalfOverlap
open InitHalving (jump jump_injective)
open QuerySegmentsWidth PhaseLogCoherent PrefixCoordinates WordCasimir
open HeckeEncoding (Labels)
open InitCoherent (Length)
open SiteWidth
variable {M k d r v : ℕ}

theorem support_up (hr : r ≤ d) (x : Domain M r v) : support d v x.val := by sorry

def column (d : ℕ) (x : Domain M r v) (i : Length M) (p : Labels i.val d) :=
  coeff d x.val ⟨i,p⟩

theorem column_width (hr : r ≤ d) (x : Domain M r v) (i : Length M)
    (p : Labels i.val d) (h : v < width p.1.val) : column d x i p = 0 := by sorry

theorem column_norm (hr : r ≤ d) (x : Domain M r v) :
    (∑ i : Length M, ∑ p, ‖column d x i p‖^2) = 1 := by sorry

theorem column_eq (hr : r ≤ d) (x : Domain M r v) (i : Length M) (t : ℝ)
    (p : AlphabetMask.Pair i.val d) :
    (image M hr t *ᵥ coeff r x.val) ⟨i,p⟩ =
    (HeckeFactor.encode i.val d t *ᵥ column d x i) p := by sorry

theorem at_parameter (hr : r ≤ d) (x : Domain M r v) (i : Length M) (h : ℝ)
    (p : AlphabetMask.Pair i.val d) :
    (image M hr (Real.exp (-Real.pi*h)) *ᵥ coeff r x.val) ⟨i,p⟩ =
      (Wref i.val d h *ᵥ column d x i) p := by sorry

theorem both_arms (hr : r ≤ d) (x : Domain M r v) (i : Length M)
    (b : Bool) (y : Word i.val d) :
    Width v ((vec i.val d).symm fun z =>
      (image M hr 1 *ᵥ coeff r x.val) ⟨i,paired b y z⟩) := by sorry

end FourierSchur.HalfPhysical

end
end

-- Half Physical Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The initialization circuit followed by mask disposal on the
actual Fourier-support domain. Its estimate includes the rejected branch. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.HalfPhysical
open InitLaunch (Domain)
open InitSchedule InitCapacity
variable {M j d r v b B : ℕ} {L A C : ℝ}

def price (M b : ℕ) := InitCompiled.budget M b + 200000*M*(b+1)

theorem start (hm : 2 ≤ M) (hr : r ≤ M) (hd : M ≤ d) (hb : d+M ≤ 2^b)
    (hL : 1 ≤ L) (hf : fits M (precision A L) d) :
    Close (fun x : Domain M r v => InitWires.src x.val)
      (state (hm.trans hd) (hr.trans hd) 1) (price M b) (Real.exp (-A*L)/2) := by sorry

theorem price_bound (hm : 2 ≤ M) (hw : (b:ℝ)+1 ≤ factor A C * L) :
    (price M b : ℝ) ≤ 2*10^53*M*(factor A C * L)^20 := by sorry

theorem launch (hm : 2 ≤ M) (hr : 0 < r) (hrm : r ≤ M) (hb : 0 < B)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let d := r + Encoding.up r B
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size d j)) ∧ fits M q (size d J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A C * L ∧ size d J+M ≤ 2^b ∧
      ∃ hd : M ≤ size d J, Routed (fun x : Domain M r v => InitWires.src x.val)
        (state (hm.trans hd) (hrm.trans hd) 1) (2*10^53*M*(factor A C * L)^20)
        (Real.exp (-A*L)/2) := by sorry

end FourierSchur.HalfPhysical

end
end

-- Query Narrow Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Construct the actual controlled rows, including every intermediate
sector condition, before supplying any coefficient vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem cut_schedule {rows : List (List (Tile k d))}
    {zs : List (List (Wire (Sites k) (Fin d)))} {bs : List (Finset ℕ)}
    (hm : List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) bs zs)
    (hx : Data (2*k) d w L p r C D A h) (hc : Capacity k L p) :
    List.Forall₂ (fun xs W => Works w L p r A C (cut D xs) W ∧
        Protects (source k) Prod.fst w xs W) rows
      (zs.map fun zs => (zs.map Prod.snd).prod) := by sorry

theorem prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L p r A C y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by sorry

end FourierSchur.QueryNarrow

end
end

-- Interaction Layer Route Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Size of the complete physical bank and its two static wire maps. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryPhysical QueryCapacity BitCircuit
open QueryPulseThreshold (threshold digits base)
open QueryCapacityPack (Seq)
variable {M d p L t n r : ℕ} {A : ℝ}

theorem wire_bound {K : ℕ} (hK : 0 < K) (hp : p ≤ L^t)
    (hd : Nat.clog 2 d ≤ L^t) (hl : 0 < L) :
    wiresCount p K d ≤ K * (11 * L^t) := by sorry

theorem span_bound (l : List Slot) (hl : 0 < L) (hp : p ≤ L^t)
    (hs : ∀ g ∈ l, 0 < g.K ∧ Nat.clog 2 g.j ≤ L^t) :
    span p n l ≤ n + ((l.map Slot.key).map Prod.fst).sum * (11 * L^t) := by sorry

theorem table_bound (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) : span p n (table M {d}) ≤ n + M * L^(t+6) := by sorry

theorem routing_bound (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) (hn : n ≤ M * L^t) :
    (768 + 3 * (n + width (Seq (2*M) d) + (n + (n + width (Seq (2*M) d))))) +
      (768 + 3 * (n + width (Seq (2*M) d) + span p n (table M {d}))) +
      width (QueryPhysical.Raw (2*M) 0) ≤ M * L^(t+10) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Lens
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select each slot from an arbitrary superposition of complete rows.
Changing the selected word leaves all spectator bits invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical QueryCapacity
open NandCompiler (ket)
open GridFlagAux (turn pack_turn)
variable {n p M : ℕ} {g : Slot}

theorem table_nodup (M : ℕ) (sizes : Finset ℕ) : (table M sizes).Nodup := by sorry

abbrev SlotBits (p : ℕ) := ∀ g : Slot, Bits (g.width p)

def rows (p : ℕ) (u : SlotBits p) (z : Bits n) : (l : List Slot) → Bits (span p n l)
  | [] => z
  | g::l => pack (flat (g.width p) (span p n l)) (rows p u z l) (u g)

theorem rows_eq (u v : SlotBits p) (z : Bits n) (l : List Slot)
    (he : ∀ g ∈ l, u g = v g) : rows p u z l = rows p v z l := by sorry

theorem lens (p n : ℕ) {l : List Slot} (hd : l.Nodup) (hg : g ∈ l) :
    ∃ a, ∃ e : Model.Layout (span p n l) (g.width p) a,
      ∃ rest : SlotBits p → Bits n → Bits a,
        (∀ u z, rows p u z l = pack e (rest u z) (u g)) ∧
        (∀ u v z, (∀ h ∈ l, h ≠ g → u h = v h) → rest u z = rest v z) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Owner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assign one physical occurrence to each paired row. The two binary masks
and every non-padding digit are projections of the same sorted payload. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryScan (Input len pair pair_mem pair_eq_iff)
open QueryCapacityPack QueryCapacity
open Model (Bits)
variable {M w d t : ℕ} {z : Input (2*M) w} {g : Slot} {i k : Fin (2*M)}

def owner (z : Input (2*M) w) (g : Slot) (i : Fin (2*M)) : Prop :=
  pair z i = i ∧ address z i = (g.K,g.index)

def slotOf (z : Input (2*M) w) (α : Fin (2*M) → ℕ) (i : Fin (2*M)) : Slot :=
  ⟨box z i,α (pair z i),placeAt z i (box z i)⟩

theorem unique_owner (hz : ∀ x, len z x ≤ M) (hi : owner z g i) (hk : owner z g k) : i = k := by sorry

theorem get_owner (hz : ∀ x, len z x ≤ M) (α : Fin (2*M) → ℕ) (i : Fin (2*M)) :
    owner z (slotOf z α i) (pair z i) ∧ α (pair z i) = (slotOf z α i).j := by sorry

theorem belongs {sizes : Finset ℕ} (hz : ∀ x, len z x ≤ M) {α : Fin (2*M) → ℕ}
    (ha : ∀ x, α x ∈ sizes) (i : Fin (2*M)) : slotOf z α i ∈ table M sizes := by sorry

theorem owner_size (hz : ∀ x, len z x ≤ M) (hi : owner z g i) :
    g.K ∈ buckets M ∧ len z i ≤ g.K ∧ placeAt z i g.K = g.index := by sorry

def readCell (key : Seq (2*M) d → Input (2*M) w) (τ : Bits t) (u : Seq (2*M) d)
    (g : Slot) (p : Fin g.K) : CellPair (Nat.clog 2 d) :=
  if hk : g.K ∈ buckets M then
    if hq : g.index * stride g.K + p.val < CapacityCircuit.N (2*M)
    then cell key τ u hk ⟨_,hq⟩ else ((false,0),(false,0))
  else ((false,0),(false,0))

theorem read_owner {key : Seq (2*M) d → Input (2*M) w} {u : Seq (2*M) d}
    (τ : Bits t) (hz : ∀ x, len (key u) x ≤ M) (hi : owner (key u) g i) (p : Fin g.K) :
    readCell key τ u g p =
      ((mask (key u) i g.K false p,letter (key u) (digits u) i false p.val),
       (mask (key u) i g.K true p,letter (key u) (digits u) i true p.val)) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the quantum branch tag during a shared pulse. A second copy
allows the same wires to feed the clock register of every occupied slot. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model Control QueryPhysical BitCircuit
open QueryCapacityPack (Sector label embed Seq)
open InteractionLayerEvolve (Copies)
open SchurControl (store)
open NandCompiler (ket join)
variable {S X J : Type} [Fintype S] [DecidableEq S] [Fintype J]
  {n d m k f : ℕ} {τ : J → Bits n}

theorem keep {u : X → J → Space m} {v : X → J → Space k}
    (τ : J → Bits n)
    (h : Reach (fun a : X × J => u a.1 a.2) (fun a => v a.1 a.2) f) :
    Reach (fun x => store τ (u x)) (fun x => store τ (v x)) f := by sorry

def line (e : Fin k ≃ S) (t : Bits n) (v : Sector S d) :=
  ∑ y, v y • ket (join t (code (y ∘ e)))

def tagFee (k d n : ℕ) :=
  768 + 3 * (n + width (Seq k d) + (n + (n + width (Seq k d))))

theorem doubled (e : Fin k ≃ S) (τ : J → Bits n) (v : J → Sector S d) :
    store τ (fun j => line e (τ j) (v j)) =
      ∑ i : J × (S → Fin d), v i.1 i.2 • ket (join (τ i.1) (label e τ i)) := by sorry

theorem duplicate (e : Fin k ≃ S) (hτ : Function.Injective τ) (v : X → J → Sector S d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => store τ (fun j => line e (τ j) (v x j))) (tagFee k d n) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Share Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Shared slot schedules with different representations in every length.
The packet decomposition, multiplicity of its terms and signed times may
vary with the branch. The ordered list of slots is the same for all. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity
open CountVacuum (tensor)
open GridFlagAux (turn)
open InteractionLayerRoute (Packet BankData start finish span linear_head linear_tail
  tail_schedule table table_map)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank)
variable {n p D M d G R : ℕ} {X : Type} {δ : ℝ} {lib : Library}
  {I : X → Type} [∀ x, Fintype (I x)]

theorem simultaneous (p : ℕ) (s : X → Bool → ℝ) (hs : ∀ x b, |s x b| ≤ 1)
    (l : List InteractionLayerRoute.Slot) (u : ∀ x, BankData (I x)) (z : ∀ x, I x → Space n)
    (hu : ∀ x, ∀ g ∈ l, ∀ i, (u x g i).good D) (a : ∀ x, I x → ℂ) :
    Schedule p D (l.map InteractionLayerRoute.Slot.key)
      (fun x => ∑ i, a x i • start p (s x) (u x) (z x) l i)
      (fun x => ∑ i, a x i • finish p D (s x) (u x) (z x) l i) := by sorry

theorem grouped (hB : Bank lib p M d D G R δ) {sizes : Finset ℕ}
    (hc : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {J : X × Positive M → Type} [∀ x, Fintype (J x)]
    (s : X × Positive M → Bool → ℝ) (hs : ∀ x b, |s x b| ≤ 1)
    (u : ∀ x, BankData (J x)) (z : ∀ x, J x → Space n)
    (hu : ∀ x, ∀ g ∈ table M sizes, ∀ i, (u x g i).good D)
    (a : ∀ x, J x → ℂ) (vac : X → ℂ)
    (hn : ∀ i, ‖collect vac (fun x => ∑ r, a x r •
      start p (s x) (u x) (z x) (table M sizes) r) i‖ ≤ 1) :
    Paid lib
      (collect vac (fun x => ∑ r, a x r • start p (s x) (u x) (z x) (table M sizes) r))
      (collect vac (fun x => ∑ r, a x r • finish p D (s x) (u x) (z x) (table M sizes) r))
      (capBill M*G) (capBill M*G) (peak M D G) (accuracy p M d D δ) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Width Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical bucket, multiplicity and addresses for every positive length in a band. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset QueryCapacity PrefixCoordinates InteractionLayerRoute
open InteractionLayerLedger.Comb (Dyadic axisFor)
variable {k M n t d : ℕ} {r : Row (Sites k)} (h : Dyadic r t)
  (hl : r.n ≤ 2^n) (i : Fin (n+1)) (j : Fin (2^n))

include h
theorem quotient :
    (∀ a ∈ left hl r.A r.B i j, a.1 = r.b ∧ a.2.val / 2^(t+i.val) = 2*j.val) ∧
    (∀ a ∈ right hl r.A r.B i j, a.1 = r.b ∧ a.2.val / 2^(t+i.val) = 2*j.val+1) := by sorry

theorem capacity (hk : k ≤ M) :
    let P := left hl r.A r.B i j
    let Q := right hl r.A r.B i j
    let K := scale M (t+i.val)
    P.card ≤ K ∧ Q.card ≤ K ∧
    ((P ∪ Q).Nonempty → (⟨K,d,j.val⟩ : Slot) ∈ table M {d}) := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Evolve Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specializing the slot dynamics to a cut level. Physical letters have
their lower endpoint subtracted. A missing lane is always coded by zero. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel
open QueryCapacityPack (Sector)
variable {S : Type} [Fintype S] [DecidableEq S] {M K p d j m : ℕ}
    {rs : Layer S d} {r : Item S d}

def offset (m : ℕ) (l : Fin d) : Fin (interval m l).card ↪ Fin d where
  toFun u := ⟨(window m l).1 + u.val,by
    have h := u.isLt
    have he := interval_card m l
    have := window_bound m l
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem map_offset (m : ℕ) (l : Fin d) : univ.map (offset m l) = interval m l := by sorry

theorem cut_arms (e : Fin (2*M) ≃ S) (x : S → Fin d) (i : Fin (2*M))
    (hl : Level m rs) (hs : Static rs) (hr : r ∈ rs) (hi : Hit e (x ∘ e) i r) :
    Arms (encode e rs m (x ∘ e)) i e x r.1.A r.1.B r.1.I := by sorry

def origin (m : ℕ) (l : Fin d) : Fin (interval m l).card :=
  ⟨0,Finset.card_pos.mpr ⟨l,mem_self m l⟩⟩

def cutChart (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ) (x : S → Fin d) (i : Fin (2*M))
    (K : ℕ) :=
  chart (encode e rs m (x ∘ e)) i e K (offset m (x (e i))) x (origin m (x (e i)))

theorem cut_pulse (e : Fin (2*M) ≃ S) (x : S → Fin d) (i : Fin (2*M))
    (hl : Level m rs) (hs : Static rs) (hr : r ∈ rs) (hi : Hit e (x ∘ e) i r)
    (hK : QueryScan.len (encode e rs m (x ∘ e)) i ≤ K)
    {o : S → Bool} {a b : Bool} (ha : ∀ l ∈ r.1.A, o l = a) (hb : ∀ l ∈ r.1.B, o l = b)
    (t : ElementaryFixed.W p) (D : ℕ) (s : ℝ) (v : Sector S d) :
    let c := cutChart e rs m x i K
    c.slice (QueryPrecision.evolution (MixedConnection.coupling o r.1.A r.1.B r.1.I) D s v) =
      InteractionLayerLayout.act D (control (encode e rs m (x ∘ e)) i K t (a ^^ b))
        (if a ^^ b then -s else s) (c.slice v) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Evolve Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static scan keys for a rotation. All letters of every participating
site are transported. Unused sites receive distinct singleton keys. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryCapacity
open PrefixCoordinates (Sites)
open QueryScan (Input len freq)
variable {M n d : ℕ} (e : Fin (2*M) ≃ Sites M)
    (P Q : Fin n → Finset (Sites M))

def owner (s : Fin (2*M)) : Fin n ⊕ Fin (2*M) :=
  if h : ∃ l, e s ∈ P l ∪ Q l then .inl h.choose else .inr s

def rotationKey : Input (2*M) (BitCircuit.width (Fin (n+2*M))) :=
  fun s => (RectMark.addr (finSumFinEquiv (owner e P Q s)),decide (∃ l, e s ∈ Q l))

theorem owner_id (s t : Fin (2*M)) :
    (rotationKey e P Q s).1 = (rotationKey e P Q t).1 ↔ owner e P Q s = owner e P Q t := by sorry

variable {P Q}
def Separated (P Q : Fin n → Finset (Sites M)) : Prop :=
  Pairwise fun i j => Disjoint (P i ∪ Q i) (P j ∪ Q j)

theorem Separated.unique (h : Separated P Q) {l r : Fin n} {s : Sites M}
    (hl : s ∈ P l ∪ Q l) (hr : s ∈ P r ∪ Q r) : l = r := by sorry

theorem owner_iff (h : Separated P Q) (s : Fin (2*M)) (l : Fin n) :
    owner e P Q s = Sum.inl l ↔ e s ∈ P l ∪ Q l := by sorry

theorem rotation_arms (h : Separated P Q) (hd : ∀ l, Disjoint (P l) (Q l))
    {i : Fin (2*M)} {l : Fin n} (hi : e i ∈ P l ∪ Q l) (x : Sites M → Fin d) :
    Arms (rotationKey e P Q) i e x (P l) (Q l) univ := by sorry

theorem rotation_bound {b : Bool} (he : ∀ l, P l ∪ Q l ⊆ zone M b) (i : Fin (2*M)) :
    len (rotationKey e P Q) i ≤ M := by sorry

variable {b : Bool}

def rects (P Q : Fin n → Finset (Sites M)) (d : ℕ) (l : Fin n) :
    Rect (Sites M) (Fin d) := ⟨P l,Q l,univ⟩

theorem separated (h : Pulse (rects P Q d)) (blank : Fin d) : Separated P Q := by sorry

theorem color (he : ∀ l, P l ∪ Q l ⊆ zone M b) (l : Fin n) :
    (∀ s ∈ P l, s.1 = b) ∧ (∀ s ∈ Q l, s.1 = b) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Width Arms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual masks, with arbitrary time and transpose controls, on both arms. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryScan QueryPhysical WordCasimir BlockWidth InteractionLayerRoute
variable {S : Type} [DecidableEq S] [Fintype S] {M K w d j D T : ℕ}
    {z : Input (2*M) w} {i : Fin (2*M)} {e : Fin (2*M) ≃ S}
    {α : Fin j ↪ Fin d} {x : S → Fin d} {A B : Finset S} {I : Finset (Fin d)}

theorem Arms.good (h : Arms z i e x A B I) (hI : univ.map α = I)
    (hK : len z i ≤ K) (hd : Disjoint A B) (u : Fin j) (neg : Bool) (hw : T ≤ D)
    {v : V (2*M) d} (hA : Bound (A.map e.symm.toEmbedding) T v)
    (hB : Bound (B.map e.symm.toEmbedding) T v) :
    Packet.good D ⟨neg,mask z i K false,mask z i K true,
      (chart z i e K α x u).slice (QueryFlow.physical e v)⟩ := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Digits Induction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concatenate the physical QFT induction, sharing the same ancillary
bank at successive levels. All estimates hold on coherent input vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallDigits
open Model SmallCycleControl
open SmallLayer (Vec before)
open SmallGrowth (costLayer spaceLayer errorLayer)
open SmallCornersBits (cap)
open scoped Classical
variable {k N G L p : ℕ} {δ : ℝ}

theorem discard (h : SmallGrowth.Implements k N G δ) :
    Runs (fun x => SmallLayer.first k x) (fun x => SmallLayer.fourier (k+1) x)
      (fun x => ‖x‖) N (G + wires k) δ := by sorry

theorem layer (hk : 0 < k) (L p : ℕ) (h : cap k ≤ 2^L) :
    Runs (fun x => SmallLayer.first k x) (fun x => SmallLayer.fourier (k+1) x)
      (fun x => ‖x‖) (spaceLayer k L p) (costLayer k L p + wires k) (errorLayer k L p) := by sorry

def Fourier (k N G : ℕ) (δ : ℝ) :=
  Runs (@input k) (fun x => SmallLayer.fourier k x) (fun x => ‖x‖) N G δ

theorem lift_child (h : Fourier (k+1) N G δ) (hδ : 0 ≤ δ) :
    Runs (@input (k+2)) (fun x => SmallLayer.first (k+1) x) (fun x => ‖x‖)
      (registers (k+1)+N) G δ := by sorry

def space (L p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => max (registers (k+1)+space L p (k+1)) (spaceLayer (k+1) L p)

def cost (L p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => cost L p (k+1) + (costLayer (k+1) L p + wires (k+1))

def loss (L p : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k+2 => loss L p (k+1) + errorLayer (k+1) L p

theorem loss_nonneg (L p : ℕ) (k : ℕ) : 0 ≤ loss L p (k+1) := by sorry

theorem induction_circuit (k L p : ℕ) (h : ∀ j ≤ k, cap j ≤ 2^L) :
    Fourier (k+1) (space L p (k+1)) (cost L p (k+1)) (loss L p (k+1)) := by sorry

end FourierSchur.SmallDigits

end
end

-- Small Cost Poly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One polynomial for every precision-dependent primitive. In the
space estimate the path storage will use log n, not the precision. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize Polynomial
open SmallValid (bits blocks)
open LabelConversion (digits)
variable {k L n : ℕ}

theorem eval_mono (P : Polynomial ℕ) {p q : ℕ} (h : p ≤ q) : P.eval p ≤ P.eval q := by sorry

theorem compose_poly {f : ℕ → ℕ} (P : Polynomial ℕ) (hf : IsPolynomial f) :
    IsPolynomial (fun i => P.eval (f i)) := by sorry

def tag (L : ℕ) := 192*((0+(2+0+(4*L+5)))+(0+2))+3*((L+1)+(L+1))
def prep (L : ℕ) := 1000000*(L+3)^3
def pulse (L : ℕ) :=
  tag L + 22*(prep L + YoungRotation.B.eval (L+2+(L+1)) + prep L) + tag L

theorem pulse_poly : IsPolynomial pulse := by sorry

theorem pulse_bound (h : digits k ≤ L) : SmallCycleControl.budget k L ≤ pulse L := by sorry

def block (L : ℕ) := (L+1)^3
def span (L : ℕ) := 6*(L+1) + 4*block L^2*(L+1)
def poly (L : ℕ) :=
  1+(L+1)+block L+span L+block L^2*span L+buffer L^2+columns L+pulse L

theorem polynomial : IsPolynomial poly := by sorry

def memory (n L : ℕ) := n*(bits n + 1) + poly L
def work (n L : ℕ) := n*poly L

theorem covered (L : ℕ) :
    L+1 ≤ poly L ∧ block L ≤ poly L ∧ span L ≤ poly L ∧
    block L^2*span L ≤ poly L ∧ buffer L^2 ≤ poly L ∧ columns L ≤ poly L ∧ pulse L ≤ poly L := by sorry

end FourierSchur.SmallCost

end
end

-- Discrete Gaussian Arithmetic Score
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A rational approximation of the sine for the specified number of reflections. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits ElementarySeries
open scoped Real

def denom (b : ℕ) : ℝ := 4 * (2:ℝ)^(b+1) + 2

def sineHat (b p : ℕ) : ℝ :=
  (expPoly (expTerms p 5) Complex.I Complex.imLm).eval (piHat p / denom b)

theorem sine_exact {α : Type} [Data α] {b p : α → ℕ} (hb : Small b) (hp : Small p) :
    Exact (fun a => sineHat (b a) (p a)) := by sorry

theorem sine_error (b p : ℕ) :
    |sineHat b p - Real.sin (π / denom b)| ≤ 2 * ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Effective amplitude calibration with a single precision parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits
open scoped Real

def gain (b : ℕ) : ℝ := Real.sin (π / denom b) * 2^b * √(√2)

def gainHat (b p : ℕ) : ℝ :=
  sineHat b (p+b+4) * 2^b * rootHat (p+b+4)

theorem gain_exact {α : Type} [Data α] {b p : α → ℕ} (hb : Small b) (hp : Small p) :
    Exact (fun a => gainHat (b a) (p a)) := by sorry

theorem pair_error (b p : ℕ) :
    |sineHat b p * rootHat p - Real.sin (π / denom b) * √(√2)| ≤
      16 * ((2:ℝ)^p)⁻¹ := by sorry

theorem gain_error (b p : ℕ) : |gainHat b p - gain b| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem gain_bound (b : ℕ) : |gain b| ≤ 2 / 3 := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Exact signed cell coefficients and their binary coefficient-table generator. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits GridGaussian Finset Polynomial

variable {α : Type} [Data α] {c j p w : α → ℕ} {θ : α → ℝ}

def entries (c : ℕ) : ℕ := 2*terms (c+4) 0 + 1
def upperPi (c : ℕ) : ℝ := piHat (2*c+16) + tolerance (2*c+16)

theorem terms_small (hc : Small c) : Small (fun a => terms (c a) 0) := by sorry

theorem entries_small (hc : Small c) : Small (fun a => entries (c a)) := by sorry

theorem upper_exact (hc : Small c) : Exact (fun a => upperPi (c a)) := by sorry

theorem term_exact (hc : Small c) (hj : Small j) (hθ : Exact θ) :
    Exact (fun a => term (c a) (j a) (θ a)) := by sorry

theorem shape_coeffs (hc : Small c) (hθ : Exact θ) :
    Coeffs (fun a => shape (c a) (θ a)) := by sorry

theorem shape_table (hc : Small c) (hw : Small w) (hp : Small p) :
    Fast (fun a => table (w a) (entries (c a)) (p a) 1 (shape (c a) (upperPi (c a)))) := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Signed threshold quantization. The integer cut is clipped at both
ends, so out-of-range arithmetic error costs no extra factor. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic

def cut (p : ℕ) (z : ℝ) : ℕ := min (2^(p+1)) ⌊(z+1)*2^p⌋₊

def mean (p k : ℕ) : ℝ := (2*k-(2:ℝ)^(p+1))/2^(p+1)

theorem cut_le (p : ℕ) (z : ℝ) : cut p z ≤ 2^(p+1) := by sorry

theorem mean_eq (p k : ℕ) : mean p k = (k:ℝ)/2^p - 1 := by sorry

theorem cut_lt {p y : ℕ} (hy : y < 2^(p+1)) (z : ℝ) :
    y < cut p z ↔ (y:ℝ) + 1 ≤ (z+1)*2^p := by sorry

theorem cut_error (p : ℕ) {z a ε : ℝ} (ha : |a| ≤ 1) (hz : |z-a| ≤ ε) :
    |mean p (cut p z) - a| ≤ ε + ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

/-! The actual polynomial and threshold predicate. All widths, precision
counters and coefficients are shared across the entire superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits GridGaussian Polynomial
open ElementaryPolynomial (evaluate precision)
open ElementaryFixed (val)
open DiscreteGaussianError (Within radius)

def scaled (c b p : ℕ) : Polynomial ℝ :=
  C (gainHat b (p+2)) * shape c (upperPi c)

def score {w : ℕ} (c b p : ℕ) (x : BitVec w) : ℝ :=
  if Within c x.toInt then val (evaluate w (entries c) p 2 (scaled c b p) x) else 0

def threshold {w : ℕ} (c b p : ℕ) (x : BitVec w) := cut p (score c b p x)

def wanted (c b : ℕ) (t : ℤ) : ℝ :=
  if Within c t then gain b * (shape c (upperPi c)).eval (t:ℝ) else 0

theorem scaled_degree (c b p : ℕ) : (scaled c b p).natDegree < entries c := by sorry

theorem scaled_coeffs {α : Type} [Data α] {c b p : α → ℕ}
    (hc : Small c) (hb : Small b) (hp : Small p) :
    Coeffs (fun a => scaled (c a) (b a) (p a)) := by sorry

theorem scaled_table {α : Type} [Data α] {c b p w : α → ℕ}
    (hc : Small c) (hb : Small b) (hp : Small p) (hw : Small w) :
    Fast (fun a => table (w a) (entries (c a)) (p a) 2 (scaled (c a) (b a) (p a))) := by sorry

theorem radius_fast {α : Type} [Data α] {c : α → ℕ} (hc : Small c) :
    Fast (fun a => DiscreteGaussianError.radius (c a)) := by sorry

theorem wanted_bound {c b : ℕ} {t : ℤ}
    (ht : Within c t → |(shape c (upperPi c)).eval (t:ℝ)| ≤ 3/2) :
    |wanted c b t| ≤ 1 := by sorry

theorem score_error {w : ℕ} (c b p : ℕ) (x : BitVec w)
    (ht : Within c x.toInt → |(shape c (upperPi c)).eval (x.toInt:ℝ)| ≤ 3/2) :
    |score c b p x - wanted c b x.toInt| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem threshold_error {w : ℕ} (c b p : ℕ) (x : BitVec w)
    (ht : Within c x.toInt → |(shape c (upperPi c)).eval (x.toInt:ℝ)| ≤ 3/2) :
    |mean p (threshold c b p x) - wanted c b x.toInt| ≤ 2 * ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

/-! Print the rational hardware table from the original binary input.
One machine takes the full precision request on the ordinary Definition 2.1
tape. The running-time argument spends the circuit length on the index c. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open DiscreteGaussianError (radius)
open Polynomial (X eval_X)

def time (q : ℕ × ℕ) := q.1 + q.2 + (parameters.encode q.1).length

theorem index_writes : Writes time (query parameters)
    (fun q => code (Ix.mk q.1)) := by sorry

def digits (c : ℕ) := 3*c+10

def packet (c b w : ℕ) :=
  (DiscreteGaussianError.radius c,table w (entries c) (digits c) 2 (scaled c b (digits c)))

theorem packet_fast {α : Type} [Data α] {c b w : α → ℕ}
    (hc : Small c) (hb : Small b) (hw : Small w) :
    Fast (fun a => packet (c a) (b a) (w a)) := by sorry

theorem packet_writes {b w : ℕ → ℕ} (hb : Small (fun i : Ix => b i.val))
    (hw : Small (fun i : Ix => w i.val)) :
    Writes time (query parameters) (fun q => code (packet q.1 (b q.1) (w q.1))) := by sorry

theorem packet_charged {b w d : ℕ → ℕ} {C : ∀ c, Model.Circuit (d c)}
    (hb : Small (fun i : Ix => b i.val)) (hw : Small (fun i : Ix => w i.val))
    (hc : ∀ c, c ≤ (C c).length) :
    Writes (charge parameters C) (query parameters)
      (fun q => code (packet q.1 (b q.1) (w q.1))) := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

/-! The signed threshold is a single fixed-width signed comparison. The
first operand is a zero extension and offset, the second an arithmetic shift. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open ElementaryFixed (W val)
open BitCircuit (HasCost)
variable {p d : ℕ}

def offset (d : ℕ) (y : BitVec (p+1)) : W d :=
  y.setWidth (2*d+4) + BitVec.ofInt _ (-(2:ℤ)^p)

theorem offset_value (hd : p ≤ d) (y : BitVec (p+1)) :
    (offset d y).toInt = (y.toNat:ℤ) - 2^p := by sorry

theorem compare_iff (hd : p ≤ d) (y : BitVec (p+1)) (z : W d) :
    y.toNat < cut p (val z) ↔ (offset d y).toInt < (z.sshiftRight (d-p)).toInt := by sorry

def compareFee (d : ℕ) : ℕ :=
  4*(2*d+4)+7 + (8*(2*d+4+1)^2 + ((2*d+4)*2+2))

theorem compare_cost (hd : p ≤ d) :
    HasCost (fun x : BitVec (p+1) × W d => decide (x.1.toNat < cut p (val x.2)))
      (compareFee d) := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

/-! An explicit Boolean resource bound for the complete comparison on one
signed cell and an independent unsigned threshold register. The support
test is two integer comparisons even when the window exceeds the input. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open ElementaryFixed (W val)
open ElementaryPolynomial (precision gates evaluate eval_cost)
open BitCircuit (HasCost)
open DiscreteGaussianError (Within radius)
variable {w : ℕ}

def windowFee (w : ℕ) := 2*(2+(4*(w+2)+7))+1

theorem window_cost (c : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => decide (Within c x.toInt)) (windowFee w) := by sorry

def prec (w c p : ℕ) := precision w (entries c) p 2

def kept (c b p : ℕ) (x : BitVec w) : W (prec w c p) :=
  if decide (Within c x.toInt) then evaluate w (entries c) p 2 (scaled c b p) x else 0

def keepFee (w c p : ℕ) :=
  windowFee w + (gates w (entries c) p 2+2) + (2*prec w c p+4)*3

theorem kept_cost (c b p : ℕ) (hw : 1 ≤ w) : HasCost (kept (w:=w) c b p) (keepFee w c p) := by sorry

theorem kept_value (c b p : ℕ) (x : BitVec w) : val (kept c b p x) = score c b p x := by sorry

def fee (w c p : ℕ) := keepFee w c p + compareFee (prec w c p)

theorem threshold_cost (c b p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : BitVec w × BitVec (p+1) => decide (z.2.toNat < threshold c b p z.1))
      (fee w c p) := by sorry

end FourierSchur.DiscreteGaussianArithmetic
end

end
