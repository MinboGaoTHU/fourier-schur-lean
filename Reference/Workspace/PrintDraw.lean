import Reference.CollectiveSwaps.Paths
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Arithmetic.ConditionalProbabilities

-- Main Space Print Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Flattening variable-width programs. Each primitive instruction has a
binary key, an adjoint bit and a wire offset. The semantic invariant is
stable under every enclosing placement that acts by translation on the
active wires. Spectator order is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model Control SmallUniform EffectiveLibraryBits
open TransformReduction (Machine Box data widths)
open RowCircuitGenerator (Address gates lineGate block)
open InteractionLayerNext (chain Printed)
open InteractionLayerNext.Rows (directed)
open RecursiveCompiler (leave leave_printed)
variable {A : Machine} {l r : List Address} {u v : Box} {N : ℕ}

def positioned (A : Machine) : Machine :=
  fun z => leave z.unpair.2 (A z.unpair.1)

theorem positioned_printed (h : Printed A) : Printed (positioned A) := by sorry

def shift (q : ℕ) (a : Address) : Address := (a.1,a.2.1,q+a.2.2)
def invert (a : Address) : Address := (a.1,!a.2.1,a.2.2)
def backward (l : List Address) := l.reverse.map invert
def issue (q : ℕ) (a : Address) : Address :=
  (Nat.pair a.1 (q+a.2.2),a.2.1,0)
def cells (A : Machine) (N q : ℕ) (l : List Address) :=
  block (data (positioned A)) N (l.map (issue q))

def size (A : Machine) (a : Address) := a.2.2+(A a.1).1

theorem issue_size (A : Machine) (a : Address) (q : ℕ) :
    widths (positioned A) (issue q a).1 = q+size A a := by sorry

theorem nested {n m a b : ℕ} (e : Layout N n a) (f : Layout n m b)
    (c : Circuit m) : run (place e (place f c)) = run (place (nest e f) c) := by sorry

theorem run_same {n a b : ℕ} (e : Layout N n a) (f : Layout N n b)
    (h : ∀ i, (e (.inl i)).val = (f (.inl i)).val) (c : Circuit n) :
    run (place e c) = run (place f c) := by sorry

theorem issue_head (A : Machine) (i q : ℕ) {a : ℕ}
    (e : Layout N (A i).1 a) (h : q + (A i).1 ≤ N)
    (ho : ∀ j, (e (.inl j)).val = q + j.val) :
    run (cells A N q [(i,false,0)]) = run (place e (A i).2) := by sorry

structure Draws (A : Machine) (l : List Address) (u : Box) : Prop where
  fits : ∀ a ∈ l, size A a ≤ u.1
  full : ∃ a ∈ l, size A a = u.1
  length : u.2.length = (l.map (fun a => (A a.1).2.length)).sum
  run_eq : ∀ {N b : ℕ} (q : ℕ) (e : Layout N u.1 b), q+u.1 ≤ N →
    (∀ i, (e (.inl i)).val = q+i.val) → run (cells A N q l) = run (place e u.2)

theorem draw (A : Machine) (i : ℕ) : Draws A [(i,false,0)] (A i) := by sorry

namespace Draws
theorem thenDo (hl : Draws A l u) (hr : Draws A r v) :
    Draws A (l++r) (chain u v) := by sorry

theorem carried (hl : Draws A l u) (p : ℕ) :
    Draws A (l.map (shift p)) (leave p u) := by sorry

end Draws
end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Execution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Public binary input, actual physical circuit, and its complete
ordered call trace, before unused wires are removed. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock valid eps)
open TransformReduction (Machine)
open RowEncoding (Lock names count)
open SmallUniform (targetCost)
open Recursion (weight)

def Whole (T : Machine) (K e : ℕ) (p : ℝ) :=
  ∃ (N : Instance → ℕ) (U : ∀ x, Circuit (N x)) (c : ℕ) (J b : ℝ),
    0 < J ∧ 0 < b ∧ Generation.Uniform params N U ∧
    ∀ x : Instance, valid x →
      let Q := GateBounds.narrow Main.data x.1 x.2.1
      ∃ h : Q.wires ≤ N x, ∃ k : ℕ,
        Billed (Extended (Lock T)) (U x) k (names K x true) ∧
        (k:ℝ) ≤ 2*(x.1:ℝ) + count (clock K x) x.1 e c ∧
        (U x).length ≥ x.1 ∧
        ((U x).length:ℝ) ≤ targetCost (weight p) J b x ∧
        ∀ y z, Q.valid y z → ‖y‖ = 1 →
          ‖run (U x) (ReachPad h y) - ReachPad h z‖ ≤ eps x

end FourierSchur.MainSpacePrint

end
end

-- Recursive Transform Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Forward and reverse traversal of the physical shift calls in Algorithm 5.1.
The machine state distinguishes unfinished Fourier requests from completed
shift requests. Reversal acts on the order and on each orientation bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RowCircuitGenerator (Ticket)
open RecursionNodePrint (usable usable_iff Mark done pair)
open RowHalvingPrint (Token decode)
open RowEncoding.Driver (Item keys codebook item stream trace)
open RecursionNode (Site program sites convertPair fourierChildren)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)
open RowRecursionLedger (triple)
open EffectiveLibraryBits A2TM TMList
variable {L m W A d : ℕ}

abbrev Payload := Bool × Ix × Ix × Ix × Ticket
abbrev Cell := Bool × Payload
def request (m W A : ℕ) : Payload := (true,⟨m⟩,⟨W⟩,⟨A⟩,default)
def leaf (t : Ticket) : Payload := (false,⟨0⟩,⟨0⟩,⟨0⟩,t)
def flip (x : Cell) : Cell := (!x.1,x.2)
def turn (l : List Cell) := l.reverse.map flip

theorem flip_flip (x : Cell) : flip (flip x) = x := by sorry

theorem turn_turn (xs : List Cell) : turn (turn xs) = xs := by sorry

theorem turn_append (xs ys : List Cell) : turn (xs ++ ys) = turn ys ++ turn xs := by sorry

def showOne (f : Payload → List ℕ) (x : Cell) :=
  if x.1 then (f x.2).reverse else f x.2

def showAll (f : Payload → List ℕ) (xs : List Cell) := xs.flatMap (showOne f)
variable {f : Payload → List ℕ}

theorem show_single (f : Payload → List ℕ) (x : Cell) : showAll f [x] = showOne f x := by sorry

theorem show_append (f : Payload → List ℕ) (xs ys : List Cell) :
    showAll f (xs ++ ys) = showAll f xs ++ showAll f ys := by sorry

theorem show_turn (f : Payload → List ℕ) (xs : List Cell) :
    showAll f (turn xs) = (showAll f xs).reverse := by sorry

def address (A : ℕ) (x : Token) : Cell := (x.1.2.2.2,leaf (x,A+4))
def child (m W A u : ℕ) := request (min m u) (min W u) (A+7)
def packet (p : Payload) : List Cell := [(true,p),(false,p),(true,p)]
def unfoldSite (L m W A : ℕ) (b : Bool) (ks : List Token) : Site → List Cell
  | .small | .leaf _ _ => []
  | .extend u s v =>
    if u = 0 then [] else
    ks.map (address A) ++ if b then [] else
      turn (packet (child m W A (boundary L (cap m s v) u v)))
  | .perm r v inv =>
    let M := cap m r v
    let n := ks.length-2
    let l := (ks.take n).map (address A) ++
      turn (packet (child m W A (rect L M r v))) ++
      packet (child m W A (boundary L M r v)) ++ (ks.drop n).map (address A)
    if inv then turn l else l

def expandItem (L m W A : ℕ) (x : Item) :=
  turn (unfoldSite L m W A x.1.2 x.2.vals x.1.1)
def body (L m W A : ℕ) := (codebook L m W A true).flatMap (expandItem L m W A)
def act (L : ℕ) (p : Payload) : List Cell :=
  if p.1 then body L p.2.1.val p.2.2.1.val p.2.2.2.1.val else [(false,p)]
def step (L : ℕ) (x : Cell) : List Cell :=
  if x.1 then turn (act L x.2) else act L x.2

theorem show_packet (f : Payload → List ℕ) (p : Payload) :
    showAll f (packet p) = triple (f p) := by sorry

def Valid (L m W : ℕ) (q : Site) : Prop :=
  (∃ s v, q = .extend 0 s v) ∨ q.Valid L m W

theorem valid_trace {s v : ℕ} (h : ∀ q ∈ sites L m d s v, q.Valid L m W) :
    ∀ z ∈ trace L m d s v, Valid L m W z.1 := by sorry

theorem valid_stream (hu : usable L m W) : ∀ z ∈ stream L m W, Valid L m W z.1 := by sorry

open TransformReduction (tokenOf token_decode ticket_form)
open RowHalvingPaid (emit)
open RowEncoding.Driver (both_halves)

theorem tokens_exact (hu : usable L m W) (A : ℕ) {x : Item}
    (hx : x ∈ codebook L m W A true) :
    ∀ z ∈ x.2.vals, tokenOf L (decode z) = z := by sorry

def localCall (f : Payload → List ℕ) (L A : ℕ) (a : RowHalvingScale.Call) :=
  f (leaf (tokenOf L a,A+4))
def subCall (f : Payload → List ℕ) (m W A u v : ℕ) := f (request (min m u) (min W v) (A+7))

theorem show_keys (f : Payload → List ℕ) (A : ℕ) {xs : List Token}
    (h : ∀ z ∈ xs, tokenOf L (decode z) = z) :
    showAll f (xs.map (address A)) = (xs.map decode).flatMap (emit (localCall f L A)) := by sorry

theorem show_item (f : Payload → List ℕ) (hu : usable L m W) {x : Item}
    (hx : x ∈ codebook L m W A true) :
    showAll f (expandItem L m W A x) =
      (RowEncoding.Driver.readKey L m W (localCall f L A) (subCall f m W A) x).reverse := by sorry

theorem show_body (f : Payload → List ℕ) (hu : usable L m W) (A : ℕ) :
    showAll f (body L m W A) =
      RowEncoding.forward L m W A (localCall f L A) (subCall f m W A) := by sorry

end FourierSchur.RecursiveTransform

/-! Binary-TM implementations of the two-sided cut, the four site
alternatives and the parallel substitution of one layer of requests. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RowCircuitGenerator (Ticket)
open RecursionNodePrint (usable usable_iff Mark done pair)
open RowHalvingPrint (Token decode)
open RowEncoding.Driver (Item keys codebook item stream trace)
open RecursionNode (Site program sites convertPair fourierChildren)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)
open RowRecursionLedger (triple)
open EffectiveLibraryBits A2TM TMList
variable {L m W A d : ℕ}

open RecursionNodePrint (single_fast append_fast least_fast select_site)
open SmallUniform (nprod small_of_cap)
open EffectiveLibraryBinary (nat_eq)
section
variable {α : Type} [Data α] {L m W A : α → ℕ}

theorem turn_fast {xs : α → List Cell} (h : Fast (fun a => Rows.mk (xs a))) :
    Fast (fun a => Rows.mk (turn (xs a))) := by sorry

theorem prefix_fast {xs : α → List Token} (h : Fast (fun a => Rows.mk (xs a))) :
    Fast (fun a => Rows.mk ((xs a).take ((xs a).length-2))) := by sorry

theorem suffix_fast {xs : α → List Token} (h : Fast (fun a => Rows.mk (xs a))) :
    Fast (fun a => Rows.mk ((xs a).drop ((xs a).length-2))) := by sorry

theorem addresses_fast {xs : α → List Token} (ha : Fast A)
    (h : Fast (fun a => Rows.mk (xs a))) :
    Fast (fun a => Rows.mk ((xs a).map (address (A a)))) := by sorry

theorem req_fast (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun a => request (m a) (W a) (A a)) := by sorry

theorem packet_fast (hm : Small m) (hw : Small W) (ha : Small A)
    {u : α → ℕ} (hu : Fast u) :
    Fast (fun a => Rows.mk (packet (child (m a) (W a) (A a) (u a)))) := by sorry

theorem unfoldSite_fast (hl : Fast L) (hm : Small m) (hw : Small W) (ha : Small A)
    {b : α → Bool} {ks : α → List Token} {q : α → Site}
    (hb : Fast b) (hk : Fast (fun a => Rows.mk (ks a))) (hq : Fast q) :
    Fast (fun a => Rows.mk (unfoldSite (L a) (m a) (W a) (A a) (b a) (ks a) (q a))) := by sorry

theorem body_fast (hl : Small L) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun a => Rows.mk (body (L a) (m a) (W a) (A a))) := by sorry

theorem step_fast (hl : Small L) {x : α → Cell} (hx : Fast x) :
    Fast (fun a => Rows.mk (step (L a) (x a))) := by sorry

end
end FourierSchur.RecursiveTransform

/-! The list substitution performs exactly the nested physical readback,
including the ordered list of every represented gate segment and its reverse. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RowCircuitGenerator (Ticket)
open RecursionNodePrint (usable usable_iff Mark done pair)
open RowHalvingPrint (Token decode)
open RowEncoding.Driver (Item keys codebook item stream trace)
open RecursionNode (Site program sites convertPair fourierChildren)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)
open RowRecursionLedger (triple)
open EffectiveLibraryBits A2TM TMList
variable {L m W A d : ℕ}

open RowEncoding (Ports flips history traffic inverseLog ports promote)
open RecursionNodePrint (sweep first spread empty freeze child_usable)
open RowEncoding.Driver (readTree Sound block inventory inventory_next)

theorem congr_history {s v : ℕ} {P Q : Ports}
    (h : ∀ q ∈ sites L m d s v, P q = Q q) :
    history P L m d s v = history Q L m d s v := by sorry

theorem congr_forward {F G : ℕ → ℕ → List ℕ}
    (h : ∀ i ∈ fourierChildren L m W, F i.1 i.2 = G i.1 i.2)
    (T : RowHalvingScale.Call → List ℕ) (A : ℕ) :
    RowEncoding.forward L m W A T F = RowEncoding.forward L m W A T G := by sorry

def runCell (L d : ℕ) (p : Payload) := sweep (step L) d [(false,p)]

theorem step_flip (L : ℕ) (x : Cell) : step L (flip x) = turn (step L x) := by sorry

theorem advance_turn (L : ℕ) (xs : List Cell) :
    (turn xs).flatMap (step L) = turn (xs.flatMap (step L)) := by sorry

theorem sweep_turn (L d : ℕ) (xs : List Cell) :
    sweep (step L) d (turn xs) = turn (sweep (step L) d xs) := by sorry

theorem run_leaf (L d : ℕ) (t : Ticket) : runCell L d (leaf t) = [(false,leaf t)] := by sorry

theorem run_request (L d m W A : ℕ) :
    runCell L (d+1) (request m W A) = sweep (step L) d (body L m W A) := by sorry

theorem show_sweep (L d : ℕ) (f : Payload → List ℕ) (xs : List Cell) :
    showAll f (sweep (step L) d xs) =
      showAll (fun p => showAll f (runCell L d p)) xs := by sorry

def value (ts : Ticket → List ℕ) (p : Payload) :=
  if p.1 then [] else ts p.2.2.2.2

theorem read_forward (hu : usable L m W) {xs : List RowEncoding.Driver.Block}
    (hs : Sound L xs) (hsub : inventory L d m W A ⊆ xs) (ts : Ticket → List ℕ) :
    showAll (value ts) (runCell L d (request m W A)) = readTree L ts xs d m W A true := by sorry

def oriented (b : Bool) (xs : List Cell) := if b then xs else turn xs

theorem read (hu : usable L m W) {xs : List RowEncoding.Driver.Block}
    (hs : Sound L xs) (hsub : inventory L d m W A ⊆ xs) (ts : Ticket → List ℕ) (b : Bool) :
    showAll (value ts) (oriented b (runCell L d (request m W A))) =
      readTree L ts xs d m W A b := by sorry

end FourierSchur.RecursiveTransform

/-! Intermediate tapes are controlled by the actual tree of requests.
One more substitution replaces each pending call by its own physical
segment and exactly the children charged by Algorithm 5.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RowCircuitGenerator (Ticket)
open RecursionNodePrint (usable usable_iff Mark done pair)
open RowHalvingPrint (Token decode)
open RowEncoding.Driver (Item keys codebook item stream trace)
open RecursionNode (Site program sites convertPair fourierChildren)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)
open RowRecursionLedger (triple)
open EffectiveLibraryBits A2TM TMList
variable {L m W A d : ℕ}

open RecursionNodePrint (sweep mass mass_single mass_nil mass_append line line_valid forest_next
  Job line_fast child_usable)
open RowEncoding (total_sum tape)

def price (p : Payload) : List ℕ := [mass [(false,p)]]

theorem price_sum (xs : List Cell) : (showAll price xs).sum = mass xs := by sorry

def amount (L d : ℕ) (p : Payload) := showAll price (runCell L d p)
def keyMass (L m W A : ℕ) :=
  ((tape L m W A).flatMap (localCall price L A)).sum

theorem cast_total (xs : List ℕ) :
    (xs.sum:ℝ) = (xs.map fun z : ℕ => (z:ℝ)).sum := by sorry

theorem split_sum (hu : usable L m W) (d A : ℕ) :
    mass (runCell L (d+1) (request m W A)) = keyMass L m W A +
      ((fourierChildren L m W).map
        (fun i => mass (runCell L d (request i.1 i.2 (A+7))))).sum := by sorry

theorem keyMass_bound (hu : usable L m W) (A : ℕ) :
    keyMass L m W A ≤ mass (body L m W A) := by sorry

def row (L : ℕ) (j : Job) :=
  let m := j.1.val
  let W := j.2.1.val
  let A := j.2.2.1.val
  [(false,request m W A)] ++ body L m W A

def budget (L d m W A : ℕ) := (line L d m W A).flatMap (row L)
theorem budget_next (hu : usable L m W) (d A : ℕ) :
    budget L (d+1) m W A =
      ([(false,request m W A)] ++ body L m W A) ++
      (fourierChildren L m W).flatMap (fun i => budget L d i.1 i.2 (A+7)) := by sorry

theorem sum_bound {α : Type} (xs : List α) (f : α → ℕ) (g : α → List Cell)
    (h : ∀ i ∈ xs, f i ≤ mass (g i)) : (xs.map f).sum ≤ mass (xs.flatMap g) := by sorry

theorem run_bound (hu : usable L m W) (d A k : ℕ) (hk : k ≤ d) :
    mass (runCell L k (request m W A)) ≤ mass (budget L d m W A) := by sorry

def seed (L m W A : ℕ) : List Cell := if usable L m W then [(false,request m W A)] else []
def chronology (L d m W A : ℕ) := sweep (step L) d (seed L m W A)

section
open RecursionNodePrint (append_fast single_fast usable_fast sweep_fast)
variable {α : Type} [Data α] {L d m W A : α → ℕ}

theorem bind_fast {β γ : Type} [Data β] [Data γ] (l : α → List β) (f : α → β → List γ)
    (hl : Fast (fun a => Rows.mk (l a)))
    (hf : Fast (fun a : α × β => Rows.mk (f a.1 a.2))) :
    Fast (fun a => Rows.mk ((l a).flatMap (f a))) := by sorry

theorem row_fast (hl : Small L) :
    Fast (fun q : α × Job => Rows.mk (row (L q.1) q.2)) := by sorry

theorem budget_fast (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W)
    (ha : Small A) :
    Fast (fun a => Rows.mk (budget (L a) (d a) (m a) (W a) (A a))) := by sorry

theorem chronology_fast (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W)
    (ha : Small A) :
    Fast (fun a => Rows.mk (chronology (L a) (d a) (m a) (W a) (A a))) := by sorry

end
end FourierSchur.RecursiveTransform

/-! On Definition 2.1 input, print the actual ordered addresses. The
second orientation (relative to the layer primitive) is separate from
the local direction already stored in its ticket. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RowCircuitGenerator (Ticket)
open RecursionNodePrint (usable usable_iff Mark done pair)
open RowHalvingPrint (Token decode)
open RowEncoding.Driver (Item keys codebook item stream trace)
open RecursionNode (Site program sites convertPair fourierChildren)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)
open RowRecursionLedger (triple)
open EffectiveLibraryBits A2TM TMList
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural width valid cost bounded natural_fast width_fast
  public_input clock_small depth_small)
open EffectiveLibraryTime
open SmallUniform (callKey parse_call)
open Polynomial (X eval_X)
open Model (Circuit)

abbrev Entry := Bool × Ticket

def finish (z : Cell) : List Entry :=
  if z.2.1 then [] else [(z.1,z.2.2.2.2.2)]

def streamOut (K : ℕ) (x : Instance) (b : Bool) : Rows Entry :=
  ⟨(oriented b (chronology (clock K x) (depth K x) (natural x) (width x) 1)).flatMap finish⟩

def segment (ts : Ticket → List ℕ) (e : Entry) :=
  if e.1 then (ts e.2).reverse else ts e.2

theorem expand (ts : Ticket → List ℕ) (xs : List Cell) :
    (xs.flatMap finish).flatMap (segment ts) = showAll (value ts) xs := by sorry

theorem invalid (K : ℕ) {x : Instance} (hx : valid x = false) (b : Bool) :
    (streamOut K x b).vals = [] := by sorry

theorem expand_script (K : ℕ) (x : Instance) (b : Bool) (ts : Ticket → List ℕ) :
    (streamOut K x b).vals.flatMap (segment ts) = RowEncoding.script K x ts b := by sorry

theorem names (K : ℕ) (x : Instance) (b : Bool) :
    (streamOut K x b).vals.map (fun e => RowEncoding.label (clock K x) e.2) =
      RowEncoding.names K x b := by sorry

theorem finish_fast : Fast (fun z => Rows.mk (finish z)) := by sorry

theorem binary (K : ℕ) (b : Bool) :
    Writes cost (query params) (fun q => code (streamOut K q.1 b)) := by sorry

theorem charged (K : ℕ) (b : Bool) {w : Instance → ℕ}
    (C : ∀ x, Circuit (w x)) (h : ∀ x, natural x ≤ (C x).length) :
    Writes (charge params C) (query params) (fun q => code (streamOut K q.1 b)) := by sorry

def dispatched (L : ℕ) (e : Entry) : RowCircuitGenerator.Address :=
  (PermutationNetwork.key (L^2) e.2.1,e.1,RowEncoding.label L e.2)

def schedule (K : ℕ) (x : Instance) (b : Bool) :=
  (streamOut K x b).vals.map (dispatched (clock K x))

theorem labels (K : ℕ) (x : Instance) (b : Bool) :
    (schedule K x b).map (fun a => a.2.2) = RowEncoding.names K x b := by sorry

theorem synchronized (K : ℕ) (x : Instance) (b : Bool) :
    ∀ z ∈ schedule K x b, z.2.2.unpair.1 = z.1 := by sorry

theorem schedule_binary (K : ℕ) (b : Bool) : Writes cost (query params)
    (fun q => code (Rows.mk (schedule K q.1 b))) := by sorry

theorem names_binary (K : ℕ) (b : Bool) : Writes cost (query params)
    (fun q => code (Rows.mk (RowEncoding.names K q.1 b))) := by sorry

end FourierSchur.RecursiveTransform

/-! One input machine prints the exact physical gate lists at the address
and direction of every chronological request. The common-width serial
test bench is used to audit the two ledgers. Its placement convention is
explicit and it claims no action of the intervening site circuitry. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RowCircuitGenerator (Ticket)
open RecursionNodePrint (usable usable_iff Mark done pair)
open RowHalvingPrint (Token decode)
open RowEncoding.Driver (Item keys codebook item stream trace)
open RecursionNode (Site program sites convertPair fourierChildren)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)
open RowRecursionLedger (triple)
open EffectiveLibraryBits A2TM TMList
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance params)
open Model Model.Generation EffectiveLibraryTime
open TransformReduction (Machine data widths)
open RowCircuitGenerator (Address block lineGate register padding padding_size block_length
  cost natural valid clock fits gates output_padding block_stream header header_fast)
open SmallEraseTM (Stream parameters)
open SKInput (Slot description)
open Polynomial (X eval_X)
variable {T : Machine} {K : ℕ} {x : Instance} {b : Bool}

def width (T : Machine) (K : ℕ) (x : Instance) (b : Bool) :=
  register (widths T) (schedule K x b)

theorem fits_pad (T : Machine) (K : ℕ) (x : Instance) (b : Bool) :
    SmallCycleControl.registers 0 ≤ width T K x b := by sorry

def calls (T : Machine) (K : ℕ) (b : Bool) (x : Instance) : Circuit (width T K x b) :=
  padding (fits_pad T K x b) (natural x) ++ block (data T) (width T K x b) (schedule K x b)

def volume (T : Machine) (K : ℕ) (b : Bool) (x : Instance) :=
  ((schedule K x b).map (fun z => (T z.1).2.length)).sum

theorem calls_length (T : Machine) (K : ℕ) (b : Bool) (x : Instance) :
    (calls T K b x).length = 2*natural x + volume T K b x := by sorry

theorem calls_empty (T : Machine) (K : ℕ) (b : Bool) (h : valid x = false) :
    calls T K b x = [] := by sorry

def fee (T : Machine) (K : ℕ) (b : Bool) (q : Instance × ℕ) :=
  cost q + volume T K b q.1

theorem printed (K : ℕ) (b : Bool) (hu : InteractionLayerNext.Printed T) :
    ∃ S : ∀ a : Address, List (Slot ((T a.1).1)),
      (∀ a, (S a).map Slot.g = gates (data T) a) ∧
      Writes (fee T K b) (query params) (fun q =>
        code (Rows.mk ((schedule K q.1 b).map fun a => description (S a) q.2))) := by sorry

theorem uniform_calls (K : ℕ) (b : Bool) (hu : InteractionLayerNext.Printed T) :
    Uniform params (fun x => width T K x b) (calls T K b) := by sorry

open QueryPhysical
open RowEncoding (Lock)

theorem lock_block (T : Machine) {N : ℕ} (as : List Address)
    (fit : ∀ z ∈ as, (T z.1).1 ≤ N)
    (keys : ∀ z ∈ as, z.2.2.unpair.1 = z.1) :
    Billed (Extended (Lock T)) (block (data T) N as) 0 (as.map (fun a => a.2.2)) := by sorry

theorem billed (T : Machine) (K : ℕ) (b : Bool) (x : Instance) :
    Billed (Extended (Lock T)) (calls T K b x) (2*natural x) (RowEncoding.names K x b) := by sorry

end FourierSchur.RecursiveTransform

/-! A second ledger on the same serialized gates. For each ticket the
certificate of its underlying layer is used in exactly the orientation
selected by the enclosing recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RowCircuitGenerator (Ticket)
open RecursionNodePrint (usable usable_iff Mark done pair)
open RowHalvingPrint (Token decode)
open RowEncoding.Driver (Item keys codebook item stream trace)
open RecursionNode (Site program sites convertPair fourierChildren)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)
open RowRecursionLedger (triple)
open EffectiveLibraryBits A2TM TMList
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (entries natural valid clock block fits lineGate restore)
open TransformReduction (Machine data actual widths)
open RowEncoding (Lock markers)
open Model QueryPhysical
variable {K e : ℕ} {x : Instance} {T V : Machine} {lib : Library}
  {b : Bool} {ts : Ticket → List ℕ}

theorem tickets (hp : (RowEncoding.names K x b).Perm (markers K x)) :
    ((streamOut K x b).vals.map Prod.snd).Perm (entries K x).vals := by sorry

theorem billed_entries {N : ℕ} (xs : List Entry)
    (h : ∀ z ∈ xs, actual V T lib L e z.2 (ts z.2))
    (hs : ∀ z ∈ xs, (T (dispatched L z).1).1 ≤ N) :
    ∃ g ≤ RecursionNode.volume (xs.map (fun z => restore L z.2))*((L^2)^e),
      Billed (Extended lib) (block (data T) N (xs.map (dispatched L))) g
        (xs.flatMap (segment ts)) := by sorry

theorem billed_script (hp : (RowEncoding.names K x b).Perm (markers K x))
    (ha : ∀ z ∈ (entries K x).vals, actual V T lib (clock K x) e z (ts z)) :
    ∃ g ≤ RecursionNode.volume ((entries K x).vals.map (restore (clock K x))) *
        (((clock K x)^2)^e),
      Billed (Extended lib) (calls T K b x) (2*natural x+g) (RowEncoding.script K x ts b) := by sorry

theorem equal_count {n k : ℕ} {u : Circuit n}
    (h : Billed (Extended (Lock T)) u (2*natural x+k) (RowEncoding.names K x b)) :
    u.length = k + (calls T K b x).length := by sorry

end FourierSchur.RecursiveTransform

end
end
end
end
end
end
end
end

-- Main Space Print Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Parallel expansion of recursive requests with a wire offset and
an independent adjoint bit at each call. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (mass mass_single mass_nil mass_append sweep first spread empty freeze)
open RowCircuitGenerator (Address)

abbrev Entry := (Bool × Ix × Ix × Ix × ℕ) × Bool × ℕ
abbrev Recipe := ℕ → ℕ → ℕ → ℕ → List Entry

def child (m w a : ℕ) : Entry := ((true,⟨m⟩,⟨w⟩,⟨a⟩,0),false,0)
def atom (i : ℕ) : Entry := ((false,⟨0⟩,⟨0⟩,⟨0⟩,i),false,0)
def output (e : Entry) : Address := (e.1.2.2.2.2,e.2)
def offset (p : ℕ) (e : Entry) : Entry := (e.1,e.2.1,p+e.2.2)
def flip (e : Entry) : Entry := (e.1,!e.2.1,e.2.2)
def turn (l : List Entry) := l.reverse.map flip
def order (b : Bool) (l : List Entry) := if b then turn l else l
def insert (p : ℕ) (b : Bool) (l : List Entry) := (order b l).map (offset p)
def step (F : Recipe) (L : ℕ) (e : Entry) : List Entry :=
  if e.1.1 then insert e.2.2 e.2.1 (F L e.1.2.1.val e.1.2.2.1.val e.1.2.2.2.1.val) else [e]

variable (F : Recipe) (L d m w a p : ℕ)

def run := sweep (step F L) d [child m w a]

theorem step_child : step F L (child m w a) = F L m w a := by sorry

theorem run_succ : run F L (d+1) m w a = sweep (step F L) d (F L m w a) := by sorry

theorem step_shift (e : Entry) :
    step F L (offset p e) = (step F L e).map (offset p) := by sorry

theorem turn_append (l r : List Entry) : turn (l++r) = turn r ++ turn l := by sorry

theorem turn_turn (l : List Entry) : turn (turn l) = l := by sorry

theorem turn_shift (l : List Entry) :
    turn (l.map (offset p)) = (turn l).map (offset p) := by sorry

theorem step_flip (e : Entry) : step F L (flip e) = turn (step F L e) := by sorry

theorem shift_sweep (l : List Entry) :
    sweep (step F L) d (l.map (offset p)) = (sweep (step F L) d l).map (offset p) := by sorry

theorem turn_sweep (l : List Entry) :
    sweep (step F L) d (turn l) = turn (sweep (step F L) d l) := by sorry

theorem insert_sweep (b : Bool) (l : List Entry) :
    sweep (step F L) d (insert p b l) = insert p b (sweep (step F L) d l) := by sorry

theorem expand (e : Entry) (he : e.1.1 = true) :
    sweep (step F L) (d+1) [e] = insert e.2.2 e.2.1
      (run F L (d+1) e.1.2.1.val e.1.2.2.1.val e.1.2.2.2.1.val) := by sorry

theorem literal (e : Entry) (he : e.1.1 ≠ true) :
    sweep (step F L) d [e] = [e] := by sorry

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Loop Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary computation of local offset shifts and recursive entries. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open SmallUniform (nplus)

def Local (F : Recipe) := ∀ {α : Type} [Data α] {L m w a : α → ℕ},
  Small L → Small m → Small w → Small a →
  Fast (fun i => Rows.mk (F (L i) (m i) (w i) (a i)))

variable {α : Type} [Data α]

theorem atom_fast {x : α → ℕ} (hx : Fast x) : Fast (fun i => atom (x i)) := by sorry

theorem child_fast {m w a : α → ℕ} (hm : Small m) (hw : Small w) (ha : Small a) :
    Fast (fun i => child (m i) (w i) (a i)) := by sorry

theorem order_fast {b : α → Bool} {l : α → List Entry} (hb : Fast b)
    (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk (order (b i) (l i))) := by sorry

theorem insert_fast {p : α → ℕ} {b : α → Bool} {l : α → List Entry}
    (hp : Fast p) (hb : Fast b) (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk (insert (p i) (b i) (l i))) := by sorry

theorem step_fast {F : Recipe} (h : Local F) {L : α → ℕ} {x : α → Entry}
    (hl : Small L) (hx : Fast x) : Fast (fun i => Rows.mk (step F (L i) (x i))) := by sorry

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inverting a routed list reverses the order and toggles the
orientation of each individual invocation, without changing its offset. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model Control SmallUniform EffectiveLibraryBits TMList
open TransformReduction (Machine Box data widths)
open RowCircuitGenerator (Address gates lineGate block)
open InteractionLayerNext.Rows (directed)
variable {A : Machine} {l : List Address} {u : Box} {N : ℕ}

theorem dagger_place {n a : ℕ} (e : Layout N n a) (c : Circuit n) :
    place e (dagger c) = dagger (place e c) := by sorry

theorem inverted_gate (T : Machine) (n : ℕ) (a : Address) :
    lineGate (data T) n (invert a) = dagger (lineGate (data T) n a) := by sorry

theorem backward_cells (A : Machine) (N q : ℕ) (l : List Address) :
    cells A N q (backward l) = dagger (cells A N q l) := by sorry

theorem Draws.inverse (h : Draws A l u) :
    Draws A (backward l) (directed u true) := by sorry

def oriented (l : List Address) (b : Bool) := if b then backward l else l

theorem Draws.orient (h : Draws A l u) (b : Bool) :
    Draws A (oriented l b) (directed u b) := by sorry

theorem Draws.run_at (h : Draws A l u) (he : u.1 ≤ N) :
    run (cells A N 0 l) = run (widen he u.2) := by sorry

end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Loop List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lowering equations for labelled local programs used inside a
full recursive request. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (sweep spread)
open RowCircuitGenerator (Address)
open TransformReduction (Machine Box)
open InteractionLayerNext (chain)
open InteractionLayerNext.Rows (directed)

variable (F : Recipe) (L d : ℕ)

def list (l : List Entry) := (sweep (step F L) d l).map output

theorem list_atom (i : ℕ) : list F L d [atom i] = [(i,false,0)] := by sorry

theorem list_child (m w a : ℕ) : list F L (d+1) [child m w a] = list F L d (F L m w a) := by sorry

theorem list_append (l r : List Entry) :
    list F L d (l++r) = list F L d l ++ list F L d r := by sorry

theorem list_insert (p : ℕ) (b : Bool) (l : List Entry) :
    list F L d (insert p b l) = (oriented (list F L d l) b).map (shift p) := by sorry

theorem draws_insert {A : Machine} {u : Box} {l : List Entry}
    (p : ℕ) (b : Bool) (h : Draws A (list F L d l) u) :
    Draws A (list F L d (insert p b l)) (RecursiveCompiler.leave p (directed u b)) := by sorry

theorem draws_append {A : Machine} {u v : Box} {l r : List Entry}
    (hl : Draws A (list F L d l) u) (hr : Draws A (list F L d r) v) :
    Draws A (list F L d (l++r)) (chain u v) := by sorry

end FourierSchur.MainSpacePrint.Loop

end
end
