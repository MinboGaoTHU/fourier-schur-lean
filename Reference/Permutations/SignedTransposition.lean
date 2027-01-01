import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.LedgerNarrow
import Reference.CollectiveSwaps.Paths
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.Interactions.WindowMarks
import Reference.Workspace.PrintDraw
import Reference.RowOperations.RowCircuitGeneratorInput

-- Signed Transposition Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An encoder on arbitrary rectangular labels in physical word order, with no extra circuit transport. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits

open scoped Classical
variable {n M d v : ℕ}

open TransformReduction (Box)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open RecursionNodeTrans (fourier fourier_norm fourier_eq realize realize_eq permutation_eq coeff)
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (order output output_eq)
open RectEncoder (Label input)
open NandCompiler (ket)
open PulseRoutePlace (transport)
variable {c : Box} {ε : ℝ}

/-- Size zero is allowed. Its unique pair of empty tableaux determines
a unit vector without imposing any positivity condition on the capacity. -/
theorem domain_nonempty (M d v : ℕ) : Nonempty (Domain M d v) := by sorry

theorem ordered_norm (hd : 2 ≤ d) (a : Label M d v → ℂ) :
    ‖∑ q, a q • output (by omega : 1 ≤ d) q‖^2 = ∑ q, ‖a q‖^2 := by sorry

theorem ordered_eq (hd : 2 ≤ d) (x : Domain M d v) :
    transport (order M d).symm (RowHalving.permutation hd x) =
      ∑ q, coeff x q • output (by omega : 1 ≤ d) q := by sorry

/-- One and the same gate list acts on the normalized Fourier sphere and
all repeated or entangled label superpositions. -/
theorem port_iff (hd : 2 ≤ d) :
    PortAction c.2 (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) ε ↔
      ∀ x : Domain M d v, Maps c (fourier x)
        (transport (order M d).symm (RowHalving.permutation hd x)) ε := by sorry

end FourierSchur.SignedTransposition

end
end

-- Signed Transposition Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two signed transposition circuits fit in the original allowance, including all work wires and both small capacities. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits
open MainShort (Mode B D F pulse cap backEnd backWidth)
open scoped Classical
variable {n M d v : ℕ}

def unitCost (n : ℕ) := (n+1)*(B n+1)^3

theorem positive (n : ℕ) : 1 ≤ unitCost n := by sorry

theorem data_size (n : ℕ) : D n ≤ 4*unitCost n := by sorry

theorem phase_size (n : ℕ) (s : Mode) : MainShort.size n s ≤ 1000*unitCost n := by sorry

theorem pulse_budget (n : ℕ) (s : Mode) :
    cap n s + (pulse n s).length ≤ 26000*unitCost n := by sorry

theorem flip_budget (n : ℕ) :
    MainShort.flipRoom n + (MainShort.transposeCircuit n).length ≤ 40*unitCost n := by sorry

theorem front_budget (n : ℕ) :
    6*(cap n none + (dagger (pulse n none)).length) ≤ SignSort.preCost n := by sorry

theorem back_budget (n : ℕ) :
    6*(backWidth n + (backEnd n).length) ≤ SignPost.cost n := by sorry

theorem budget (n : ℕ) :
    6*(backWidth n + (backEnd n).length + cap n none + (dagger (pulse n none)).length) ≤
      SignPost.cost n + SignSort.preCost n := by sorry

end FourierSchur.SignedTransposition

end
end

-- Signed Transposition Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clock-preserving binary addresses for the two orientations of a rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.SignedTransposition
open EffectiveLibraryBits
open PermutationNetwork (job)
open OriginalAlphabet.Hot.Actual (pair_nat)

def capacity (z : ℕ) := z.unpair.2.unpair.1

theorem capacity_fast : Fast capacity := by sorry

theorem capacity_job (L M r w A i : ℕ) : capacity (job L M r w A i) = M := by sorry

/-- The two clock fields, the size and the occurrence number are unchanged. -/
def exchanged (z : ℕ) : ℕ :=
  let a := z.unpair.2.unpair
  let b := a.2.unpair
  let c := b.2.unpair
  Nat.pair z.unpair.1 (Nat.pair a.1 (Nat.pair c.1 (Nat.pair b.1 c.2)))

theorem exchanged_fast : Fast exchanged := by sorry

theorem exchanged_job (L M r w A i : ℕ) :
    exchanged (job L M r w A i) = job L M w r A i := by sorry

theorem exchanged_twice (z : ℕ) : exchanged (exchanged z) = z := by sorry

end FourierSchur.SignedTransposition

end
end

-- Recursive Transform Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep the direct Fourier subcircuits in place, in the same oriented
sequence as the layer calls. A terminal request is preserved when the
small-capacity test succeeds. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep line_valid spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

def stop (L : ℕ) (p : Payload) := p.1 && decide (p.2.1.val ≤ (L^5)^4)
def step (L : ℕ) (x : Cell) := if stop L x.2 then [x] else RecursiveTransform.step L x

theorem step_flip (L : ℕ) (x : Cell) : step L (flip x) = turn (step L x) := by sorry

def runCell (L d : ℕ) (p : Payload) := sweep (step L) d [(false,p)]

theorem advance_turn (L : ℕ) (xs : List Cell) :
    (turn xs).flatMap (step L) = turn (xs.flatMap (step L)) := by sorry

theorem sweep_turn (L d : ℕ) (xs : List Cell) :
    sweep (step L) d (turn xs) = turn (sweep (step L) d xs) := by sorry

theorem run_leaf (L d : ℕ) (t : Ticket) : runCell L d (leaf t) = [(false,leaf t)] := by sorry

theorem run_request (d A : ℕ) (h : (L^5)^4 < m) :
    runCell L (d+1) (request m W A) = sweep (step L) d (body L m W A) := by sorry

theorem show_sweep (L d : ℕ) (f : Payload → List ℕ) (xs : List Cell) :
    showAll f (sweep (step L) d xs) =
      showAll (fun p => showAll f (runCell L d p)) xs := by sorry

theorem run_terminal (d A : ℕ) (h : m ≤ (L^5)^4) :
    runCell L d (request m W A) = [(false,request m W A)] := by sorry

theorem erase (L d : ℕ) (x : Cell) (hh : stop L x.2) :
    sweep (step L) d [x] = [x] ∧ finish x = [] ∧ RecursiveTransform.step L x = [] := by sorry

theorem projection (L d : ℕ) (xs : List Cell) :
    (sweep (step L) d xs).flatMap finish = (sweep (RecursiveTransform.step L) d xs).flatMap finish := by sorry

open RowEncoding (total_sum tape)

def amount (L d : ℕ) (p : Payload) := showAll price (runCell L d p)

theorem split_sum (hu : usable L m W) (hlg : (L^5)^4 < m) (d A : ℕ) :
    mass (runCell L (d+1) (request m W A)) = keyMass L m W A +
      ((fourierChildren L m W).map
        (fun i => mass (runCell L d (request i.1 i.2 (A+7))))).sum := by sorry

theorem run_bound (hu : usable L m W) (d A k : ℕ) (hk : k ≤ d) :
    mass (runCell L k (request m W A)) ≤ mass (budget L d m W A) := by sorry

def chronology (L d m W A : ℕ) := sweep (step L) d (seed L m W A)

section
open RecursionNodePrint (append_fast single_fast usable_fast sweep_fast)
variable {α : Type} [Data α] {L d m W A : α → ℕ}

theorem step_fast (hl : Small L) {x : α → Cell} (hx : Fast x) :
    Fast (fun a => Rows.mk (step (L a) (x a))) := by sorry

theorem chronology_fast (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W)
    (ha : Small A) :
    Fast (fun a => Rows.mk (chronology (L a) (d a) (m a) (W a) (A a))) := by sorry

end

open RecursionNodePrint (Record table_next record)

def tag (m W A : ℕ) := Nat.pair m (Nat.pair W A)
def tickets (p : Payload) :=
  if p.1 then [tag p.2.1.val p.2.2.1.val p.2.2.2.1.val] else []
def catalog (L : ℕ) (r : Record) :=
  if r.1 ≤ (L^5)^4 then [tag r.1 r.2.1 r.2.2.1] else []

theorem lookup_small (hs : m ≤ (L^5)^4) :
    fourierChildren L m W = [] := by sorry

theorem sum_flat {α : Type} (xs : List α) (f : α → List ℕ) (g : ℕ → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by sorry

theorem account (hu : usable L m W) (hd : m < 2^d) (A : ℕ) (w : ℕ → ℝ) :
    ((showAll tickets (runCell L d (request m W A))).map w).sum =
      (((RecursionNodePrint.table L d m W A).flatMap (catalog L)).map w).sum := by sorry

theorem catalog_perm (hu : usable L m W) (hd : m < 2^d) (A : ℕ) (b : Bool) :
    (showAll tickets (oriented b (runCell L d (request m W A)))).Perm
      ((RecursionNodePrint.table L d m W A).flatMap (catalog L)) := by sorry

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock depth natural valid cost bounded natural_fast width_fast
  public_input clock_small depth_small)
open EffectiveLibraryTime
open SmallUniform (callKey parse_call)
open Polynomial (X eval_X)

def program (K : ℕ) (x : Instance) (b : Bool) : Rows Cell :=
  ⟨oriented b (chronology (clock K x) (depth K x) (natural x) (RowCircuitGenerator.width x) 1)⟩

theorem projects (K : ℕ) (x : Instance) (b : Bool) :
    (program K x b).vals.flatMap finish = (streamOut K x b).vals := by sorry

theorem catalog_public (K : ℕ) {x : Instance} (hx : valid x) (b : Bool) :
    (showAll tickets (program K x b).vals).Perm
      ((RowCircuitGenerator.traversal K x).vals.flatMap (catalog (clock K x))) := by sorry

theorem binary (K : ℕ) (b : Bool) :
    Writes cost (query params) (fun q => code (program K q.1 b)) := by sorry

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Perm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The multiplicities of the time-ordered program are independent of
the library, its accuracy, and the host rate assumptions. Even a
nonphysical ticket valuation sees the exact recursive multiset. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open RecursionNodePrint (usable usable_iff child_usable)
open RecursionNode (Site batch fourierChildren small_children)
open RowHalvingPrint (Token decode)
open RowEncoding (ticket tape loops Gives total_sum prices allLogs script)
open RowEncoding.Driver (Block block Sound readTree inventory inventory_next descend)
open TransformReduction.Local (tokens)
open RowCircuitGenerator (Ticket)
open FourierSchur.Uniform (Instance)
variable {L m W A d : ℕ}

theorem decode_plan (L m A : ℕ) (q : Site) :
    (RecursionNodePrint.tickets L m A q).map decode = batch L m (loops L m A q) q := by sorry

theorem token_plan (hu : usable L m W) (A : ℕ) (ts : Token → List ℕ) :
    (tape L m W A).flatMap (ticket L ts) = (tokens L m W A).flatMap ts := by sorry

theorem multiplicities {xs : List Block} (hu : usable L m W) (hd : m < 2^d)
    (sound : Sound L xs) (subset : inventory L d m W A ⊆ xs) (ts : Ticket → List ℕ) :
    Gives L d m W A ts (readTree L ts xs d m W A true) ∧
    (readTree L ts xs d m W A true).reverse = readTree L ts xs d m W A false := by sorry

open RowCircuitGenerator (entries clock depth valid)

theorem protocol (K : ℕ) (x : Instance) (ts : Ticket → List ℕ) :
    (script K x ts true).Perm ((entries K x).vals.flatMap ts) ∧
    (script K x ts true).reverse = script K x ts false := by sorry

theorem marks (K : ℕ) (x : Instance) (b : Bool) :
    (RowEncoding.names K x b).Perm (RowEncoding.markers K x) := by sorry

theorem exact_entries (K : ℕ) (x : Instance) (b : Bool) :
    ((streamOut K x b).vals.map Prod.snd).Perm (entries K x).vals := by sorry

theorem length_by_machine (T : TransformReduction.Machine) (K : ℕ) {x : Instance} (hx : valid x)
    (b : Bool) :
    (calls T K b x).length = (RowCircuitGenerator.machine K (TransformReduction.data T) x).length := by sorry

end FourierSchur.RecursiveTransform

end
end
