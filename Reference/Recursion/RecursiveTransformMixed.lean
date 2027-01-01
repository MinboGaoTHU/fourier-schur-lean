import Reference.Recursion.RecursiveTransformIntervals
import Reference.Recursion.RecursiveTransformRectangle
import Reference.Permutations.SignedTransposition
import Reference.Recursion.RelayTick

-- Recursive Transform Mixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Address terminal den clock cost natural valid)
open TransformReduction (Machine data widths)
open EffectiveLibraryTime
open SmallUniform (rawCapacity rawWidth rootKey rootQFT)
open Model Model.Generation
open SKInput (Slot description)
open Polynomial (X eval_X)

open RowCircuitGenerator (block register padding padding_size block_length fits gates
  output_padding block_stream header header_fast)
open SmallEraseTM (Stream)
variable {T : Machine} {x : Instance}

def interleaved (T : Machine) (K : ℕ) (b : Bool) :=
  Serial.calls (fork T) (fun x => mixed K x b)

theorem interleaved_uniform (K : ℕ) (b : Bool) (ht : InteractionLayerNext.Printed T) :
    Uniform params (Serial.width (fork T) (fun x => mixed K x b)) (interleaved T K b) ∧
    Uniform params (Serial.width (fork T) (fun x => mixed K x b))
      (fun x => dagger (interleaved T K b x)) := by sorry

theorem interleaved_length (T : Machine) (K : ℕ) (b : Bool) (hx : valid x) :
    (interleaved T K b x).length =
      (calls T K b x).length + RowCircuitGenerator.directVolume K x := by sorry

theorem interleaved_empty (T : Machine) (K : ℕ) (b : Bool) (hx : valid x = false) :
    interleaved T K b x = [] := by sorry

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every rectangular occurrence in the public traversal has the
same small-capacity generator and a compatible depth-dependent error
target. The gate bound is taken over the entire table, without merging
coincident sites. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (Address clock cost traversal valid den)
open RecursionNodePrint (Record table usable usable_iff all_records)
open RecursionNode (Site factor program load)
open SmallUniform (PacketBoth rootFit rootQFT)

variable {L m w p A d v K : ℕ} {x : Instance} {r : Record}

theorem record_range (hu : usable L m w) (hr : r ∈ table L p m w A) :
    r.1 ≤ m ∧ A ≤ r.2.2.1 ∧ r.2.2.1 ≤ A+7*p := by sorry

theorem local_bounds (hx : valid x) (hr : r ∈ (traversal K x).vals) :
    usable (clock K x) r.1 r.2.1 ∧ (r.1:ℝ) ≤ Real.exp (clock K x) ∧
    1 ≤ r.2.2.1 ∧ r.2.2.1+8 ≤ clock K x := by sorry

theorem job_price {B : ℝ} (hb : 0 ≤ B)
    (hr : r ∈ (traversal K x).vals) (hx : valid x)
    (h : ∀ d v, Site.leaf d v ∈ program (clock K x) r.1 r.2.1 →
      ((rootQFT (d*v,v,den (clock K x))).length:ℝ) ≤ (d*v:ℕ) * B) :
    (amount (jobs (clock K x) r) : ℝ) ≤ r.1 * (factor (clock K x) * (3*B)) := by sorry

theorem public_price :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
    let L := clock K x
    let B := J * (L:ℝ)^e
    ((Terminal.Serial.calls bank (agenda K) x).length:ℝ) ≤
      2*(x.1:ℝ) + 2*(x.1:ℝ) * (factor L * (3*B)) ∧
    ∀ r ∈ (traversal K x).vals, ∀ d v, Site.leaf d v ∈ program L r.1 r.2.1 →
      let z := (d*v,v,den L)
      PacketBoth (rootFit z) (rootQFT z) ((d*v:ℕ)*J*(L:ℝ)^e)
        (Real.exp (-(((r.2.2.1+7:ℕ):ℝ)*L))/80) := by sorry

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed turn with exact gate count, reusable width and both chronological traces. -/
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

open TransformReduction (Machine Box)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width Trace chain_trace)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open PermutationNetwork (job)
open RecursionNodeTrans (fourier twist)
open SmallEraseTM (parameters)

open InteractionLayerNext.Rows (directed)
open QueryPhysical (Library)
variable {L r w A i : ℕ} {W V E : Machine} {lib : Library}
variable {N m s K X Y Z : ℕ} {H : ℝ} {l j k : List ℕ}

theorem steps_length (z : ℕ) (e a b : Box) :
    (steps z e a b).2.length = (tableaux z).2.length + e.2.length + a.2.length +
      (images z).2.length + b.2.length := by sorry

theorem steps_width (z : ℕ) (e a b : Box) :
    (steps z e a b).1 = max (max (max (max (tableaux z).1 e.1) a.1) (images z).1) b.1 := by sorry

def tally (b : Box) := b.2.length + 6*b.1

theorem steps_bill (L M r w A i : ℕ) (e a b : Box) :
    tally (steps (job L M r w A i) e a b) ≤
      tally e + tally a + tally b + (SignPost.cost M + SignSort.preCost M) := by sorry

theorem turn_bill (E V : Machine) (L M r w A i : ℕ) :
    tally (turn E V (job L M r w A i)) ≤
      tally (E (job L M w r A i)) + tally (V (job L M w r A i)) +
        tally (V (job L M r w A i)) + (SignPost.cost M + SignSort.preCost M) := by sorry

theorem plain (b : Box) :
    Trace W lib N m s K (footprint b) H b [] := by sorry

theorem tableaux_trace (L M r w A i : ℕ) :
    Trace W lib N m s K (SignPost.cost M) H (tableaux (job L M r w A i)) [] := by sorry

theorem images_trace (L M r w A i : ℕ) :
    Trace W lib N m s K (SignSort.preCost M) H (images (job L M r w A i)) [] := by sorry

/-- The two exact sign circuits contribute no oracle calls. The inverse
permutation contributes its original call list in reversed order. -/
theorem steps_trace (L M r w A i : ℕ) {e a b : Box}
    (he : Trace W lib N m s K X H e l)
    (ha : Trace W lib N m s K Y H a j)
    (hb : Trace W lib N m s K Z H b k) :
    Trace W lib N m s K (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) H
      (steps (job L M r w A i) e a b) (l++j.reverse++k) := by sorry

theorem turn_trace (he : Trace W lib N m s K X H (E (job L M w r A i)) l)
    (ha : Trace W lib N m s K Y H (V (job L M w r A i)) j)
    (hb : Trace W lib N m s K Z H (V (job L M r w A i)) k) :
    Trace W lib N m s K (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) H
      (turn E V (job L M r w A i)) (l++j.reverse++k) := by sorry

theorem turn_trace_reverse (he : Trace W lib N m s K X H (E (job L M w r A i)) l)
    (ha : Trace W lib N m s K Y H (V (job L M w r A i)) j)
    (hb : Trace W lib N m s K Z H (V (job L M r w A i)) k) :
    Trace W lib N m s K (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) H
      (directed (turn E V (job L M r w A i)) true) (l++j.reverse++k).reverse := by sorry

open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (output)
open RectEncoder (Label input)
open NandCompiler (ket)
open RecursiveCompiler (permuted)
variable {δ ε η : ℝ}

theorem labels (hd : 2 ≤ d) {c : Box} :
    PortAction c.2 (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) ε ↔
      ∀ x : Domain M d v, Maps c (fourier x) (permuted hd x) ε := by sorry

theorem steps_port (L r w A i : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ v) {e a b : Box}
    (he : PortAction e.2 (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) δ)
    (ha : ∀ y : Domain M v d, Maps a (InitWires.src y.val) (permuted hv y) ε)
    (hb : ∀ x : Domain M d v, Maps b (InitWires.src x.val) (permuted hd x) η) :
    PortAction (steps (job L M r w A i) e a b).2
      (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) (δ+ε+η) := by sorry

theorem turn_port (hd : 2 ≤ d) (hv : 2 ≤ v)
    (he : PortAction (E (job L M v d A i)).2
      (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) :
    PortAction (turn E V (job L M d v A i)).2
      (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) (δ+ε+η) := by sorry

theorem reverse_port (u : Box) (hd : 2 ≤ d)
    (h : PortAction u.2 (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) δ) :
    PortAction (directed u true).2 (output (by omega : 1 ≤ d))
      (fun q : Label M d v => ket (input q)) δ := by sorry

theorem turn_port_reverse (hd : 2 ≤ d) (hv : 2 ≤ v)
    (he : PortAction (E (job L M v d A i)).2
      (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) :
    PortAction (directed (turn E V (job L M d v A i)) true).2
      (output (by omega : 1 ≤ d)) (fun q : Label M d v => ket (input q)) (δ+ε+η) := by sorry

end FourierSchur.SignedTransposition

end
end

-- Recursive Compiler Splice Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed orientation node places both permutation encoders around the sign gate. Its adjoint uses the same resource bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}

theorem steps_paid {E P Q : Cell} (L r w A i M : ℕ) (he : Paid lib E.2 J X H)
    (hp : Paid lib P.2 j Y H) (hq : Paid lib Q.2 k Z H) :
    Paid lib (steps (job L M r w A i) E P Q).2
      (J+j+k+(SignPost.cost M+SignSort.preCost M)) (X+Y+Z) H := by sorry

theorem valid_perm {b : Bool} (hL : 2≤L)
    (h : RecursionNode.Site.Valid L m d (.perm r w b)) :
    Input L (min m (r*w)) r w := by sorry

theorem pair_inputs (hL : 2≤L) (h : r<w)
    (he : ∀ q ∈ RecursionNode.convertPair r w, RecursionNode.Site.Valid L m d q) :
    Input L (min m (r*w)) r w ∧ Input L (min m (r*w)) w r := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Transform Placed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At the exact occurrences printed by the recursion, the ordinary
terminal subcircuits have the public packet guarantee, and each deformed
basis call has the prescribed layer gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance)
open Model
open TransformReduction (Machine Box data widths)
open RowCircuitGenerator (Address clock valid lineGate directKey)
open SmallUniform (widen rootWidth rootQFT rootFit PacketBoth rawCapacity)

def orient {n : ℕ} (b : Bool) (u : Circuit n) := if b then dagger u else u

def put (N : ℕ) (b : Bool) (u : Box) : Circuit N :=
  if h : u.1 ≤ N then widen h (orient b u.2) else []

theorem line_put (T : Machine) (N : ℕ) (a : Address) :
    lineGate (data T) N a = put N a.2.1 (T a.1) := by sorry

theorem reverse_widen {n N : ℕ} (h : n ≤ N) (u : Circuit n) :
    widen h (dagger u) = dagger (widen h u) := by sorry

theorem recover_put {n N : ℕ} (h : n ≤ N) (b : Bool) (u : Circuit n) :
    orient b (put N b ⟨n,u⟩) = widen h u := by sorry

def span (T : Machine) (K : ℕ) (b : Bool) := Serial.width (fork T) (fun x => mixed K x b)
def piece (T : Machine) (K : ℕ) (b : Bool) (x : Instance) (z : Cell) : Circuit (span T K b x) :=
  lineGate (data (fork T)) (span T K b x) (switch (clock K x) z)

def input (L : ℕ) (z : Cell) : Instance :=
  (z.2.2.1.val,z.2.2.2.1.val,RowCircuitGenerator.den L)

theorem piece_fits (T : Machine) {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (h : z ∈ (program K x b).vals) :
    (fork T (switch (clock K x) z).1).1 ≤ span T K b x := by sorry

theorem direct_piece (T : Machine) {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (h : z ∈ (program K x b).vals) (hd : z.2.1 = true) :
    ∃ e : rootWidth (input (clock K x) z) ≤ span T K b x,
      orient z.1 (piece T K b x z) = widen e (rootQFT (input (clock K x) z)) := by sorry

theorem shift_piece (T : Machine) {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (h : z ∈ (program K x b).vals) (hd : z.2.1 = false) :
    let j := PermutationNetwork.key ((clock K x)^2) z.2.2.2.2.2.1
    ∃ e : (T j).1 ≤ span T K b x,
      orient z.1 (piece T K b x z) = widen e (T j).2 := by sorry

theorem direct_record {K : ℕ} {x : Instance} {b : Bool} {z : Cell}
    (hx : valid x) (h : z ∈ (program K x b).vals) (hd : z.2.1 = true) :
    ∃ r ∈ (RowCircuitGenerator.traversal K x).vals, r.1 ≤ ((clock K x)^5)^4 ∧
      r.1 = z.2.2.1.val ∧ r.2.1 = z.2.2.2.1.val ∧ r.2.2.1 = z.2.2.2.2.1.val := by sorry

def terminalAction (z : Instance) (G δ : ℝ) :=
  PacketBoth (rootFit z) (rootQFT z) G δ

theorem direct_actions (T : Machine) :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x → ∀ b,
    ∀ z ∈ (program K x b).vals, z.2.1 = true →
    ∃ h : rootWidth (input (clock K x) z) ≤ span T K b x,
      PacketBoth ((rootFit (input (clock K x) z)).trans h)
        (orient z.1 (piece T K b x z))
        ((z.2.2.1.val:ℝ)*J*(clock K x:ℝ)^e)
        (Real.exp (-(z.2.2.2.2.1.val:ℝ)*clock K x)) := by sorry

end FourierSchur.RecursiveTransform.Terminal

end
end
