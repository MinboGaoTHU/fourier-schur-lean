import Reference.Recursion.RecursiveTransformIntervals
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.Uniformity.Program
import Reference.Permutations.SignedTransposition
import Reference.AlphabetCircuits.GridRequestTM
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.CollectiveSwaps.Paths
import Reference.Recursion.Twin

-- Recursive Transform Rectangle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A rectangular leaf of the row recursion contains three Fourier
occurrences. The three references resolve to one concrete binary
small-capacity device at the common precision. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open FourierSchur.Uniform (Instance)
open Model QueryPhysical
open TransformReduction (Machine)
open RowCircuitGenerator (Address den)
open RowEncoding (Lock)
open RowRecursionLedger (Encoder Fourier triple)
open SmallUniform (rootKey rootQFT rootFit PacketBoth)
open RecursionNodePrint (usable usable_iff)
open EffectiveLibraryBits A2TM TMList
variable {L m W n v d A : ℕ}

def bank : Machine := fun i => ⟨SmallUniform.rawWidth i,SmallUniform.rawCapacity i⟩

theorem bank_printed : InteractionLayerNext.Printed bank := by sorry

def slot (L n v : ℕ) := Nat.pair (rootKey (n,v,den L)) 0

def plan (L n v : ℕ) : List Address :=
  let a := rootKey (n,v,den L)
  let j := slot L n v
  [(a,true,j),(a,false,j),(a,true,j)]

theorem plan_from {α : Type} [Data α] {a j : α → ℕ} (ha : Fast a) (hj : Fast j) :
    Fast (fun i => Rows.mk [(a i,true,j i),(a i,false,j i),(a i,true,j i)]) := by sorry

theorem plan_print {α : Type} [Data α] {l s w : α → ℕ} (hl : Small l) (hs : Fast s)
    (_hw : Fast w) :
    Fast (fun i => Rows.mk (plan (l i) (s i) (w i))) := by sorry

theorem inserted {N b : ℕ} {C : Circuit N} {G δ : ℝ}
    {hN : SchurSlice.W n ≤ N} (p : PacketBoth hN C G δ) (h : Lock bank N b C) :
    Fourier (Lock bank) n v 0 δ [b] := by sorry

theorem slot_read (L n v : ℕ) : (slot L n v).unpair.1 = rootKey (n,v,den L) := by sorry

theorem keyed {i b : ℕ} (h : b.unpair.1 = i) :
    Lock bank (SmallUniform.rawWidth i) b (SmallUniform.rawCapacity i) := by sorry

theorem literal (L n v : ℕ) :
    Lock bank (SmallUniform.rootWidth (n,v,den L)) (slot L n v) (rootQFT (n,v,den L)) := by sorry

theorem direct :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {L n v A : ℕ}, usable L n v →
    2 ≤ n → n ≤ ((L^5)^4) → A+1 ≤ L →
    let z := (n,v,den L)
    PacketBoth (rootFit z) (rootQFT z) (n*J*(L:ℝ)^e) (Real.exp (-((A:ℝ)*L))/80) ∧
    Fourier (Lock bank) n v 0 (Real.exp (-((A:ℝ)*L))/80) [slot L n v] := by sorry

open RowHalvingScale (TracedMove)
open FourierSchur.RecursiveTransform.Interval (fold times)

def Executed {X : Type} {a b : ℕ} (x : X → Space a) (y : X → Space b) (L n v : ℕ)
    (g δ : ℝ) : Prop :=
  ∃ N, ∃ hx : a ≤ N, ∃ hy : b ≤ N, ∃ zs : List (Interval bank N), ∃ t : Circuit N,
    let c := fold zs t
    zs.map Interval.code = plan L n v ∧
    (times zs t : ℝ) ≤ g ∧
    c.length = times zs t + 3*(rootQFT (n,v,den L)).length ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (z : I → ℂ),
      let u := ∑ i, z i • x (f i)
      let w := ∑ i, z i • y (f i)
      ‖run c (ReachPad hx u) - ReachPad hy w‖ ≤ δ*‖u‖ ∧
      ‖run (dagger c) (ReachPad hy w) - ReachPad hx u‖ ≤ δ*‖w‖

def amountAt (u : TransformReduction.Box) := u.2.length
theorem slot_price (L n v : ℕ) :
    amountAt (bank (slot L n v).unpair.1) = (rootQFT (n,v,den L)).length := by sorry

theorem execute {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b} {g δ : ℝ}
    (h : TracedMove (Lock bank) x y g δ ((plan L n v).map (fun a => a.2.2))) :
    Executed x y L n v g δ := by sorry

open RecursionNode (sites convertPair)
theorem from_plan {r s u y : ℕ} (hb : 16 ≤ L^5)
    (h : Encoding.Plan (L^5) m W r s u y) (hs : 2 ≤ s)
    (hz : RecursionNode.Site.leaf d v ∈ sites L m r s u) : 2 ≤ d := by sorry

theorem height (hu : usable L m W)
    (hq : RecursionNode.Site.leaf d v ∈ RecursionNode.program L m W) : 2 ≤ d := by sorry

theorem ledger :
    ∃ C J : ℝ, ∃ c e : ℕ, 0 < J ∧ ∀ {L m W d v A : ℕ}, usable L m W →
    (m:ℝ) ≤ Real.exp L → 1 ≤ A → A+1 ≤ L →
    RecursionNode.Site.leaf d v ∈ RecursionNode.program L m W →
    let n := d*v
    let z := (n,v,den L)
    PacketBoth (rootFit z) (rootQFT z) (n*J*(L:ℝ)^e) (Real.exp (-((A:ℝ)*L))/80) ∧
    ∀ hd : 1 ≤ d, Encoder (Lock bank) m d v hd (C*n*(L:ℝ)^c) (Real.exp (-((A:ℝ)*L)))
      ((plan L n v).map (fun a => a.2.2)) ∧
      Executed (fun q : RectEncoder.Label n d v => NandCompiler.ket (RectEncoder.input q))
        (RectEncoder.output hd) L n v (C*n*(L:ℝ)^c) (Real.exp (-((A:ℝ)*L))) := by sorry

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signed tableau transpose followed later by the inverse sign on the images. Each routine runs on its own padded space and also prints its adjoint. -/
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

def back (M : ℕ) : Box := ⟨backWidth M,backEnd M⟩
def front (M : ℕ) : Box := ⟨cap M none,dagger (pulse M none)⟩

def tableaux : Machine := fun z => back (capacity z)
def images : Machine := fun z => front (capacity z)

theorem tableaux_print : Printed tableaux := by sorry

theorem images_print : Printed images := by sorry

theorem on_fourier (L r w A i : ℕ) (x : Domain M d v) :
    Maps (tableaux (job L M r w A i)) (fourier x) (fourier (twist x)) 0 := by sorry

theorem on_images (L r w A i : ℕ) (x : Domain M d v) :
    Maps (images (job L M r w A i)) (InitWires.src (twist x).val) (InitWires.src x.val) 0 := by sorry

def footprint (b : Box) := b.1 + b.2.length

theorem tableaux_budget (L M r w A i : ℕ) :
    6*footprint (tableaux (job L M r w A i)) ≤ SignPost.cost M := by sorry

theorem images_budget (L M r w A i : ℕ) :
    6*footprint (images (job L M r w A i)) ≤ SignSort.preCost M := by sorry

theorem budget_job (L M r w A i : ℕ) :
    6*(footprint (tableaux (job L M r w A i)) + footprint (images (job L M r w A i))) ≤
      SignPost.cost M + SignSort.preCost M := by sorry

theorem price (L M r w A i : ℕ) :
    (tableaux (job L M r w A i)).1 + (tableaux (job L M r w A i)).2.length +
      (images (job L M r w A i)).1 + (images (job L M r w A i)).2.length ≤
        SignPost.cost M + SignSort.preCost M := by sorry

end FourierSchur.SignedTransposition

end
end

-- Recursive Transform Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Interleaved printing of direct Fourier calls and deformed basis
changes. A pair tag selects a concrete generated family. The operation
count is exactly the two individual volumes plus the public padding. -/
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

def direct (L : ℕ) (x : Cell) : Address :=
  let n := x.2.2.1.val
  let w := x.2.2.2.1.val
  let a := x.2.2.2.2.1.val
  (Nat.pair 1 (rootKey (n,w,den L)),x.1,tag n w a)

def switch (L : ℕ) (x : Cell) : Address :=
  if x.2.1 then direct L x else
    let z := dispatched L (x.1,x.2.2.2.2.2)
    (Nat.pair 0 z.1,z.2)

def mixed (K : ℕ) (x : Instance) (b : Bool) := (program K x b).vals.map (switch (clock K x))

theorem switch_fast {α : Type} [Data α] {l : α → ℕ} {z : α → Cell} (hl : Small l) (hz : Fast z) :
    Fast (fun i => switch (l i) (z i)) := by sorry

theorem mixed_binary (K : ℕ) (b : Bool) : Writes cost (query params)
    (fun q => code (Rows.mk (mixed K q.1 b))) := by sorry

def directInput (L j : ℕ) : Instance := (j.unpair.1,j.unpair.2.unpair.1,den L)

def rawAmount (z : Instance) := (rootQFT z).length

theorem terminal_amount (T : Machine) (z : Instance) :
    amountAt (fork T (Nat.pair 1 (rootKey z))) = rawAmount z := by sorry

theorem shift_amount (T : Machine) (j : ℕ) :
    amountAt (fork T (Nat.pair 0 j)) = amountAt (T j) := by sorry

theorem read_tag (L n w a : ℕ) :
    directInput L (tag n w a) = (n,w,den L) := by sorry

theorem split_volume (T : Machine) (L : ℕ) (xs : List Cell) :
    ((xs.map (switch L)).map (fun a => (fork T a.1).2.length)).sum =
    (((xs.flatMap finish).map (dispatched L)).map (fun a => (T a.1).2.length)).sum +
    ((showAll tickets xs).map (fun j => (rootQFT (directInput L j)).length)).sum := by sorry

theorem direct_projection (K : ℕ) (x : Instance) :
    ((RowCircuitGenerator.traversal K x).vals.flatMap
      (catalog (clock K x))).map (directInput (clock K x)) = RowCircuitGenerator.terminals K x := by sorry

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the three small Fourier subcalls for every rectangular
leaf in the public traversal, in record and site order. The address
list retains every occurrence, including repeated identical rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open FourierSchur.Uniform (Instance params)
open Model Model.Generation
open RowCircuitGenerator (Address clock cost traversal valid)
open RecursionNodePrint (Record Statement usable)
open RecursionNode (Site)
open EffectiveLibraryTime EffectiveLibraryBits A2TM TMList

def leaf (L : ℕ) : Site → List Address
  | .leaf d v => plan L (d*v) v
  | _ => []

def jobs (L : ℕ) (r : Record) :=
  (r.2.2.2.1.vals.map Prod.fst).flatMap (leaf L)

def agenda (K : ℕ) (x : Instance) :=
  (traversal K x).vals.flatMap (jobs (clock K x))

theorem jobs_eq {L m w d A : ℕ} (hu : usable L m w) {r : Record}
    (hr : r ∈ RecursionNodePrint.table L d m w A) :
    jobs L r = (RecursionNode.program L r.1 r.2.1).flatMap (leaf L) := by sorry

theorem leaf_fast {α : Type} [Data α] {L : α → ℕ} {z : α → Site}
    (hl : Small L) (hz : Fast z) : Fast (fun i => Rows.mk (leaf (L i) (z i))) := by sorry

theorem jobs_fast {α : Type} [Data α] {L : α → ℕ} {r : α → Record}
    (hl : Small L) (hr : Fast r) : Fast (fun i => Rows.mk (jobs (L i) (r i))) := by sorry

theorem agenda_binary (K : ℕ) : Writes cost (query params)
    (fun q => code (Rows.mk (agenda K q.1))) := by sorry

theorem printed (K : ℕ) :
    Uniform params (Terminal.Serial.width bank (agenda K)) (Terminal.Serial.calls bank (agenda K)) ∧
    Uniform params (Terminal.Serial.width bank (agenda K)) (fun x => dagger (Terminal.Serial.calls bank (agenda K) x)) := by sorry

theorem empty {x : Instance} (hx : valid x = false) (K : ℕ) :
    Terminal.Serial.calls bank (agenda K) x = [] := by sorry

def amount (xs : List Address) := (xs.map (fun a => (bank a.1).2.length)).sum

theorem amount_plan (L n v : ℕ) :
    amount (plan L n v) = 3 * (SmallUniform.rootQFT (n,v,RowCircuitGenerator.den L)).length := by sorry

theorem sum_bound {α : Type} (xs : List α) (f : α → List Address) (w : α → ℕ)
    (B : ℝ) (h : ∀ i ∈ xs, (amount (f i) : ℝ) ≤ w i * B) :
    (amount (xs.flatMap f) : ℝ) ≤ (xs.map w).sum * B := by sorry

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition Steps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1, signed turn of a rectangular encoder with both permutation calls on their actual binary addresses. -/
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
open RecursiveCompiler (permuted)
variable {L r w A i : ℕ} {U V E : Machine} {δ ε η : ℝ}

/-- In order, signed transpose, recursive encoder, inverse old permutation,
inverse sign on the image register, and the new forward permutation. -/
def steps (z : ℕ) (e a b : Box) :=
  chain (chain (chain (chain (tableaux z) e) (directed a true)) (images z)) b

def turn (E V : Machine) : Machine :=
  fun z => steps z (E (exchanged z)) (V (exchanged z)) (V z)

theorem turn_job (E V : Machine) (L M r w A i : ℕ) :
    turn E V (job L M r w A i) = steps (job L M r w A i) (E (job L M w r A i))
      (V (job L M w r A i)) (V (job L M r w A i)) := by sorry

theorem steps_print {E P Q : Machine} (he : Printed E) (hp : Printed P) (hq : Printed Q) :
    Printed (fun z => steps z (E z) (P z) (Q z)) := by sorry

theorem turn_print (he : Printed E) (hv : Printed V) : Printed (turn E V) := by sorry

def MapsImages (V : Machine) (L M r w A i : ℕ) (hr : 2≤r) (ε : ℝ) : Prop :=
  ∀ x : Domain M r w, Maps (V (job L M r w A i)) (InitWires.src x.val) (permuted hr x) ε

theorem steps_action (L r w A i : ℕ) (hd : 2≤d) (hv : 2≤v)
    (x : Domain M d v) {e a b : Box}
    (he : Maps e (fourier (twist x)) (permuted hv (twist x)) δ)
    (ha : Maps a (InitWires.src (twist x).val) (permuted hv (twist x)) ε)
    (hb : Maps b (InitWires.src x.val) (permuted hd x) η) :
    Maps (steps (job L M r w A i) e a b) (fourier x) (permuted hd x) (δ+ε+η) := by sorry

theorem turn_action (hd : 2≤d) (hv : 2≤v)
    (he : ∀ y : Domain M v d, Maps (E (job L M v d A i)) (fourier y) (permuted hv y) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) (x : Domain M d v) :
    Maps (turn E V (job L M d v A i)) (fourier x) (permuted hd x) (δ+ε+η) := by sorry

theorem turn_reverse (hd : 2≤d) (hv : 2≤v)
    (he : ∀ y : Domain M v d, Maps (E (job L M v d A i)) (fourier y) (permuted hv y) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) (x : Domain M d v) :
    Maps (directed (turn E V (job L M d v A i)) true) (permuted hd x) (fourier x) (δ+ε+η) := by sorry

end FourierSchur.SignedTransposition

end
end
