import Reference.Workspace.PrintDraw
import Reference.PulseCircuits.RegisterLoadingFrontTM
import Reference.Interactions.LedgerChosen
import Reference.AlphabetCircuits.GridRequestTM
import Reference.CircuitAssembly.DyadicBinary
import Reference.CircuitAssembly.Budget
import Reference.TensorPowers.Depth
import Reference.SchurTransform.LabelConversion
import Reference.Recursion.RecursiveTransformIntervals
import Reference.CollectiveSwaps.Outer
import Reference.CollectiveSwaps.WideBranches

-- Main Space Print Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A quadratic bound in the size of the ordinary recursion tree.
Accumulating wire offsets costs at most the sum of the binary lengths
on the path. Every node is counted with its full multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (mass mass_single mass_nil mass_append sweep first spread empty freeze)
variable {l r : List Entry} {k n : ℕ}

theorem size_add (x y : ℕ) : EffectiveLibraryBits.size (x+y) ≤ EffectiveLibraryBits.size x + EffectiveLibraryBits.size y := by sorry

theorem mass_turn (l : List Entry) : mass (turn l) = mass l := by sorry

theorem mass_shift (p : ℕ) (l : List Entry) :
    mass (l.map (offset p)) ≤ mass l + 2*EffectiveLibraryBits.size p*l.length := by sorry

def Room (n : ℕ) (l : List Entry) : Prop := l.length ≤ n ∧ mass l ≤ n^2

theorem Room.one (x : Entry) : Room (mass [x]) [x] := by sorry

theorem Room.empty (n : ℕ) : Room n [] := by sorry

theorem Room.mono (h : Room n l) (hk : n ≤ k) : Room k l := by sorry

theorem Room.append (h : Room n l) (h' : Room k r) : Room (n+k) (l++r) := by sorry

theorem Room.place (h : Room n l) (x : Entry) :
    Room (mass [x]+n) (insert x.2.2 x.2.1 l) := by sorry

variable (F : Recipe) (L : ℕ)

def cost (f : ℕ → ℕ → ℕ → ℕ) (x : Entry) :=
  if x.1.1 then f x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.1.val else 0

def paid (f : ℕ → ℕ → ℕ → ℕ) (l : List Entry) := (l.map (cost f)).sum

theorem unfold_all (d : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (l : List Entry)
    (h : ∀ x ∈ l, x.1.1 = true →
      Room (cost f x) (run F L d x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.1.val)) :
    Room (mass l + paid f l) (sweep (step F L) d l) := by sorry

end FourierSchur.MainSpacePrint.Loop

end
end

-- Interaction Layer General Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The adjoint takes the same slot requests in reverse order.
The inverse bound applies to arbitrary superpositions of the output
columns of the specified map. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open scoped Classical

def Both (V : Family) (lib : Library) (H M d w D L G R e : ℕ)
    (A h δ : ℝ) (v : Σ n, Circuit n) : Prop :=
  let B := M*L^e
  let t := Real.exp (-Real.pi*h)
  let ε := Real.exp (-A*L)
  (∃ l, Trace V lib H M d D B (cap M D L e) v l ∧
    Trace V lib H M d D B (cap M D L e) ⟨v.1,dagger v.2⟩ l.reverse) ∧
  Calls V lib H M d D G B δ v ∧
  v.2.length ≤ B*(1+R) ∧ (dagger v.2).length ≤ B*(1+R) ∧
  ∀ hd : 1 ≤ d,
    let x := Order.column (M:=M) (w:=w) hd
    PortAction v.2 (x 1) (x t) ε ∧ PortAction (dagger v.2) (x t) (x 1) ε

theorem Physical.both {V : Family} {lib : Library} {H M d w D L G R e : ℕ}
    {A h δ : ℝ} {v : Σ n, Circuit n}
    (hv : Physical V lib H M d w D L G R e A h δ v) :
    Both V lib H M d w D L G R e A h δ v := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Main Tensor Actual Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Attach the binary segmentation plan to the actual dimensional ledger
of a local Fourier circuit, retaining the gate certificate and errors.
This statement does not identify the existing dense word's interval size
with that of the rescheduled node. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor
open Model QueryPhysical RecursionNode
open RowHalvingPrint (Token)
open MainPhysical (at_node childPrice childAccuracy joinBank)
open TransformReduction (Machine Resources ChildSupply degree)
open TransformReduction.Local (tokens ledger box)
open Recursion (Node weight)
open GateBounds (narrow)
open LabelConversion (digits)
variable {V T : Machine} {table : ℕ → ℕ → ℕ → Library} {K e m W b : ℕ} {p B : ℝ}

def coverage (Y : Node m W B) (p : ℝ) (b : ℕ) : Prop :=
  ∀ calls tensors : List (ℕ × ℕ), List.ofFn Y.d = calls.map Prod.fst →
    List.ofFn Y.a = tensors.map Prod.fst →
    let s := binarySegment m W (compression p b)
    let zs := dispatch W s calls tensors
    Y.work p (compression p b) + (zs.map (fun z => allowance p b z.1 z.2.1)).sum ≤
      allowance p b m W ∧
    (zs.map (fun z => weight p z.1 z.2.1)).sum ≤ 3*weight p m W/4 ∧
    ∀ z ∈ zs, 2 ≤ z.1 ∧ z.1 < m ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧
      ∀ R : ℕ, Nat.clog 2 m ≤ R →
        (∀ k ∈ calls, digits k.2 ≤ depthBits R m + (2*R+8)) →
        (∀ k ∈ tensors, Nat.clog 2 k.1 ≤ R ∧ k.2 ≤ depthBits R m) →
        2*z.1 ≤ m ∧ digits z.2.2 ≤ depthBits R z.1 ∧ depthBits R z.1 ≤ totalBits R

theorem covered (Y : Node m W B) (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ W)
    (hb : 2 ≤ b) (hB : B = (b:ℝ)) : coverage Y p b := by sorry

def actual_cover (V T : Machine) (table : ℕ → ℕ → ℕ → Library)
    (K e : ℕ) (p : ℝ) : Prop :=
  ∃ (J q : ℝ) (c : ℕ), 0 < J ∧ 0 < q ∧
  ∀ a : ℝ, 0 < a → let A := ⌈a⌉₊
  ∀ {L m W : ℕ}, 1000+64*(A:ℝ) ≤ L → K ≤ L^2 →
    2 ≤ m → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    let g := childPrice J q L A
    let r := degree c e 0
    let lib := joinBank table (L^2)
    ∃ (ts : Token → List ℕ) (Y : Node m W ((L:ℝ)^r)),
      Resources V T lib L m W A e ts c r ∧
      List.ofFn Y.d = copies 22 (capacities L m W) ∧
      List.ofFn Y.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      coverage Y p (L^r) ∧
      ChildSupply L m W A g (fun _ => childAccuracy L A) ∧
      (narrow Main.data m W).both
        (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
          22*invoice g (fourierChildren L m W)) (Real.exp (-a*L))

theorem cover_node (hp : 0 < p) (h : at_node V T table K e) : actual_cover V T table K e p := by sorry

end FourierSchur.MainTensor

end
end

-- Main Space Print Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefix offsets for the opening, middle and closing markers of a
rectangle split. A marker releases the previous child, emits a local
program, and reserves a fresh initial block for the next child. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (mass mass_append mass_single mass_nil single_fast append_fast)
open EffectiveLibraryBinary (nat_sub)
open SmallUniform (nplus)
open Polynomial (X eval_X eval_add eval_one eval_mul eval_ofNat)

abbrev Marker := ℕ × ℕ × Rows Entry
abbrev Located := ℕ × Rows Entry
abbrev Result := ℕ × Rows Located
abbrev TapeState := Rows Marker × Result

def move (r : Result) (z : Marker) : Result :=
  (r.1-z.1+z.2.1,Rows.mk (r.2.vals ++ [(r.1-z.1,z.2.2)]))

def firstMarker (z : Rows Marker) := z.vals[0]?.getD (0,0,Rows.mk [])
def advance (s : TapeState) : TapeState :=
  (Rows.mk (s.1.vals.drop 1),move s.2 (firstMarker s.1))
def initial (l : List Marker) : TapeState := (Rows.mk l,0,Rows.mk [])
def readout (l : List Marker) := (l.foldl move (0,Rows.mk [])).2.vals

theorem advance_cons (x : Marker) (l : List Marker) (r : Result) :
    advance (Rows.mk (x::l),r) = (Rows.mk l,move r x) := by sorry

theorem advance_all (l : List Marker) (r : Result) :
    advance^[l.length] (Rows.mk l,r) = (Rows.mk [],l.foldl move r) := by sorry

def remaining (s : TapeState) := mass s.1.vals + EffectiveLibraryBits.size s.2.1
def produced (s : TapeState) := mass s.2.2.vals

theorem advance_size (x : Marker) (l : List Marker) (r : Result) :
    let s : TapeState := (Rows.mk (x::l),r)
    remaining (advance s) ≤ remaining s ∧
      produced (advance s) ≤ produced s + (4*remaining s+1) := by sorry

theorem next_size (s : TapeState) (h : s.1.vals ≠ []) :
    remaining (advance s) ≤ remaining s ∧
      produced (advance s) ≤ produced s + (4*remaining s+1) := by sorry

theorem iter_size (l : List Marker) (k : ℕ) (hk : k ≤ l.length) :
    let s := advance^[k] (initial l)
    s.1.vals = l.drop k ∧ remaining s ≤ mass l ∧ produced s ≤ k*(4*mass l+1) := by sorry

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem advance_fast : Fast advance := by sorry

theorem bound_length (l : List Marker) : l.length ≤ mass l := by sorry

theorem readout_fast : Fast (fun q : Rows Marker => Rows.mk (readout q.vals)) := by sorry

def placed (l : List Marker) :=
  (readout l).flatMap (fun p => insert p.1 false p.2.vals)

theorem placed_fast {α : Type} [Data α] {l : α → List Marker}
    (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk (placed (l i))) := by sorry

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The time bound for printing the routed recursion is output-sensitive.
A single auxiliary traversal of the call tree pays for all intermediate
frontiers, even when a child is referenced in several orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (Job line line_fast line_valid forest_next usable usable_fast child_usable
  sweep sweep_fast mass mass_append mass_nil single_fast append_fast)
open RecursionNode (fourierChildren)

def key (x : Entry) := (x.1.2.1.val,x.1.2.2.1.val,x.1.2.2.2.1.val)
def refs (l : List Entry) := l.flatMap (fun x => if x.1.1 then [key x] else [])

def Proper (F : Recipe) : Prop := ∀ {L m w : ℕ}, usable L m w → ∀ a : ℕ,
  (refs (F L m w a)).Perm ((fourierChildren L m w).map (fun i => (i.1,i.2,a+7)))

theorem paid_refs (f : ℕ → ℕ → ℕ → ℕ) (l : List Entry) :
    paid f l = ((refs l).map (fun i => f i.1 i.2.1 i.2.2)).sum := by sorry

def panel (F : Recipe) (L : ℕ) (z : Job) :=
  [child z.1.val z.2.1.val z.2.2.1.val] ++ F L z.1.val z.2.1.val z.2.2.1.val

def budget (F : Recipe) (L d m w a : ℕ) := (line L d m w a).flatMap (panel F L)
def reserve (F : Recipe) (L d m w a : ℕ) := mass (budget F L d m w a)

variable {F : Recipe} {L m w : ℕ}

theorem flat_sum {α : Type} (l : List α) (g : α → List Entry) :
    mass (l.flatMap g) = (l.map (fun i => mass (g i))).sum := by sorry

theorem reserve_next (hp : Proper F) (hu : usable L m w) (d a : ℕ) :
    reserve F L (d+1) m w a = mass [child m w a] + mass (F L m w a) +
      paid (reserve F L d) (F L m w a) := by sorry

theorem bounded (hp : Proper F) (hu : usable L m w) (d a k : ℕ) (hk : k ≤ d) :
    Room (reserve F L d m w a) (run F L k m w a) := by sorry

def seed (L m w a : ℕ) := if usable L m w then [child m w a] else []
def script (F : Recipe) (L d m w a : ℕ) := sweep (step F L) d (seed L m w a)

section
variable {α : Type} [Data α] {l n v a d : α → ℕ}

theorem budget_fast (h : Local F) (hl : Small l) (hd : Small d) (hn : Small n)
    (hv : Small v) (ha : Small a) :
    Fast (fun i => Rows.mk (budget F (l i) (d i) (n i) (v i) (a i))) := by sorry

theorem script_fast (h : Local F) (hp : Proper F) (hl : Small l) (hd : Small d)
    (hn : Small n) (hv : Small v) (ha : Small a) :
    Fast (fun i => Rows.mk (script F (l i) (d i) (n i) (v i) (a i))) := by sorry

end
end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Catalog
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical dispatcher for all ordinary subcircuits. Prefixes
0 through 4 address the direct Fourier, permutation, row extension,
terminal encoding and Hodge programs. Other prefixes are available to
the orientation and register-handling programs. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpacePrint.Catalog
open EffectiveLibraryBits SmallUniform
open RecursiveTransform (select selector)
open TransformReduction (Machine)
open InteractionLayerNext (Printed)

def bank : Machine := fun i => ⟨rawWidth i,rawCapacity i⟩

theorem bank_printed : Printed bank := by sorry

def chooseAt (n : ℕ) (V U : Machine) : Machine :=
  select (fun i => V i.unpair.2) U (fun i => decide (i.unpair.1 = n))

theorem print_on (n : ℕ) {V U : Machine} (hv : Printed V) (hu : Printed U) :
    Printed (chooseAt n V U) := by sorry

theorem at_key (n : ℕ) (V U : Machine) (j : ℕ) : chooseAt n V U (Nat.pair n j) = V j := by sorry

theorem at_rest {m n : ℕ} (h : m ≠ n) (V U : Machine) (j : ℕ) :
    chooseAt n V U (Nat.pair m j) = U (Nat.pair m j) := by sorry

def machine (V E R H S : Machine) := chooseAt 0 bank (chooseAt 1 V (chooseAt 2 E (chooseAt 3 R (chooseAt 4 H S))))

variable {V E R H S : Machine}

theorem printed (hv : Printed V) (he : Printed E) (hr : Printed R) (hh : Printed H)
    (hs : Printed S) : Printed (machine V E R H S) := by sorry

theorem branch0 (j : ℕ) : machine V E R H S (Nat.pair 0 j) = bank j := by sorry

theorem branch1 (j : ℕ) : machine V E R H S (Nat.pair 1 j) = V j := by sorry

theorem branch2 (j : ℕ) : machine V E R H S (Nat.pair 2 j) = E j := by sorry

theorem branch3 (j : ℕ) : machine V E R H S (Nat.pair 3 j) = R j := by sorry

theorem branch4 (j : ℕ) : machine V E R H S (Nat.pair 4 j) = H j := by sorry

theorem remaining {m : ℕ} (hm : 5 ≤ m) (j : ℕ) :
    machine V E R H S (Nat.pair m j) = S (Nat.pair m j) := by sorry

end FourierSchur.MainSpacePrint.Catalog

end
end

-- Interaction Layer General Endpoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single physical printer, chosen by its uniform clock algorithm,
is shared by all positive sizes and by both exceptional branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open MainPhysical (hardware operative interpret)
open RegisterBus.Schedule (Timing Good)
open scoped Classical

variable {V B : Family} {J K t : ℕ}

theorem complete (A C p : ℝ) (h : hardware V t K) (hv : Printed V)
    (hp : Printed B) (ht : 10 ≤ t)
    (hb : letI : Timing := ⟨⌈p⌉₊⟩; loadAt B t J) :
    letI : Timing := ⟨⌈p⌉₊⟩
    ∃ u, Good funded u ∧
    let s := sizeCost t
    let T := machineAt A C p s (driver V B u t)
    Printed T ∧ ∀ L ≥ startAt A C p (thresholdAt J) K, ∀ M d w D a b : ℕ, 0 < b →
      let z := -((a:ℝ)/b)
      let key := request L M d w D a b
      let e := exponentAt p s
      let H := scale A C p * L
      Range C p L M d w D z →
      operative V t A C p L M d w D e z (interpret T key) ∧
      ∃ lib G R δ, G ≤ H^t ∧ R ≤ H^t ∧ δ ≤ Real.exp (-required A C p*L) ∧
        let rate := (max 1 M / D + 1)^3 * R
        Ready V lib H M D G rate δ ∧ Physical V lib H M d w D L G rate e A z δ (T key) := by sorry

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Main Space Print Public
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single Turing machine prints every primitive instruction of the
expanded control program, in time polynomial in the public capacity,
the size of the binary input and the independent gate precision. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Address clock depth natural width public_input natural_fast width_fast
  clock_small depth_small)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SmallUniform (callKey parse_call)
variable {F : Recipe}

def instructions (F : Recipe) (K : ℕ) (x : Instance) :=
  (script F (clock K x) (depth K x) (natural x) (width x) 1).map output

theorem writes_instructions (h : Local F) (hp : Proper F) (K : ℕ) :
    Writes RowCircuitGenerator.cost (query params)
      (fun q => code (Rows.mk (instructions F K q.1))) := by sorry

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Price an independently printed circuit using only its verified call
transcript. No claim of equality of unlabelled gates is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits EffectiveLibraryTime TMList
open TransformReduction (Machine)
open RowCircuitGenerator (Address valid clock factor factor_pos cost)
open InteractionLayerNext (Printed Layer61)
open RowEncoding (Lock names count locked_length target)
open FourierSchur.Uniform (Instance params)
open SmallUniform (targetCost)
open Recursion (weight)
open MainSwap.Direct (Source identified)

theorem count_join {L : ℕ} (h : 2 ≤ L) (m e a b : ℕ) :
    count L m e a + count L m e b ≤ count L m e (max a b + 1) := by sorry

variable {V T : Machine} {lib : ℕ → Library} {t K e c r : ℕ} {v : ℝ}

theorem priced (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (source : Source V lib t K v r) (c : ℕ) :
    ∃ J b : ℝ, 0 < J ∧ 0 < b ∧
      ∀ {x : Instance}, valid x → ∀ {n k : ℕ} {U : Circuit n},
        Billed (Extended (Lock T)) U k (names K x true) →
        (k:ℝ) ≤ 2*(x.1:ℝ) + count (clock K x) x.1 e c →
        (U.length:ℝ) ≤ targetCost (weight v) J b x := by sorry

theorem Page.whole (p : Page T) (s : Instance → List Address)
    (layer : Layer61 V T t K e) (hv : 0 ≤ v) (source : Source V lib t K v r)
    (hp : Printed p.machine)
    (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (h : p.Performs s K e c) : Whole T K e v := by sorry

end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transfer a concrete binary program to the public input. The
ordinary bill comes from the physical length of the *same* assembled
circuit. Its transcript fixes the remaining cost exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical SmallUniform EffectiveLibraryBits EffectiveLibraryTime TMList
open TransformReduction (Machine Box widths)
open RowCircuitGenerator (Address valid clock cost eps)
open RowEncoding (Lock names count locked_length)
open InteractionLayerNext (Layer61 Printed)
open MainSwap.Direct (Source)
open FourierSchur.Uniform (Instance params)
variable {T A : Machine} {l : List Address} {u : Box}

def route (s : Instance → List Address) (x : Instance) := (s x).map (issue 0)

theorem Draws.fits_register (h : Draws A l u) :
    u.1 ≤ RowCircuitGenerator.register (widths (positioned A)) (l.map (issue 0)) := by sorry

theorem Draws.length_eq (h : Draws A l u) :
    ∀ N : ℕ, u.1 ≤ N → (cells A N 0 l).length = u.2.length := by sorry

namespace Page
variable (p : Page T) (s : Instance → List Address)

def Runs (K e c : ℕ) : Prop :=
  ∀ x : Instance, valid x →
    let Q := GateBounds.narrow Main.data x.1 x.2.1
    ∃ U : Box, ∃ h : Q.wires ≤ U.1, ∃ k : ℕ,
      Draws p.machine (s x) U ∧
      p.logbook (s x) = names K x true ∧
      Billed (Extended (Lock T)) U.2 k (names K x true) ∧
      (k:ℝ) ≤ count (clock K x) x.1 e c ∧
      ∀ y z, Q.valid y z → ‖y‖ = 1 →
        ‖run U.2 (ReachPad h y) - ReachPad h z‖ ≤ eps x

theorem performs {K e c : ℕ} (h : p.Runs s K e c) :
    p.shifted.Performs (route s) K e c := by sorry

theorem runs_whole {V : Machine} {lib : ℕ → Library} {t K e c r : ℕ} {v : ℝ}
    (layer : Layer61 V T t K e) (hv : 0 ≤ v) (source : Source V lib t K v r)
    (hp : Printed p.machine)
    (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (h : p.Runs s K e c) : Whole T K e v := by sorry

end Page
end FourierSchur.MainSpacePrint

end
end
