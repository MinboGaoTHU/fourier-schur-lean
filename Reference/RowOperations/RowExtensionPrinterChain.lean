import Reference.RowOperations.RowExtensionStop
import Reference.RowOperations.PermutationOrder
import Reference.Interactions.WindowMarks
import Reference.Interactions.LinkPlan
import Reference.AlphabetCircuits.GridRequestTM
import Reference.RowOperations.RowRecursionPrintJoin
import Reference.CircuitPrimitives.PermutationNetworkPair
import Reference.Recursion.RecursionNodeBatch

-- Row Extension Printer Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The single physical gate list for the deterministic prefix. The stopped
subspace is retained with its flag, and the inverse uses the reversed list. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtensionPrinter.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket join)
open BitCircuit (code)
open RowRecursionPrint (bits bits_fast digit_fast)
open RowRecursionLedger.Stage (Basis index)
open RowRecursionSplit (leftInput rightInput retained residualLength target)
open RowRecursion (overflow lengthField)
open Control (flat)
open ShuffleLift (slot)
variable {M r d h w v : ℕ}

def rearrange (M r d : ℕ) := Layout.room (size M) (bits M) (RowRecursionPrint.Split.span M)
  (span M d) (RowRecursionPrint.Scan.space M 0) (Path.work M r d)
abbrev park (M d v : ℕ) := Guard.room M (header M) (body M d) v
abbrev total (M r d v : ℕ) := rearrange M r d + (park M d v+3)

theorem fromStage (M r d : ℕ) : width M r d ≤ rearrange M r d := by sorry

theorem toTest (M r d : ℕ) : Guard.size M (header M) (body M d) ≤ rearrange M r d := by sorry

theorem pos (hm : 1 ≤ M) : 0 < bits M := by sorry

theorem tagPos (hm : 1 ≤ M) : 0 < header M := by sorry

theorem stagePad (M r d v : ℕ) : width M r d ≤ total M r d v := by sorry

theorem outPad (M r d v : ℕ) : park M d v+3 ≤ total M r d v := by sorry

def layout (hm : 1 ≤ M) (r d : ℕ) : Circuit (rearrange M r d) :=
  Layout.circuit (pos hm) (fitsLow M) (fitsOut M r d)
def assemble (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (v : ℕ) : Circuit (total M r d v) :=
  widen (stagePad M r d v) (gates hm hn) ++
    widen (Nat.le_add_right _ _) (layout hm r d) ++
    widen (outPad M r d v) (Guard.gates (tagPos hm) M (body M d) v)

def raw (hd : 2 ≤ d) (i : Basis M r d h w) :=
  Guard.raw (labels i) (lengthField (index i)) (lengthField (index i))
    (payload hd (leftInput (index i))) (payload hd (rightInput (index i)))
def cut (hd : 2 ≤ d) (v : ℕ) (i : Basis M r d h w) :=
  RowRecursionPrint.Heads.pair (bits v) (labels i) (lengthField (index i)).val
    (lengthField (index i)).val (payload hd (leftInput (index i))) (payload hd (rightInput (index i)))

theorem packet_eq (hd : 2 ≤ d) (z : RowRecursionSplit.Input M r d) :
    packet (residualLength z) (target hd z).2.2 =
      RowRecursionPrint.Heads.header (bits M) (residualLength z).val (payload hd z) := by sorry

theorem layout_run (hm : 1 ≤ M) (hd : 2 ≤ d) (i : Basis M r d h w) :
    run (layout hm r d) (ReachPad (fromStage M r d) (ket (final hd i))) =
      ReachPad (toTest M r d) (ket (raw hd i)) := by sorry

def start (hd : 2 ≤ d) (v : ℕ) (i : Basis M r d h w) :=
  ReachPad (stagePad M r d v) (ket (initial hd i))
def stop (v : ℕ) (i : Basis M r d h w) :=
  overflow v (lengthField (index i)) (lengthField (index i))
def finish (hd : 2 ≤ d) (v : ℕ) (i : Basis M r d h w) :=
  let z := ReachPad (Guard.old M (header M) (body M d) v) (ket (raw hd i))
  let y := ReachPad (Guard.new M (header M) (body M d) v) (ket (cut hd v i))
  ReachPad (outPad M r d v) (slot (flat (park M d v+2) 1) (fun _ => stop v i)
    (ReachPad (Nat.le_add_right _ 2) (if stop v i then z else y)))

section
variable {n m k N : ℕ} {c g : Circuit N} {x y z : Space N}
theorem chain_run (a : run c x = y) (b : run g y = z) :
    run (c ++ g) x = z := by sorry

theorem expand_run (h : k ≤ N) {f : Circuit k} {s t : Space k} (e : run f s = t) :
    run (widen h f) (ReachPad h s) = ReachPad h t := by sorry

theorem enlarge (h : k ≤ N) {f : Circuit k} {a : n ≤ k} {b : m ≤ k}
    {s : Space n} {t : Space m} (e : run f (ReachPad a s) = ReachPad b t) :
    run (widen h f) (ReachPad (a.trans h) s) = ReachPad (b.trans h) t := by sorry

theorem enlarge_input (h : k ≤ N) {f : Circuit k} {a : n ≤ k}
    {s : Space n} {t : Space k} (e : run f (ReachPad a s) = t) :
    run (widen h f) (ReachPad (a.trans h) s) = ReachPad h t := by sorry

end

theorem assembled (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    (i : Basis M r d h w) :
    run (assemble hm hn v) (start hd v i) = finish hd v i := by sorry

theorem coherent (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    {I : Type} [Fintype I] (f : I → Basis M r d h w) (coef : I → ℂ) :
    let a := ∑ i, coef i • start hd v (f i)
    let b := ∑ i, coef i • finish hd v (f i)
    let u := assemble hm hn v
    run u a = b ∧ run (dagger u) b = a := by sorry

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Encoding Readback
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The literal binary record generated for a node recovers both
directional transcripts of one circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding.Driver
open Model QueryPhysical
open GateBounds (narrow)
open RowRecursionLedger (Fourier)
open RowHalvingScale (Call)
open RecursionNodePrint (usable)
open RowHalvingPrint (Token)
variable {L m W A : ℕ} {lib : Library}

def replay (L m W A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (b : Bool) :=
  (codebook L m W A b).flatMap (fun x => chunk (ports L m W (A+4) T F) b x.1)

open RecursionNode (Site sites convertPair program schedule)
open RecursionNodePrint (Mark done pair usable_iff tickets)
open RowHalvingPrint (decode callCode_eq)
open RowHalvingPaid (fullbook emit split_history)
open RowRecursionLedger (triple)
open RowRecursionPrice (boundary)
open RowRecursionChild (cap)
open RowHalvingScale (rect)

def validV (L m W : ℕ) : Site → Prop
  | .perm r v b => Site.Valid L m W (.perm r v b)
  | _ => True

theorem valid_pair {u v : ℕ}
    (h : ∀ q ∈ convertPair u v, q.Valid L m W) :
    ∀ z ∈ pair u v, validV L m W z.1 := by sorry

theorem valid_trace {d s v : ℕ} (h : ∀ q ∈ sites L m d s v, q.Valid L m W) :
    ∀ z ∈ trace L m d s v, validV L m W z.1 := by sorry

theorem valid_book (hu : usable L m W) :
    ∀ z ∈ stream L m W, validV L m W z.1 := by sorry

def script (L m W : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ)
    (b : Bool) (as : List Call) : Site → List ℕ
  | .small | .leaf _ _ => []
  | .extend u s v =>
    if u = 0 then [] else
    let z := boundary L (cap m s v) u v
    as.flatMap (emit T) ++ if b then [] else (triple (promote W F z)).reverse
  | .perm r v inv =>
    let M := cap m r v
    let x := promote W F (rect L M r v)
    let y := promote W F (boundary L M r v)
    let n := as.length-2
    let l := (as.take n).flatMap (emit T) ++ (triple x).reverse ++ triple y ++
      (as.drop n).flatMap (emit T)
    if inv then l.reverse else l

def readKey (L m W : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (x : Item) :=
  script L m W T F x.1.2 (x.2.vals.map decode) x.1.1

theorem readKey_eq (hu : usable L m W) (A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ)
    (z : Mark) (hz : z ∈ stream L m W) :
    readKey L m W T F (item L m A z) = readMark (ports L m W (A+4) T F) z := by sorry

def execution (L m W A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (b : Bool) :=
  (codebook L m W A b).flatMap (fun x =>
    if b then (readKey L m W T F x).reverse else readKey L m W T F x)

theorem execution_eq (hu : usable L m W) (A : ℕ) (T : Call → List ℕ)
    (F : ℕ → ℕ → List ℕ) (b : Bool) :
    execution L m W A T F b = replay L m W A T F b := by sorry

theorem readback (hu : usable L m W) {g δ : ℝ}
    {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ}
    (h : Fourier lib m W g δ (forward L m W A T F)) :
    let D := narrow Main.data m W
    ∃ a : ℕ, ∃ c : Circuit (D.wires+a), ∃ k : ℕ, (k:ℝ) ≤ g ∧
      Billed (Extended lib) c k (execution L m W A T F true) ∧
      Billed (Extended lib) (dagger c) k (execution L m W A T F false) ∧
      (∀ R, Priced lib R →
        c.length ≤ k+squares (execution L m W A T F true)*R ∧
        (dagger c).length ≤ k+squares (execution L m W A T F false)*R) ∧
      ∀ x y, D.valid x y → ‖x‖ = 1 →
        ‖run c (clean D.wires a x) - clean D.wires a y‖ ≤ δ ∧
        ‖run (dagger c) (clean D.wires a y) - clean D.wires a x‖ ≤ δ := by sorry

end FourierSchur.RowEncoding.Driver

/-! The generated table contains, for *each occurrence*, a budget record
and the two chronological streams. Even repeated keys denote exactly
the same stream. A deterministic reader may therefore stop at the first
matching record. -/
namespace FourierSchur.RowEncoding.Driver
open RecursionNodePrint (Record record table Job line line_fast record_fast line_valid
  forest_next child_usable usable)
open A2TM EffectiveLibraryBits TMList
open RowCircuitGenerator (Ticket)
open RecursionNode (fourierChildren)
variable {L m W A d : ℕ}

abbrev Block := Record × Rows Item × Rows Item

def block (L m W A : ℕ) : Block :=
  (record L m W A,⟨codebook L m W A true⟩,⟨codebook L m W A false⟩)

def inventory (L d m W A : ℕ) : List Block :=
  (line L d m W A).map (fun q => block L q.1.val q.2.1.val q.2.2.1.val)

theorem inventory_fast {α : Type} [Data α] {L d m W A : α → ℕ}
    (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun i => Rows.mk (inventory (L i) (d i) (m i) (W i) (A i))) := by sorry

theorem project (L d m W A : ℕ) :
    (inventory L d m W A).map Prod.fst = RecursionNodePrint.table L d m W A := by sorry

theorem inventory_next (h : usable L m W) (d A : ℕ) :
    inventory L (d+1) m W A = [block L m W A] ++
      (fourierChildren L m W).flatMap (fun i => inventory L d i.1 i.2 (A+7)) := by sorry

def fetch (m W A : ℕ) (b : Bool) : List Block → List Item
  | [] => []
  | x::xs =>
    if x.1.1 = m ∧ x.1.2.1 = W ∧ x.1.2.2.1 = A
    then if b then x.2.1.vals else x.2.2.vals
    else fetch m W A b xs

def Sound (L : ℕ) (xs : List Block) : Prop :=
  ∀ x ∈ xs, x = block L x.1.1 x.1.2.1 x.1.2.2.1

theorem inventory_sound (L d m W A : ℕ) : Sound L (inventory L d m W A) := by sorry

theorem lookup {xs : List Block} (h : Sound L xs) (hs : block L m W A ∈ xs) (b : Bool) :
    fetch m W A b xs = codebook L m W A b := by sorry

def readTree (L : ℕ) (ts : Ticket → List ℕ) (xs : List Block) :
    ℕ → ℕ → ℕ → ℕ → Bool → List ℕ
  | 0, _, _, _, _ => []
  | d+1, m, W, A, b =>
    let localShift := fun a => ts (TransformReduction.tokenOf L a,A+4)
    let sub := fun u v => readTree L ts xs d u v (A+7) true
    (fetch m W A b xs).flatMap (fun x =>
      if b then (readKey L m W localShift sub x).reverse else readKey L m W localShift sub x)

theorem descend {xs : List Block} (h : Sound L xs) (hs : block L m W A ∈ xs)
    (hu : usable L m W) (d : ℕ) (ts : Ticket → List ℕ) (b : Bool) :
    readTree L ts xs (d+1) m W A b =
      let l := forward L m W A (fun a => ts (TransformReduction.tokenOf L a,A+4))
        (fun u v => readTree L ts xs d u v (A+7) true)
      if b then l else l.reverse := by sorry

end FourierSchur.RowEncoding.Driver

end
end

-- Row Extension Dual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Simultaneous outer and physical ledgers. An actual printed T call
is expanded using its own Trace. Exact overflow, its inverse, both
prices, and the relative error refer to the final gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice RowRecursionLedger
variable {lib graph : Library} {n j M r d k w : ℕ} {c : Circuit n} {hd : 1 ≤ d}
    {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+k)}
    {P Q : ℕ → ℕ} {H G E ε : ℝ} {l x y : List ℕ}

theorem Paid.under (p : Paid lib c j M H) : Paid (Under lib) c j M H := by sorry

theorem Cut.replace (p : Covers graph lib P Q H (x++y))
    (h : Cut graph M r d hd x (x++y) c j) :
    ∃ u, run u = run c ∧ Billed (Extended (Under graph)) u j (x++y) ∧
      Cut graph M r d hd x (x++y) u j ∧
      Paid (Under lib) u (j+(x.map P).sum+22*(y.map P).sum) ((x++y).map Q).sum H := by sorry

theorem Booked.refine_plain (p : Covers graph lib P Q H l)
    (h : Booked graph M r d k w hu hs G E ε l (fun _ _ _ => True)) :
    Booked graph M r d k w hu hs G E ε l
      (fun _ u i => Paid lib u (i+(l.map P).sum) (l.map Q).sum H) := by sorry

theorem Booked.refine_stop (p : Covers graph lib P Q H (x++y)) (f : ℕ → ℝ)
    (price : Fits graph f) (eq : G+(x.map f).sum+22*(y.map f).sum = E)
    (h : Booked (Under graph) M r d k w hu hs G E ε (x++y)
      (fun _ u i => Cut graph M r d hd x (x++y) u i)) :
    Booked (Under graph) M r d k w hu hs G E ε (x++y)
      (fun _ u i => Cut graph M r d hd x (x++y) u i ∧
        Paid (Under lib) u (i+(x.map P).sum+22*(y.map P).sum) ((x++y).map Q).sum H) := by sorry

variable {V T : ℕ → Σ n, Circuit n} {N L u s B R : ℕ}
  {bills : Change → List ℕ} {a b : Σ n, Circuit n}

def localCharge (a b : Σ n, Circuit n) (B : ℕ) : ℕ → ℕ
  | 0 => a.2.length
  | 1 => b.2.length
  | _+2 => B

def deviceCharge (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | _+2 => B

theorem Book.covers (h : Book V T lib N L M u s w B R H ε bills) (a b : Σ n, Circuit n) :
    Covers (address T a b) lib (localCharge a b B) (deviceCharge B) H
      (itinerary (Rows.pack N L M u s w)) := by sorry

theorem local_charge (a b : Σ n, Circuit n) (B z : ℕ) :
    ((itinerary z).map (localCharge a b B)).sum = 4*B + 3*b.2.length + a.2.length ∧
    ((start z).map (localCharge a b B)).sum = B ∧
    ((rest z).map (localCharge a b B)).sum = 3*B + 3*b.2.length + a.2.length ∧
    ((itinerary z).map (deviceCharge B)).sum = 4*B := by sorry

def Dual (lib : Library) (B : ℕ) (H : ℝ) (T : ℕ → Σ n, Circuit n) (N : ℕ) (h : Input L M u s w)
    (A E g η C : ℝ) (c : ℕ) : Prop :=
  let z := Rows.pack N L M u s w
  let P := gatePrice T N L M u s w
  let hu := (dimensions h).2.2.2.1
  let hs := (dimensions h).2.2.2.2
  ∃ a b : Σ n, Circuit n, (a.2.length:ℝ) ≤ E ∧ (b.2.length:ℝ) ≤ g ∧
    Booked (address T a b) M (retained L u) (2*delta L u) (s-u) w hu hs
      (linearCost L M u s w (fun _ => 0) 0 0 C c)
      (linearCost L M u s w P E g C c) (η+Real.exp (-A*L)) (itinerary z)
      (fun _ v j => Paid lib v (j+(4*B+3*b.2.length+a.2.length)) (4*B) H) ∧
    (η ≤ tolerance A L →
      Booked (Under (address T a b)) M (retained L u) (2*delta L u) (s-u) w hu hs
        (cost L M u s w (fun _ => 0) 0 0 C c)
        (cost L M u s w P E g C c) (Real.exp (-A*L)) (itinerary z)
        (fun _ v j => Cut (address T a b) M (retained L u) (2*delta L u)
          ((cut_ok h).2.1.trans (Nat.le_mul_of_pos_left _ (by decide))) (start z) (itinerary z) v j ∧
          Paid (Under lib) v (j+B+22*(3*B+3*b.2.length+a.2.length)) (4*B) H))

theorem Run.dual {h : Input L M u s w} {A η g C : ℝ} {c : ℕ}
    (p : Run T N h A E g η C c) (b₀ : Book V T lib N L M u s w B R H ε bills) :
    Dual lib B H T N h A E g η C c := by sorry

end FourierSchur.RowExtension

end
end

-- Row Extension Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual circuit, its adjoint, both transcripts, and both error
bounds are quantified together on the promised input and output spaces.
The inverse uses exactly the reverse occurrence list. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice RowRecursionLedger
open RowHalvingScale (TracedMove Bounded Extend)
open AppendInsert (Source restrict)
open AppendPort (lower label)
variable {X : Type} {n m F R : ℕ} {lib : Library} {x : X → Space n} {y : X → Space m}
  {l : List ℕ} {H P ε : ℝ}

abbrev Condition := ∀ n, Circuit n → ℕ → Prop

def Witness (lib : Library) (x : X → Space n) (y : X → Space m)
    (P ε : ℝ) (l : List ℕ) (F R : ℕ) (H : ℝ)
    (test : Condition := fun _ _ _ => True) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ j : ℕ, (j:ℝ) ≤ P ∧
    Billed (Extended lib) c j l ∧ Billed (Extended lib) (dagger c) j l.reverse ∧
    test N c j ∧ Bounded F H l ∧ Bounded F H l.reverse ∧
    c.length ≤ j+F*R ∧ (dagger c).length ≤ j+F*R ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (a : I → ℂ),
      let v := ∑ i, a i • x (f i)
      let z := ∑ i, a i • y (f i)
      ‖v‖ = ‖z‖ ∧
      ‖run c (ReachPad hn v) - ReachPad hm z‖ ≤ ε*‖v‖ ∧
      ‖run (dagger c) (ReachPad hm z) - ReachPad hn v‖ ≤ ε*‖z‖

theorem checked (h : TracedMove lib x y P ε l) (hp : Bounded F H l) (hr : Priced lib R) :
    Witness lib x y P ε l F R H := by sorry

variable {test : Condition}

theorem Witness.replay (h : Witness lib x y P ε l F R H test) :
    TracedMove lib x y P ε l ∧ TracedMove lib y x P ε l.reverse ∧
    RectShift.Move x y (P+((F*R:ℕ):ℝ)) ε ∧ RectShift.Move y x (P+((F*R:ℕ):ℝ)) ε := by sorry

variable {M r d k w : ℕ} {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+k)}

def Realized (lib : Library) (M r d k w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+k))
    (P ε : ℝ) (l : List ℕ) (F R : ℕ) (H : ℝ)
    (test : Condition := fun _ _ _ => True) : Prop :=
  Witness lib (fun q : Source M r d k w =>
    RectShift.front (lower r d k q) (RectEncoder.output hu (label (restrict r d k q))))
    (fun q => RectEncoder.output hs (label q)) P ε l F R H test

theorem Realized.extend (h : Realized lib M r d k w hu hs P ε l F R H test) :
    Extend lib M r d k w hu hs P ε l := by sorry

theorem Realized.extension (h : Realized lib M r d k w hu hs P ε l F R H test) :
    AppendPort.Extension M r d k w hu hs (P+((F*R:ℕ):ℝ)) ε := by sorry

theorem Stopped.realized {hd : 1 ≤ d} {l₁ : List ℕ}
    (h : Stopped lib M r d k w hu hs hd P ε l₁ l)
    (hp : Bounded F H l) (hr : Priced (Under lib) R) :
    Realized (Under lib) M r d k w hu hs P ε l F R H (fun _ c j => Cut lib M r d hd l₁ l c j) := by sorry

variable {V T : ℕ → Σ n, Circuit n} {N N₀ t e L u s G c : ℕ} {A B C δ : ℝ}

def Assembly (V T : ℕ → Σ n, Circuit n) (t N e : ℕ) (A B C : ℝ) (c : ℕ) : Prop :=
  ∀ {lib : Library} {L M u s w G R : ℕ} {δ E g η : ℝ} {lE lF : List ℕ}
    {E' W' : ℕ} {HE HW : ℝ},
    ∀ h : Input L M u s w, (A+1)*L ≤ N →
    (M:ℝ) ≤ Real.exp N → ((s+w:ℕ):ℝ) ≤ Real.exp N →
    G ≤ N^t → Installed V lib N M (s+w) G R δ →
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E η lE) →
    Fourier lib (boundary L M u w) w g (tolerance A L/80) lF →
    Bounded E' HE lE → Bounded W' HW lF →
    let P := M*N^e
    let Q := 4*P+3*W'+E'
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let peak := max H (max HE HW)
    ∃ bills, Book V T lib N L M u s w P R H (tolerance A L) bills ∧
      Four V T lib N L M u s w P R H (tolerance A L) bills ∧
      let script := fullScript L M u s w bills lE lF
      Realized lib M (retained L u) (2*delta L u) (s-u) w
        (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
        (linearCost L M u s w (fun _ => P) E g C c) (η+Real.exp (-A*L)) script Q R peak ∧
      (η ≤ tolerance A L → Realized (Under lib) M (retained L u) (2*delta L u) (s-u) w
        (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
        (cost L M u s w (fun _ => P) E g C c) (Real.exp (-A*L)) script Q (22*R) peak
        (fun _ c j => Cut lib M (retained L u) (2*delta L u)
          ((cut_ok h).2.1.trans (Nat.le_mul_of_pos_left _ (by decide))) (bills ⟨M,u,w,false⟩) script c j))

theorem assemble (hp : Printed T) (hT : Rows52 V T t N₀ e) (hn : N₀ ≤ N) (ha : 0 < A)
    (q : Safe A B C c) : Assembly V T t N e A B C c := by sorry

theorem lemma_5_5 (hp : Printed T) (hT : Rows52 V T t N₀ e) (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ N ≥ N₀, Assembly V T t N e A B C c := by sorry

theorem lemma_5_5_uniform (hp : Printed T) (hT : Rows52 V T t N₀ e) (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A ≥ (1:ℝ), ∀ N ≥ N₀, Assembly V T t N e A B C c := by sorry

end FourierSchur.RowExtension

end
end

-- Permutation Network Audit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The outer device program, the two directions of every matrix bill,
and the payment for each occurrence. This file also records the
computable width, the least stopping index, and both child capacities. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open Model QueryPhysical InteractionLayerNext
open RecursionNode (Weighted)
open RowHalvingPrint (explicitJ initialWidth initBits_eq)
open RowHalvingScale (Input Call calls base Bounded fourier)
open RowHalvingPaid (emit logbook book_bound Compiled allot)
open InitCapacity (factor)
open InitSchedule (size precision fits)
variable {V T : Driver} {lib : Library} {t N₀ N L M r v e A J : ℕ} {B : ℝ}
  {bills : Call → List ℕ} {w : ℕ → ℝ}

theorem runAt_printed {T : Driver} (h : Printed T) : Printed (runAt T) := by sorry

theorem schedule (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    let J := explicitJ L M r A
    let b := initialWidth L M r A
    let q := precision A L
    (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      2*J+4 ≤ L^2 ∧
      (fourier L M r v).length = 6 ∧
      (∀ a ∈ fourier L M r v, 1 ≤ a.1 ∧ a.1 ≤ M ∧ a.2 = v) ∧
      L^5 * ((fourier L M r v).map Prod.fst).sum ≤ 90*M := by sorry

theorem same_bill (h : Input L M r v) (hp : ∀ a ∈ calls L M r v (explicitJ L M r A),
    Paid V T lib t (L^2) L M r v e a (bills a))
    {i : ℕ} {a : Call} (hi : (calls L M r v (explicitJ L M r A))[i]? = some a) :
    let u := runAt T (job L M r v A i)
    u.1 ≤ M*(L^2)^e ∧
    ∃ g ≤ M*(L^2)^e, Billed (Extended lib) u.2 g (emit bills a) ∧
      Billed (Extended lib) (dagger u.2) g (emit bills a).reverse := by sorry

theorem all_prices (hp : ∀ a ∈ calls L M r v J,
    Paid V T lib t N L M r v e a (bills a)) (hw : Weighted lib w) :
    let f := address N L r v
    let as := calls L M r v J
    (as.map (fun a => ((T (f a)).2.length:ℝ))).sum ≤
      ((2*J+4:ℕ):ℝ)*(M*N^e:ℕ) + ((logbook L M r v J bills).map w).sum := by sorry

theorem inner_bounds (hc : Compiled lib L M r v J (M*N^e) (M*N^e)
    (((M:ℝ)/r)*(N:ℝ)^e) (allot A L) bills) (hJ : 2*J+4 ≤ N) :
    let l := logbook L M r v J bills
    Bounded (N*(M*N^e)) (((M:ℝ)/r)*(N:ℝ)^e) l ∧
    Bounded (N*(M*N^e)) (((M:ℝ)/r)*(N:ℝ)^e) l.reverse := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Slices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Length-zero and length-one phases and the exact coherent decomposition by sectors -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

theorem src_packet (x : Images n → ℂ) (a : Digit n) :
    src x a = inSum (Nat.le_of_lt_succ a.isLt) (slice a x) := by sorry

theorem dst_packet (x : Images n → ℂ) (a : Digit n) :
    dst x a = outSum (Nat.le_of_lt_succ a.isLt) (slice a x) := by sorry

theorem tiny_sum (hk : k<2) (h : k≤n) (x : Perm k → ℂ) :
    inSum h x = outSum h x := by sorry

theorem tiny_sector (x : Images n → ℂ) (a : Digit n) (ha : a.val<2) :
    src x a = dst x a := by sorry

def frontier (r : ℕ) (x : Images n → ℂ) (a : Digit n) :=
  if a.val < r then dst x a else src x a
def sectorSum (r : ℕ) (x : Images n → ℂ) := ∑ a, frontier r x a

theorem sectorSum_start (x : Images n → ℂ) :
    sectorSum 2 x = load (FourierCode.code n).input x := by sorry

theorem sectorSum_end (x : Images n → ℂ) (hr : n<r) :
    sectorSum r x = load (FourierCode.code n).output (qft YoungForm.young x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The compact entrance has the two lower records followed by the two
upper packets. The lower scan receives its clock from the first packet. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Stage
open Model SmallUniform RowRecursionPrint
open BitCircuit (code)
open NandCompiler (ket join zeros)
open RowRecursionLedger.Stage (Basis index)
open RowRecursionSplit (leftInput rightInput source)
open AppendInsert (key record restrict)
open LabelConversion (Packed)
variable {M r d h w v : ℕ}

def pairSize (M : ℕ) := Split.span M + Split.span M
def entrance (M r d : ℕ) := Load.compact (pairSize M) (bits M) (body M (r+d))
def loadSize (M r d : ℕ) :=
  Load.room (pairSize M) (bits M) (body M (r+d)) (Scan.space M 0) (Path.work M r d)
theorem canLoad (M : ℕ) : pairSize M+bits M ≤ Scan.space M 0 := by sorry

theorem beforeLoad (M r d : ℕ) : entrance M r d ≤ loadSize M r d := by sorry

theorem afterLoad (M r d : ℕ) : width M r d ≤ loadSize M r d := by sorry

def loader (hm : 1 ≤ M) (r d : ℕ) : Circuit (loadSize M r d) :=
  Load.circuit (pos hm) (canLoad M) (fitsIn M r d)
def pair (i : Basis M r d h w) : Bits (pairSize M) :=
  join (Split.word (record (key (r+d) i.1) false)) (Split.word (record (key (r+d) i.1) true))
def letters (hd : 2 ≤ d) (z : RowRecursionSplit.Input M r d) : Bits (body M (r+d)) :=
  code (⟨(source hd z).2⟩ : Packed M (Fin (r+d)))
def packed (hd : 2 ≤ d) (i : Basis M r d h w) : Bits (entrance M r d) :=
  Load.flat (pair i) (code (index i).2.1) (letters hd (leftInput (index i)))
    (letters hd (rightInput (index i)))
theorem first_bank (i : Basis M r d h w) :
    padBits (canLoad M) (join (pair i) (code (index i).2.1)) =
      padBits (Scan.left M 0) (Scan.lower i.1 (zeros 0)) := by sorry

theorem load_run (hm : 1 ≤ M) (hd : 2 ≤ d) (i : Basis M r d h w) :
    run (loader hm r d) (ReachPad (beforeLoad M r d) (ket (packed hd i))) =
      ReachPad (afterLoad M r d) (ket (initial hd i)) := by sorry

abbrev full (M r d v : ℕ) := max (loadSize M r d) (total M r d v)
def prefixGates (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (v : ℕ) : Circuit (full M r d v) :=
  widen (le_max_left _ _) (loader hm r d) ++ widen (le_max_right _ _) (assemble hm hn v)
def pre (hd : 2 ≤ d) (v : ℕ) (i : Basis M r d h w) :=
  ReachPad ((beforeLoad M r d).trans (le_max_left _ (total M r d v))) (ket (packed hd i))
def post (hd : 2 ≤ d) (v : ℕ) (i : Basis M r d h w) :=
  ReachPad (le_max_right (loadSize M r d) _) (finish hd v i)
theorem prefix_run (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    (i : Basis M r d h w) :
    run (prefixGates hm hn v) (pre hd v i) = post hd v i := by sorry

theorem prefix_both (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    {I : Type} [Fintype I] (f : I → Basis M r d h w) (coef : I → ℂ) :
    let a := ∑ i, coef i • pre hd v (f i)
    let b := ∑ i, coef i • post hd v (f i)
    let u := prefixGates hm hn v
    run u a = b ∧ run (dagger u) b = a := by sorry

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Extension Printer Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary generator for the whole prefix, including the true rounded
cutoff, all placements and the inverse. Invalid requests saturate. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_sub)
open RowRecursionPrint (bits bits_fast digit_fast cutoff_fast request)
open CutWidth (cutoff)
variable {M r d v : ℕ} {L R D V : ℕ → ℕ}

theorem rearrange_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) :
    Fast (fun q => rearrange (L q) (R q) (D q)) := by sorry

theorem park_fast (hl : Fast L) (hd : Fast D) (hv : Fast V) :
    Fast (fun q => park (L q) (D q) (V q)) := by sorry

theorem total_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) (hv : Fast V) :
    Fast (fun q => total (L q) (R q) (D q) (V q)) := by sorry

theorem layout_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => rearrange (L q) (R q) (D q))
      (fun q => layout (hm q) (R q) (D q)) := by sorry

theorem assemble_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hv : Fast V)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => total (L q) (R q) (D q) (V q))
      (fun q => assemble (hm q) (hn q) (V q)) := by sorry

def budget (M r d v : ℕ) :=
  cost M r d + (48+width M r d+2*Guard.size M (header M) (body M d)) +
    (12*RowRecursionPrint.count (bits M)+3+
      29*(48+Guard.size M (header M) (body M d)+2*Guard.size v (header M) (body M d)))

theorem price (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (v : ℕ) :
    (assemble hm hn v).length ≤ budget M r d v ∧
      (dagger (assemble hm hn v)).length ≤ budget M r d v := by sorry

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Encoding Audit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every call is made at its printed integer ticket. The primary and
adjoint circuits, the timing record and the tensor bill all use that
same value of the layer printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RecursionNode (Site program Rates fourierChildren)
open RowHalvingScale (Call tolerance)
open RowRecursionLedger (Fourier)
open RecursionNodePrint (tickets)
open RowHalvingPrint (Token decode)
open TransformReduction (Machine tokenOf token_decode ticket_clock LocalFiles collect_node ready)
open TransformReduction.Local (tokens)
open InteractionLayerNext (Layer61)
variable {V₀ T : Machine} {L m W A e t N₀ : ℕ} {lib : Library}
  {ts : Token → List ℕ} {b : Site → ℕ}

def ticket (L : ℕ) (ts : Token → List ℕ) (a : Call) := ts (tokenOf L a)

theorem actual_log (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L) (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : Schedule L m W A b) (h : LocalFiles V₀ T lib L m W A e ts) :
    ∀ q ∈ program L m W, Have lib L m (A+4) ((L^2)^e) (ticket L ts) q := by sorry

theorem exact_tickets (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L) (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : Schedule L m W A b) (ts : Token → List ℕ) :
    (tape L m W A).flatMap (ticket L ts) = (tokens L m W A).flatMap ts := by sorry

theorem actual (stop : Bool) (layer : Layer61 V₀ T t N₀ e) :
    ∃ k : Rates, ∀ {lib : Library} {L m W A : ℕ},
    N₀ ≤ L^2 → 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) → 855+((A:ℝ)+4+1) ≤ (L:ℝ) →
    (∀ x ∈ tokens L m W A, ready V₀ lib t (L^2) (decode x)) →
    ∃ (b : Site → ℕ) (ts : Token → List ℕ),
    Schedule L m W A b ∧ LocalFiles V₀ T lib L m W A e ts ∧
    ∀ {F : ℕ → ℕ → List ℕ} {g : ℕ → ℕ → ℝ},
    (∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2)
      (tolerance ((A:ℝ)+4) L / 80) (F i.1 i.2)) →
    Fourier (raise stop lib) m W (whole L m W ((L^2)^e) A k b g)
      (Real.exp (-(A:ℝ)*L)) (forward L m W A (ticket L ts) F) ∧
    ∀ f : ℕ → ℝ, ((forward L m W A (ticket L ts) F).map f).sum =
      (((tokens L m W A).flatMap ts).map f).sum +
      ((fourierChildren L m W).map (fun i => ((F i.1 i.2).map f).sum)).sum := by sorry

end FourierSchur.RowEncoding

/-! Expand every Fourier child, down to the actual small-capacity gates.
The billed tape has a plain integer address for each layer call. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RecursionNode (Site Rates treeRate rawPrice_le fourierChildren small_children
  child_precision treeRate_le)
open RecursionNodePrint (usable usable_iff child_usable table_next record planList statement)
open RowRecursionLedger (Fourier)
open RowHalvingPrint (Token decode)
open RowHalvingScale (tolerance)
open RowCircuitGenerator (Ticket sequence)
open Driver (Block Sound readTree inventory block inventory_next inventory_sound)
open TransformReduction (Machine LocalFiles ready serve tape_clock)
open TransformReduction.Local (tokens)
open InteractionLayerNext (Layer61)
variable {V₀ T : Machine} {L m W A d e t N₀ : ℕ} {lib : Library}
  {ts : Ticket → List ℕ}

def allLogs (L d m W A : ℕ) (ts : Ticket → List ℕ) :=
  (RowCircuitGenerator.tape L d m W A).flatMap ts

def Gives (L d m W A : ℕ) (ts : Ticket → List ℕ) (l : List ℕ) : Prop :=
  ∀ f : ℕ → ℝ, (l.map f).sum = ((allLogs L d m W A ts).map f).sum

theorem next (h : usable L m W) (d A : ℕ) :
    RowCircuitGenerator.tape L (d+1) m W A =
      (tokens L m W A).map (fun x => (x,A+4)) ++
      (fourierChildren L m W).flatMap (fun i => RowCircuitGenerator.tape L d i.1 i.2 (A+7)) := by sorry

theorem prices {F : ℕ → ℕ → List ℕ} (xs : List (ℕ × ℕ)) (f : ℕ → ℝ)
    (h : ∀ i ∈ xs, Gives L d i.1 i.2 A ts (F i.1 i.2)) :
    (xs.map (fun i => ((F i.1 i.2).map f).sum)).sum =
      ((((xs.flatMap (fun i => RowCircuitGenerator.tape L d i.1 i.2 A)).flatMap ts).map f).sum) := by sorry

def level (stop : Bool) (lib : Library) : ℕ → Library
  | 0 => lib
  | d+1 => raise stop (level stop lib d)

theorem plain_level (lib : Library) (d : ℕ) : level false lib d = lib := by sorry

theorem level_priced (d : ℕ) (stop : Bool) {R : ℕ} (hr : Priced lib R) :
    Priced (level stop lib d) ((if stop then 22 else 1)^d*R) := by sorry

theorem level_calls {P : ℕ} {B : RowHalvingScale.Call → List ℕ} {q : Site}
    (d : ℕ) (stop : Bool) (h : Have lib L m A P B q) :
    Have (level stop lib d) L m A P B q := by sorry

/-- A shift may carry a tensor log or a literal TM-address log.
The elementary bill is kept independent of this choice. -/
def Segment (lib : Library) (L e : ℕ) (z : Ticket) (l : List ℕ) : Prop :=
  let a := decode z.1
  ∀ hd : 1 ≤ a.change.alphabet, RowHalvingScale.Shift lib a.change.cap a.change.alphabet
    a.change.limit hd (RowHalvingPaid.time a) (a.change.cap*((L^2)^e):ℕ) (tolerance z.2 L) l

theorem segment {z : Ticket} {l : List ℕ}
    (h : TransformReduction.actual V₀ T lib L e z l) : Segment lib L e z l := by sorry

theorem use_segment {b : Site → ℕ}
    (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L) (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : Schedule L m W A b)
    (h : ∀ z ∈ (tokens L m W A).map (fun x => (x,A+4)), Segment lib L e z (ts z))
    (d : ℕ) (stop : Bool) :
    ∀ q ∈ RecursionNode.program L m W,
      Access (level stop lib d) L m (A+4) ((L^2)^e) (ticket L (fun x => ts (x,A+4))) q := by sorry

theorem tree (stop : Bool) :
    ∃ c : ℕ, ∀ {L m W A d e : ℕ} {lib : Library} {ts : Ticket → List ℕ},
    usable L m W → (m:ℝ) ≤ Real.exp L → m < 2^d →
    1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) →
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, Segment lib L e z (ts z)) →
    ∀ {xs : List Block}, Sound L xs → inventory L d m W A ⊆ xs →
    let l := readTree L ts xs d m W A true
    Fourier (level stop lib d) m W (2*treeRate L c ((L^2)^e:ℕ)*m)
      (Real.exp (-(A:ℝ)*L)) l ∧ Gives L d m W A ts l ∧
    l.reverse = readTree L ts xs d m W A false := by sorry

end FourierSchur.RowEncoding

/-! Exact multiplicity, tensor volume and maximum dimension for the
entire recursion, measured against the binary table generator. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RecursionNode (volume treeRate_le Request expand_priced basis_geometry)
open RecursionNodePrint (usable usable_iff)
open RowCircuitGenerator (Ticket restore)
open TransformReduction (Machine ready serve tape_clock)
open RowHalvingPrint (decode)
open RowRecursionLedger (Fourier)
open RowHalvingScale (Bounded)
open InteractionLayerNext (Layer61)
open Recursion (radius)
variable {L d m W A n e t N₀ : ℕ} {V₀ T : Machine} {lib : Library}
  {ts : Ticket → List ℕ} {l : List ℕ}

theorem indicator (x : ℕ) (xs : List ℕ) :
    (xs.map (fun y => if y = x then (1:ℝ) else 0)).sum = (xs.count x : ℝ) := by sorry

theorem Gives.perm (h : Gives L d m W A ts l) : l.Perm (allLogs L d m W A ts) := by sorry

theorem bound_sum (xs : List Ticket)
    (h : ∀ z ∈ xs, TransformReduction.actual V₀ T lib L e z (ts z)) :
    squares (xs.flatMap ts) ≤ volume (xs.map (restore L))*((L^2)^e) := by sorry

theorem bound_logs (h : Gives L d m W A ts l)
    (ha : ∀ z ∈ RowCircuitGenerator.tape L d m W A, TransformReduction.actual V₀ T lib L e z (ts z))
    (hb : volume ((RowCircuitGenerator.tape L d m W A).map (restore L)) ≤ 2*L^6*m)
    (hr : ∀ r ∈ (RowCircuitGenerator.tape L d m W A).map (restore L),
      max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius m W) :
    Bounded (2*L^6*m*((L^2)^e)) (radius m W*((L^2)^e:ℕ)) l := by sorry

def count (L m e c : ℕ) := (L:ℝ)^(c+6)*((1:ℝ)+((L^2)^e:ℕ))*m

def Complete (stop : Bool) (V₀ T : Machine) (lib : Library) (L d m W A e c : ℕ) (δ : ℝ) :=
  ∃ (ts : Ticket → List ℕ) (l : List ℕ),
    l = Driver.readTree L ts (Driver.inventory L d m W A) d m W A true ∧
    l.reverse = Driver.readTree L ts (Driver.inventory L d m W A) d m W A false ∧
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, TransformReduction.actual V₀ T lib L e z (ts z)) ∧
    l.Perm (allLogs L d m W A ts) ∧
    Bounded (2*L^6*m*((L^2)^e)) (radius m W*((L^2)^e:ℕ)) l ∧
    Fourier (level stop lib d) m W (count L m e c) δ l

theorem compile (stop : Bool) (layer : Layer61 V₀ T t N₀ e) :
    ∃ c : ℕ, ∀ {lib : Library} {L d m W A : ℕ} {δ : ℝ},
    N₀ ≤ L^2 → usable L m W → (m:ℝ) ≤ Real.exp L → m < 2^d → 0 < A →
    1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) → Real.exp (-(A:ℝ)*L) ≤ δ →
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, ready V₀ lib t (L^2) (decode z.1)) →
    Complete stop V₀ T lib L d m W A e c δ := by sorry

theorem at_precision (stop : Bool) (layer : Layer61 V₀ T t N₀ e) :
    ∃ c : ℕ, ∀ {lib : Library} {k n W : ℕ} {ε : ℝ},
    2 ≤ k → N₀ ≤ (2000*k)^2 → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ k →
    (∀ z ∈ RowCircuitGenerator.tape (2000*k) (2*k+1) n W 1,
      ready V₀ lib t ((2000*k)^2) (decode z.1)) →
    Complete stop V₀ T lib (2000*k) (2*k+1) n W 1 e c ε := by sorry

theorem Complete.both {stop : Bool} {c : ℕ} {δ : ℝ}
    (hc : Complete stop V₀ T lib L d m W A e c δ) :
    let D := GateBounds.narrow Main.data m W
    ∃ (ts : Ticket → List ℕ) (l : List ℕ) (a : ℕ) (u : Model.Circuit (D.wires+a)) (k : ℕ),
      l = Driver.readTree L ts (Driver.inventory L d m W A) d m W A true ∧
      l.reverse = Driver.readTree L ts (Driver.inventory L d m W A) d m W A false ∧
      (∀ z ∈ RowCircuitGenerator.tape L d m W A,
        TransformReduction.actual V₀ T lib L e z (ts z)) ∧
      l.Perm (allLogs L d m W A ts) ∧
      Bounded (2*L^6*m*((L^2)^e)) (radius m W*((L^2)^e:ℕ)) l ∧
      (k:ℝ) ≤ count L m e c ∧
      Billed (Extended (level stop lib d)) u k l ∧
      Billed (Extended (level stop lib d)) (Model.dagger u) k l.reverse ∧
      (∀ R, Priced lib R →
        u.length ≤ k+squares l*((if stop then 22 else 1)^d*R) ∧
        (Model.dagger u).length ≤ k+squares l.reverse*((if stop then 22 else 1)^d*R)) ∧
      ∀ x y, D.valid x y → ‖x‖ = 1 →
        ‖Model.run u (Model.clean D.wires a x) - Model.clean D.wires a y‖ ≤ δ ∧
        ‖Model.run (Model.dagger u) (Model.clean D.wires a y) - Model.clean D.wires a x‖ ≤ δ := by sorry

end FourierSchur.RowEncoding

/-! Cost the fully stopped Algorithm 5.3 at every node without multiplying
all ancestors' control factors onto all descendants. The complete price
of a child is charged only inside its site's existing controlled budget.
The geometric contraction absorbs these costs. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RecursionNode (Site treeRate treeRate_le rawPrice_le child_precision fourierChildren
  small_children)
open RowHalvingScale (Call tolerance)
open RowHalvingPrint (Token decode)
open TransformReduction (Machine LocalFiles ready)
open RecursionNodePrint (usable usable_iff child_usable)
open RowRecursionLedger (Fourier under_priced)
open GateBounds (narrow)
open InteractionLayerNext (Layer61)
variable {L m W A P R d e t N₀ : ℕ} {q : Site} {lib : Library} {T V₀ : Machine}

theorem cash {s : Call → List ℕ} (h : Have lib L m A P s q) (hr : Priced lib R) :
    Have lib L m A (P*(1+R)) (fun _ => []) q := by sorry

theorem empty_forward (hl : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (A : ℕ) :
    forward L m W A (fun _ => []) (fun _ _ => []) = [] := by sorry

theorem stopped_tree :
    ∃ c : ℕ, ∀ {L m W A d e R : ℕ} {V₀ T : Machine} {lib : Library}
      {ts : RowCircuitGenerator.Ticket → List ℕ},
    usable L m W → (m:ℝ) ≤ Real.exp L → m < 2^d →
    1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) → Priced lib R →
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, TransformReduction.actual V₀ T lib L e z (ts z)) →
    (narrow Main.data m W).both (2*treeRate L c (((L^2)^e)*(1+R):ℕ)*m)
      (Real.exp (-(A:ℝ)*L)) := by sorry

theorem stopped (layer : Layer61 V₀ T t N₀ e) :
    ∃ c : ℕ, ∀ {lib : Library} {L d m W A R : ℕ} {δ : ℝ},
    N₀ ≤ L^2 → usable L m W → (m:ℝ) ≤ Real.exp L → m < 2^d → 0 < A →
    1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) → Real.exp (-(A:ℝ)*L) ≤ δ → Priced lib R →
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, ready V₀ lib t (L^2) (decode z.1)) →
    (narrow Main.data m W).both
      ((L:ℝ)^(c+6)*((1:ℝ)+(((L^2)^e)*(1+R):ℕ))*m) δ := by sorry

end FourierSchur.RowEncoding

end
end
end
end
end

-- Row Extension Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2 at the paper's original prices. The Fourier and child
subroutines have their ordinary gate-level interfaces. Each layer call
also has a physical device ledger, integrated into the final circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice
variable {V T : ℕ → Σ n, Circuit n} {N N₀ e t B L M u s w c : ℕ}
  {A D C H E g η : ℝ} {lib : Library}

def Complete (V T : ℕ → Σ n, Circuit n) (t N e : ℕ) (A D C : ℝ) (c : ℕ) : Prop :=
  ∀ {lib : Library} {L M u s w G R : ℕ} {δ E g η : ℝ},
    ∀ h : Input L M u s w, (A+1)*L ≤ N →
    (M:ℝ) ≤ Real.exp N → ((s+w:ℕ):ℝ) ≤ Real.exp N →
    G ≤ N^t → Installed V lib N M (s+w) G R δ →
    ((s*w:ℕ):ℝ) ≤ Real.exp (D*L) → 7 ≤ (L:ℝ) → 840+5*D+(A+1) ≤ (L:ℝ) →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      RowRecursionChild.Encoder M (rows L u s) (width M u w) hp E η) →
    (GateBounds.narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    let B := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    (∃ bills, Book V T lib N L M u s w B R H (tolerance A L) bills ∧
      Four V T lib N L M u s w B R H (tolerance A L) bills) ∧
    Dual lib B H T N h A E g η C c

theorem complete (hp : Printed T) (hT : Rows52 V T t N₀ e)
    (hn : N₀ ≤ N) (ha : 0 < A) (q : Safe A D C c) : Complete V T t N e A D C c := by sorry

theorem algorithm_5_2 (hp : Printed T) (hT : Rows52 V T t N₀ e) (A D : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ N ≥ N₀, Complete V T t N e A D C c := by sorry

theorem algorithm_5_2_uniform (hp : Printed T) (hT : Layer61 V T t N₀ e)
    (D : ℝ) (hb : 0 ≤ D) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A ≥ (1:ℝ), ∀ N ≥ N₀, Complete V T t N e A D C c := by sorry

theorem Dual.physical {h : Input L M u s w} (p : Dual lib B H T N h A E g η C c) :
    let P := gatePrice T N L M u s w
    let hu := (dimensions h).2.2.2.1
    let hs := (dimensions h).2.2.2.2
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (linearCost L M u s w P E g C c) (η + Real.exp (-A*L)) ∧
    (η ≤ tolerance A L → AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (cost L M u s w P E g C c) (Real.exp (-A*L))) := by sorry

end FourierSchur.RowExtension

end
end

-- Permutation Network Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3. One physical circuit, one list of actual device keys,
and one matrix ledger. The circuit is fixed before a matrix price is
chosen. The uniform statements concern the instructions, the signed
device calls and the packed converters. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open Model QueryPhysical InteractionLayerNext EffectiveLibraryBits A2TM
open RowHalvingScale (Input Call Bounded calls fourier rect tolerance overhead)
open RowHalvingPrint (explicitJ initialWidth)
open InitCapacity (factor)
open InitSchedule (size fits precision)
open InitLaunch (Domain)
open RowHalvingPaid (emit logbook)
open RowRecursionPrice (boundary)
open RecursionNode (Weighted)
open RowRecursionLedger (Under)
variable {V T : Driver} {lib : Library} {t N₀ N L M r v e A J : ℕ} {B : ℝ}
  {bills : Call → List ℕ} {x y : Device}

def catalog (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let A := Nat.clog 2 z.unpair.1.unpair.2
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  let J := explicitJ L M r A
  (initialWidth L M r A,J,TMList.Rows.mk (program (L^2) L M r v J),
    TMList.Rows.mk (RowHalvingPrint.bridges L M r J))

theorem catalog_fast : Fast catalog := by sorry

theorem catalog_job (L M r v A i : ℕ) :
    let J := explicitJ L M r A
    catalog (job L M r v A i) = (initialWidth L M r A,J,
      TMList.Rows.mk (program (L^2) L M r v J),TMList.Rows.mk (RowHalvingPrint.bridges L M r J)) := by sorry

def tariff (M N e J : ℕ) (x y : Device) (l : List ℕ) (w : ℕ → ℝ) : ℝ :=
  22*(((2*J+4:ℕ):ℝ)*(M*N^e:ℕ) + (l.map w).sum) +
    66*((x.2.length:ℝ)+y.2.length)

def Realized {X : Type} {n m : ℕ} (P : Driver) (u : X → Space n) (z : X → Space m)
    (B δ : ℝ) (keys : List ℕ) (lib : Library) (fee : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ K, ∃ hu : n ≤ K, ∃ hz : m ≤ K, ∃ c : Circuit K, ∃ g : ℕ, (g:ℝ) ≤ B ∧
    Billed (Extended (Under (raw P))) c g keys ∧
    Billed (Extended (Under (raw P))) (dagger c) g keys.reverse ∧
    (∀ w, Weighted lib w → (c.length:ℝ) ≤ B + fee w ∧ ((dagger c).length:ℝ) ≤ B + fee w) ∧
    ∀ i, ‖run c (ReachPad hu (u i)) - ReachPad hz (z i)‖ ≤ δ ∧
      ‖run (dagger c) (ReachPad hz (z i)) - ReachPad hu (u i)‖ ≤ δ

theorem realize {X : Type} {n m : ℕ} {u : X → Space n} {z : X → Space m} {δ : ℝ}
    (h : Input L M r v) (hp : ∀ a ∈ calls L M r v J,
      Paid V T lib t N L M r v e a (bills a))
    (hr : Executed (devices T x y) u z B δ (tape N L M r v J)
      (actualCost T x y (address N L r v) (calls L M r v J))) :
    Realized (devices T x y) u z B δ ((program N L M r v J).map Prod.fst) lib
      (tariff M N e J x y (logbook L M r v J bills)) := by sorry

def Occurrences (T : Driver) (lib : Library) (L M r v A e : ℕ)
    (bills : Call → List ℕ) : Prop :=
  let N := L^2
  let J := explicitJ L M r A
  ∀ (i : ℕ) (a : Call), (calls L M r v J)[i]? = some a →
    let u := runAt T (job L M r v A i)
    u = Rows.directed (T (address N L r v a)) a.change.inverse ∧
    u.1 ≤ M*N^e ∧
    ∃ g ≤ M*N^e, Billed (Extended lib) u.2 g (emit bills a) ∧
      Billed (Extended lib) (dagger u.2) g (emit bills a).reverse

theorem linked (ht : Printed T) (hT : Layer61 V T t N₀ e) (B : ℝ) (hB : 0 ≤ B) :
    Fast catalog ∧ Printed (runAt T) ∧ Printed jump ∧ Rows52 V T t N₀ e ∧
    ∃ K C : ℝ, ∃ i j : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v : ℕ},
    ∀ h : Input L M r v, N₀ ≤ L^2 → ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1) ≤ (L:ℝ) →
    let N := L^2
    let J := explicitJ L M r A
    let b := initialWidth L M r A
    let d := RowHalvingScale.base L r
    let q := precision A L
    (∀ a ∈ calls L M r v J, Ready V lib t N M a) →
    (∀ k < J, ¬ fits M q (size d k)) ∧ fits M q (size d J) ∧
    J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size d J + M ≤ 2^b ∧
    (program N L M r v J).length = 2*J+10 ∧ (calls L M r v J).length = 2*J+4 ∧
    (fourier L M r v).length = 6 ∧ L^5 * ((fourier L M r v).map Prod.fst).sum ≤ 90*M ∧
    ∃ bills : Call → List ℕ,
      (∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a)) ∧
      Occurrences T lib L M r v A e bills ∧
      let l := logbook L M r v J bills
      let H := ((M:ℝ)/r)*(N:ℝ)^e
      Bounded (N*(M*N^e)) H l ∧ Bounded (N*(M*N^e)) H l.reverse ∧
      ∀ x y : Device, Child x (rect L M r v) v (tolerance A L / 80) →
        Child y (boundary L M r v) v (tolerance A L / 80) →
        Realized (devices T x y)
          (fun z : Domain M r v => InitWires.src z.val)
          (RowHalving.permutation (RowHalvingScale.data h).2.2.1)
          (overhead L M A B K C i j) (Real.exp (-(A:ℝ)*L))
          ((program N L M r v J).map Prod.fst) lib (tariff M N e J x y l) := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Advance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Only the selected sector contributes to the norm error of one coherent step -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

def Advances (hn : W n≤N) (C : Circuit N) (k : ℕ) (δ : ℝ) :=
  ∀ x : SmallCapacity.Inputs n, ‖run C (ReachPad hn (sectorSum k x.val)) -
    ReachPad hn (sectorSum (k+1) x.val)‖ ≤ δ

theorem idle_frontier (k : ℕ) (a : Digit n) (h : a.val≠k)
    (hi : packetIdle (Nat.le_of_lt_succ a.isLt) hn C) (x : Images n → ℂ) :
    run C (ReachPad hn (frontier k x a)) - ReachPad hn (frontier (k+1) x a) = 0 := by sorry

theorem selected_frontier (a : Digit n) (hk : 2≤a.val) (hd : 0≤δ)
    (he : packetSelected (Nat.le_of_lt_succ a.isLt) hn C δ) (x : SmallCapacity.Inputs n) :
    ‖run C (ReachPad hn (frontier a.val x.val a)) -
      ReachPad hn (frontier (a.val+1) x.val a)‖ ≤ δ := by sorry

theorem advance_of_sectors (hk : 2≤k) (h : k≤n) (hd : 0≤δ)
    (he : packetSelected h hn C δ)
    (hi : ∀ m (hm : m≤n), m≠k → packetIdle hm hn C) : Advances hn C k δ := by sorry

theorem sectorGate_advances (hk : 2≤k) (h : k≤n) (D : ℕ) :
    Advances (capData n D) (sectorGate hk h D) k (((2:ℝ)^D)⁻¹) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directions and the complete width, including workspace,
fit the stable-sorting allowance of the split. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
namespace FourierSchur.RowExtensionPrinter.Stage
open Model SmallUniform
open RowRecursionPrint
open RowRecursionPrint.Stage (allowance)
variable {M r d v : ℕ}

theorem charge (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : v ≤ M) :
    budget M r d v + 6*total M r d v ≤ 200000*allowance M := by sorry

theorem charged (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : v ≤ M) :
    let C := assemble hm hn v
    C.length + 6*total M r d v ≤ AppendRoute.fee M ∧
      (dagger C).length + 6*total M r d v ≤ AppendRoute.fee M := by sorry

end FourierSchur.RowExtensionPrinter.Stage

end

-- Small Uniform Chronology Skip Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A telescoping error bound for the printed ordered product over lengths -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

def PacketAction (hn : W n≤N) (C : Circuit N) (δ : ℝ) :=
  ∀ x : SmallCapacity.Inputs n,
    ‖run C (ReachPad hn (load (FourierCode.code n).input x.val)) -
      ReachPad hn (load (FourierCode.code n).output (qft YoungForm.young x.val))‖ ≤ δ

theorem sector_product {U : ℕ → Circuit N} (h : ∀ i<r, Advances hn (U i) (i+2) δ)
    (x : SmallCapacity.Inputs n) :
    ‖run (rowRange U r) (ReachPad hn (sectorSum 2 x.val)) -
      ReachPad hn (sectorSum (r+2) x.val)‖ ≤ (r:ℝ)*δ := by sorry

theorem sector_complete {U : ℕ → Circuit N} (hr : n<r+2)
    (h : ∀ i<r, Advances hn (U i) (i+2) δ) :
    PacketAction hn (rowRange U r) ((r:ℝ)*δ) := by sorry

theorem sector_trivial (hn : W n ≤ N) (h : n<2) :
    PacketAction hn [] 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prefix up to the two length fields. The split already includes
both conversions and every padding and clock wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket)
open RowRecursionLedger.Stage (Basis)
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrint.Stage (allowance)
variable {M r d h w v : ℕ} {L R D V : ℕ → ℕ}

theorem pairSize_fast (hl : Fast L) : Fast (fun q => pairSize (L q)) := by sorry

theorem loadSize_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) :
    Fast (fun q => loadSize (L q) (R q) (D q)) := by sorry

theorem load_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => loadSize (L q) (R q) (D q))
      (fun q => loader (hm q) (R q) (D q)) := by sorry

abbrev sepSize (M r d : ℕ) := max (loadSize M r d) (rearrange M r d)
def separate (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : Circuit (sepSize M r d) :=
  widen (le_max_left _ _) (loader hm r d) ++
    widen ((fromStage M r d).trans (le_max_right _ _)) (gates hm hn) ++
    widen (le_max_right _ _) (layout hm r d)
theorem sepIn (M r d : ℕ) : entrance M r d ≤ sepSize M r d := by sorry

theorem sepOut (M r d : ℕ) : Guard.size M (header M) (body M d) ≤ sepSize M r d := by sorry

theorem separate_run (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (i : Basis M r d h w) :
    run (separate hm hn) (ReachPad (sepIn M r d) (ket (packed hd i))) =
      ReachPad (sepOut M r d) (ket (raw hd i)) := by sorry

theorem separate_print (hl : Fast L) (hr : Fast R) (hd : Fast D)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => sepSize (L q) (R q) (D q))
      (fun q => separate (hm q) (hn q)) := by sorry

theorem prefix_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hv : Fast V)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => full (L q) (R q) (D q) (V q))
      (fun q => prefixGates (hm q) (hn q) (V q)) := by sorry

theorem load_estimate (hm : 1 ≤ M) (r d : ℕ) :
    entrance M r d ≤ width M r d ∧ loadSize M r d ≤ 2*width M r d+3 ∧
      (loader hm r d).length ≤ 48+3*width M r d := by sorry

theorem complete_price (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : v ≤ M) :
    (prefixGates hm hn v).length + 6*full M r d v ≤ 600000*allowance M ∧
    (separate hm hn).length + 6*sepSize M r d ≤ 600000*allowance M := by sorry

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Small Uniform Chronology Skip Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary machine for every coherent capacity call and its dagger -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

def capRows (q j : ℕ) := sectorGate (Nat.succ_le_succ (level_pos q j)) (level_lt q j) q.unpair.2
def capWidth (q : ℕ) := capacityWidth (degree q) q.unpair.2
def capList (q : ℕ) : Circuit (capWidth q) := rowRange (capRows q) (count q)
theorem capWidth_fast : Fast capWidth := by sorry

theorem capList_print : Uniform parameters capWidth capList := by sorry

theorem capList_action (q : ℕ) :
    PacketAction (capData (degree q) q.unpair.2) (capList q)
      ((count q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹) := by sorry

theorem coherent_generated :
    Fast capWidth ∧ Uniform parameters capWidth capList ∧
    Uniform parameters capWidth (fun q => dagger (capList q)) ∧
    ∀ q, PacketAction (capData (degree q) q.unpair.2) (capList q)
      ((count q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete request for the compact split and control. The two
directions share all wires, the cutoff computation, and the gate bill. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_sub)
open RowRecursionPrint (cutoff_fast)
open RowRecursionPrint.Stage (allowance)
open CutWidth (cutoff)
variable {M r d w : ℕ}

def cap (q : ℕ) := q.unpair.1.unpair.1+1
def small (q : ℕ) := min q.unpair.2.unpair.1 (2*cap q)
def kept (q : ℕ) := min q.unpair.1.unpair.2 (2*cap q-small q)
def window (q : ℕ) := small q*cutoff (cap q) (kept q+small q) q.unpair.2.unpair.2

theorem positive (q : ℕ) : 1 ≤ cap q := by sorry

theorem valid (q : ℕ) : kept q+small q ≤ 2*cap q := by sorry

abbrev physicalWidth (q : ℕ) := full (cap q) (kept q) (small q) (window q)
abbrev physical (q : ℕ) : Circuit (physicalWidth q) := prefixGates (positive q) (valid q) (window q)
theorem clip {x y : ℕ → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun q => min (x q) (y q)) := by sorry

theorem minus {x y : ℕ → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun q => x q-y q) := by sorry

theorem left_fast : Fast (fun q : ℕ => q.unpair.1.unpair) := by sorry

theorem right_fast : Fast (fun q : ℕ => q.unpair.2.unpair) := by sorry

theorem cap_fast : Fast cap := by sorry

theorem small_fast : Fast small := by sorry

theorem kept_fast : Fast kept := by sorry

theorem window_fast : Fast window := by sorry

theorem sizes : Fast cap ∧ Fast kept ∧ Fast small ∧ Fast window := by sorry

theorem split_binary :
    Uniform parameters (fun q => sepSize (cap q) (kept q) (small q))
      (fun q => separate (positive q) (valid q)) ∧
    Uniform parameters (fun q => sepSize (cap q) (kept q) (small q))
      (fun q => dagger (separate (positive q) (valid q))) := by sorry

theorem physical_binary :
    Uniform parameters (fun q => full (cap q) (kept q) (small q) (window q))
      (fun q => prefixGates (positive q) (valid q) (window q)) ∧
    Uniform parameters (fun q => full (cap q) (kept q) (small q) (window q))
      (fun q => dagger (prefixGates (positive q) (valid q) (window q))) := by sorry

def chain (M r d w : ℕ) (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : Σ n, Circuit n :=
  ⟨full M r d (d*cutoff M (r+d) w),prefixGates hm hn (d*cutoff M (r+d) w)⟩

theorem physical_exact (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (w : ℕ) :
    let q := RowRecursionPrint.request (M-1) r d w
    (⟨physicalWidth q,physical q⟩ : Σ n, Circuit n) = chain M r d w hm hn := by sorry

theorem physical_price (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : d*cutoff M (r+d) w ≤ M) :
    let q := RowRecursionPrint.request (M-1) r d w
    (physical q).length+6*physicalWidth q ≤ 600000*allowance M ∧
    (dagger (physical q)).length+6*physicalWidth q ≤ 600000*allowance M := by sorry

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Extension Printer Typed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The generated splitter inserted in the original vector-valued
extension. Only the two zero-NAND wire permutations at the boundary
use the abstract encoding. The split and test bills include all work. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtensionPrinter.Stage
open Model NandCompiler AppendInsert QueryPhysical
open RowHalvingScale (Shift)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursion (entry ideal splitPrice tested_error rawBits)
open RowRecursionLedger.Stage (Basis index old)
open RowRecursionSplit (leftInput rightInput)
open BitCircuit (code)
open RowRecursionPrint.Stage (allowance)
variable {M r d Δ h w : ℕ} {A B L G δ t : ℝ} {lib : Library} {l : List ℕ}

theorem front_layout (hd : 2 ≤ d) (i : Basis M r d h w) :
    code (Ports.front hd (index i)) = packed hd i := by sorry

theorem back_layout (hd : 2 ≤ d) (i : Basis M r d h w) :
    code (Ports.back hd (index i)) = raw hd i := by sorry

theorem block (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun i : Basis M r d h w => ket (code (old hd (index i))))
      (fun i => ket (rawBits (d:=d) (by omega) (index i))) (2*AppendRoute.fee M) := by sorry

theorem tested (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w v : ℕ) :
    Reach (RowRecursionLength.unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (RowRecursion.tested (by omega) t v) (splitPrice M) := by sorry

theorem ready (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (hδ : 0 ≤ δ)
    (hc : Shift lib M (r+2*Δ) w (by omega) (parameter L Δ) G δ l) :
    RowRecursionLedger.Step lib (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (entry (by omega))
      (ideal (by omega) (parameter L Δ) (cutoff M (r+2*Δ) w))
      ((RowRecursionLength.cost M:ℝ)+G+splitPrice M) (δ + Real.exp (-A*L)) l := by sorry

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Small Uniform Chronology Skip Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One binary input convention for every capacity including zero and one -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

def capRequest (q : ℕ) := request q.unpair.1 q.unpair.2
def rawWidth (q : ℕ) := capWidth (capRequest q)
def rawCount (q : ℕ) := q.unpair.1-1
def rawCapacity (q : ℕ) : Circuit (rawWidth q) := rowRange (capRows (capRequest q)) (rawCount q)

theorem capRequest_fast : Fast capRequest := by sorry

theorem rawWidth_fast : Fast rawWidth := by sorry

theorem rawCount_fast : Fast rawCount := by sorry

theorem rawCapacity_print : Uniform parameters rawWidth rawCapacity := by sorry

theorem record_mono (h : k≤n) : W k ≤ W n := by sorry

theorem capDecoded (q : ℕ) :
    q.unpair.1 ≤ degree (capRequest q) ∧
    (capRequest q).unpair.2=q.unpair.2 ∧
    (2≤q.unpair.1 → degree (capRequest q)=q.unpair.1 ∧ count (capRequest q)=rawCount q) := by sorry

theorem rawFit (q : ℕ) : W q.unpair.1 ≤ rawWidth q := by sorry

theorem packet_retarget (h : m=n) (hm : W m≤N) (ha : PacketAction hn C δ) :
    PacketAction hm C δ := by sorry

theorem rawCapacity_action (q : ℕ) :
    PacketAction (rawFit q) (rawCapacity q) ((rawCount q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Integrated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary request drives the generated compact splitter and the
four oriented layer calls. The assembly uses the split on its actual
packed words, with the two zero-cost boundary permutations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension.Integrated
open Model QueryPhysical InteractionLayerNext RowRecursionPrice EffectiveLibraryBits
open SmallUniform (nplus nprod max_fast)
open RowExtensionPrinter.Stage (separate sepSize separate_print loadSize_fast rearrange_fast)
open EffectiveLibraryBinary (nat_sub)

def fields (z : ℕ) :=
  let L := z.unpair.1.unpair.2
  let M := z.unpair.2.unpair.1.unpair.1
  let u := z.unpair.2.unpair.1.unpair.2
  (M,retained L u,2*delta L u)

def expand (M r d : ℕ) := max 1 (max M (r+d))

theorem room (M r d : ℕ) : r+d ≤ 2*expand M r d := by sorry

def device (M r d : ℕ) : Σ n, Circuit n :=
  ⟨sepSize (expand M r d) r d,separate (le_max_left _ _) (room M r d)⟩

def splitDevice (z : ℕ) := device (fields z).1 (fields z).2.1 (fields z).2.2

theorem binary {M R D : ℕ → ℕ} (m : Fast M) (r : Fast R) (d : Fast D)
    (hm : ∀ q, 1 ≤ M q) (hn : ∀ q, R q+D q ≤ 2*M q) :
    Printed (fun q => ⟨sepSize (M q) (R q) (D q),separate (hm q) (hn q)⟩) := by sorry

theorem device_printed {M R D : ℕ → ℕ} (m : Fast M) (r : Fast R) (d : Fast D) :
    Printed (fun q => device (M q) (R q) (D q)) := by sorry

theorem caps_fast {L M u : ℕ → ℕ} (l : Fast L) (m : Fast M) (a : Fast u) :
    Fast (fun z => (M z,retained (L z) (u z),2*delta (L z) (u z))) := by sorry

theorem leading : Fast (fun z : ℕ => z.unpair.1.unpair.2) := by sorry

theorem middle : Fast (fun z : ℕ => z.unpair.2.unpair.1.unpair) := by sorry

theorem fields_fast : Fast fields := by sorry

theorem split_printed : Printed splitDevice := by sorry

theorem device_exact {M r d : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ M) :
    device M r d = ⟨sepSize M r d,separate hm (by omega : r+d ≤ 2*M)⟩ := by sorry

theorem split_exact {N L M u s w : ℕ} (h : Input L M u s w) :
    let hm := (scale h).2.2.2
    let hn := (dimensions h).1.trans_le h.site
    splitDevice (Rows.pack N L M u s w) =
      ⟨sepSize M (retained L u) (2*delta L u),
       separate hm (by omega : retained L u+2*delta L u ≤ 2*M)⟩ := by sorry

open Model NandCompiler QueryPhysical RowRecursionLedger
open AppendInsert (parameter parameter_gt Source)
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm)

theorem plan {A B C : ℝ} {c : ℕ} (decode : Decoder A B C c) :
    Plan Stopped A B C c := by sorry

variable {V T : ℕ → Σ n, Circuit n} {t N₀ e : ℕ}

theorem both (hp : Printed T) (hT : Rows52 V T t N₀ e) (A B : ℝ) (ha : 0 < A) :
    Printed splitDevice ∧ (∀ i, Printed (Rows.execute T i)) ∧
    ∃ C : ℝ, ∃ c : ℕ, ∀ N ≥ N₀,
      Assembly V T t N e A B C c ∧ Complete V T t N e A B C c := by sorry

theorem family (hp : Printed T) (hT : Layer61 V T t N₀ e) (B : ℝ) (hb : 0 ≤ B) :
    Printed splitDevice ∧ (∀ i, Printed (Rows.execute T i)) ∧
    ∃ C : ℝ, ∃ c : ℕ, ∀ A ≥ (1:ℝ), ∀ N ≥ N₀,
      Assembly V T t N e A B C c ∧ Complete V T t N e A B C c := by sorry

end FourierSchur.RowExtension.Integrated

end
end

-- Small Uniform Chronology Skip Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A common cost bound for every controlled length, with binary accuracy exponent -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

def capExponent (n : ℕ) (δ : ℝ) := SmallQFT.accuracy (δ/((n:ℝ)+1))

def RawRate (A : ℝ) (s : ℕ) := ∀ k : ℕ, ∀ ε : ℝ, 2≤k → 0<ε → ε≤1/2 →
  ((generatedQFT (request k (SmallQFT.accuracy ε))).length:ℝ) ≤
    A*(k:ℝ)^2*Real.sqrt k*Real.log (k/ε)^s

theorem rate_exists : ∃ A : ℝ, 0<A ∧ ∃ s : ℕ, RawRate A s := by sorry

theorem length_price (n : ℕ) : 2*(12*skipFee (bits n)+1) ≤ (n+2)*rowCost n := by sorry

theorem common_price (hA : 0<A) (hr : RawRate A s) (hk : 2≤k) (h : k≤n)
    (hd : 0<δ) (hu : δ≤1/10) :
    ((generatedQFT (request k (capExponent n δ))).length:ℝ) ≤
      A*3^s*(n:ℝ)^3*Real.log (n/δ)^(s+3) := by sorry

theorem sector_price (hA : 0<A) (hr : RawRate A s) (hk : 2≤k) (h : k≤n)
    (hd : 0<δ) (hu : δ≤1/10) :
    ((sectorGate hk h (capExponent n δ)).length:ℝ) ≤
      (29*A*3^s+30*SmallConvert.K)*(n:ℝ)^3*Real.log (n/δ)^(s+3) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Total gate count of the binary generator, including the entire length loop -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

def baseConstant (A : ℝ) (s : ℕ) := 29*A*3^s+30*SmallConvert.K

theorem baseConstant_pos (ha : 0<A) (s : ℕ) : 0<baseConstant A s := by sorry

theorem real_rows {U : ℕ → Circuit N} (r : ℕ) (h : ∀ j, ((U j).length:ℝ) ≤ G) :
    ((rowRange U r).length:ℝ) ≤ r*G := by sorry

theorem row_price (hA : 0<A) (hr : RawRate A s) (hd : 0<δ) (hu : δ≤1/10)
    (hq : q.unpair.2=capExponent (degree q) δ) (j : ℕ) :
    ((capRows q j).length:ℝ) ≤
      baseConstant A s*(degree q:ℝ)^3*Real.log (degree q/δ)^(s+3) := by sorry

theorem rawLength (hA : 0<A) (hr : RawRate A s) (hd : 0<δ) (hu : δ≤1/10)
    (hn : 2≤q.unpair.1) (he : q.unpair.2=capExponent q.unpair.1 δ) :
    ((rawCapacity q).length:ℝ) ≤
      baseConstant A s*(q.unpair.1:ℝ)^4*Real.log (q.unpair.1/δ)^(s+3) := by sorry

theorem rawBudget (hd : 0<δ) (he : q.unpair.2=capExponent q.unpair.1 δ) :
    (rawCount q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹ ≤ δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Task
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Forward and inverse action for every cut in the exact GateBounds convention -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

def PacketBoth (hn : W n≤N) (C : Circuit N) (G δ : ℝ) : Prop :=
  (C.length:ℝ)≤G ∧ ∀ (cut : Pairs n → Prop) (x y : Space (W n)),
    (GateBounds.fourierTask YoungForm.young (FourierCode.code n) cut).valid x y → ‖x‖=1 →
    ‖run C (ReachPad hn x) - ReachPad hn y‖ ≤ δ ∧
    ‖run (dagger C) (ReachPad hn y) - ReachPad hn x‖ ≤ δ

theorem both_of_packet (h : PacketAction hn C ε) (ht : ε≤δ) (hg : (C.length:ℝ)≤G) :
    PacketBoth hn C G δ := by sorry

theorem PacketBoth.task (h : PacketBoth hn C G δ) (cut : Pairs n → Prop) :
    (GateBounds.fourierTask YoungForm.young (FourierCode.code n) cut).both G δ := by sorry

theorem PacketBoth.mono {G' δ' : ℝ} (h : PacketBoth hn C G δ) (hg : G ≤ G') (hd : δ ≤ δ') :
    PacketBoth hn C G' δ' := by sorry

theorem raw_packet (hA : 0<A) (hr : RawRate A s) (hd : 0<δ) (hu : δ≤1/10)
    (hn : 2≤q.unpair.1) (he : q.unpair.2=capExponent q.unpair.1 δ) :
    PacketBoth (rawFit q) (rawCapacity q)
      (baseConstant A s*(q.unpair.1:ℝ)^4*Real.log (q.unpair.1/δ)^(s+3)) δ := by sorry

theorem raw_tiny (h : q.unpair.1<2) :
    PacketBoth (rawFit q) (rawCapacity q) 0 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform coherent base calls with a polynomial bound and the zero-gate tiny cases -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

def baseCall (n : ℕ) (δ : ℝ) := Nat.pair n (capExponent n δ)
theorem baseCall_decode (n : ℕ) (δ : ℝ) :
    (baseCall n δ).unpair.1=n ∧ (baseCall n δ).unpair.2=capExponent n δ := by sorry

theorem pairFit (n D : ℕ) : W n ≤ rawWidth (Nat.pair n D) := by sorry

theorem baseFit (n : ℕ) (δ : ℝ) : W n ≤ rawWidth (baseCall n δ) := by sorry

theorem PacketBoth.retarget (e : m=n) (hm : W m ≤ N) (h : PacketBoth hn C G δ) :
    PacketBoth hm C G δ := by sorry

theorem coherent_tiny (h : n<2) (D : ℕ) :
    PacketBoth (pairFit n D) (rawCapacity (Nat.pair n D)) 0 0 := by sorry

theorem coherent_estimate (hA : 0<A) (hr : RawRate A s)
    (hn : 2≤n) (hd : 0<δ) (hu : δ≤1/10) :
    PacketBoth (baseFit n δ) (rawCapacity (baseCall n δ))
      (baseConstant A s*(n:ℝ)^4*Real.log (n/δ)^(s+3)) δ := by sorry

def CapacityPrinted : Prop :=
  Fast (fun z : ℕ × ℕ => Nat.pair z.1 z.2) ∧ Fast rawWidth ∧
  Uniform parameters rawWidth rawCapacity ∧
  Uniform parameters rawWidth (fun q => dagger (rawCapacity q))

theorem capacityPrinted : CapacityPrinted := by sorry

theorem coherent_direct :
    CapacityPrinted ∧
    (∀ n D : ℕ, n<2 → PacketBoth (pairFit n D) (rawCapacity (Nat.pair n D)) 0 0) ∧
    ∃ C : ℝ, 0<C ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2≤n → 0<δ → δ≤1/10 →
      PacketBoth (baseFit n δ) (rawCapacity (baseCall n δ))
        (C*(n:ℝ)^4*Real.log (n/δ)^d) δ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exponential accuracy for all small capacities from one controlled family -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

open SmallCapacity (error error_le area allowance)
variable {L : ℝ}

def BaseAt (n : ℕ) (ε G δ : ℝ) :=
  PacketBoth (baseFit n ε) (rawCapacity (baseCall n ε)) G δ

theorem coherent_base (r : ℕ) (ha : 0<A) :
    ∃ c₀ : ℝ, 1≤c₀ ∧ ∀ c : ℝ, c₀≤c → ∀ (m : ℕ) (L : ℝ),
      2≤L → Real.log m ≤ L → (m:ℝ)≤L^r →
      BaseAt m (error A L) (m*L^c) (Real.exp (-(A*L))) := by sorry

theorem coherent_leaf (ha : 0<A) :
    ∃ b : ℕ, ∀ (N : ℕ) (L : ℝ), 1≤N → 2≤L → (N:ℝ)≤L^20 →
      BaseAt N (error (A+80) (20*L)) (N*(20*L)^b) (Real.exp (-(A*L))/80) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reciprocal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary reciprocal accuracy for the Fourier and controlled Fourier generators -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

def reciprocal (t : ℕ) : ℝ := 1/(t:ℝ)
def denom (n t : ℕ) := (n+1)*t

theorem recip_accuracy (_ht : 0<t) :
    SmallQFT.accuracy (reciprocal t) = SmallValid.bits t := by sorry

theorem recip_quotient (n t : ℕ) :
    reciprocal t / ((n:ℝ)+1) = reciprocal (denom n t) := by sorry

theorem recip_call (ht : 0<t) :
    baseCall n (reciprocal t)=Nat.pair n (SmallValid.bits (denom n t)) := by sorry

def directRequest (q : ℕ) := request q.unpair.1 (SmallValid.bits q.unpair.2)

def coherentRequest (q : ℕ) :=
  Nat.pair q.unpair.1 (SmallValid.bits (denom q.unpair.1 q.unpair.2))

theorem directRequest_fast : Fast directRequest := by sorry

theorem coherentRequest_fast : Fast coherentRequest := by sorry

theorem coherentRequest_eq (n : ℕ) (ht : 0<t) :
    coherentRequest (Nat.pair n t) = baseCall n (reciprocal t) := by sorry

theorem directRequest_eq (n : ℕ) (ht : 0<t) :
    directRequest (Nat.pair n t) = request n (SmallQFT.accuracy (reciprocal t)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reciprocal A7
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7 with the reciprocal binary input used by the full uniform statement -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

def directWidth (q : ℕ) := work (directRequest q)
def directQFT (q : ℕ) : Circuit (directWidth q) := generatedQFT (directRequest q)

theorem directQFT_print : Uniform parameters directWidth directQFT := by sorry

theorem reciprocal_bounds (ht : 2≤t) : 0<reciprocal t ∧ reciprocal t ≤ 1/2 := by sorry

theorem recip_log (n : ℕ) (ht : 0<t) :
    Real.log (n/reciprocal t) = Real.log ((n:ℝ)*t) := by sorry

theorem lemma_A_7_reciprocal :
    Fast directWidth ∧ Uniform parameters directWidth directQFT ∧
    Uniform parameters directWidth (fun q => dagger (directQFT q)) ∧
    ∃ K : ℝ, 0<K ∧ ∃ d : ℕ, ∀ n t : ℕ, 2≤n → 2≤t →
      let q := Nat.pair n t
      (directWidth q:ℝ) ≤ K * ((n:ℝ)*Real.log n + Real.log ((n:ℝ)*t)^d) ∧
      ((directQFT q).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log ((n:ℝ)*t)^d ∧
      ((dagger (directQFT q)).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log ((n:ℝ)*t)^d ∧
      SmallQFT.Action n (directWidth q) (directQFT q) (1/(t:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reciprocal Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Three binary parameters and polynomial precision budgets for Algorithm 5.1 -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {r : ℕ} {hn : W n≤N} {C : Circuit N}

variable {A ε G : ℝ} {s : ℕ}
open SmallConvert (K_pos conversion)

variable {L p : ℝ}
open SmallCapacity (error error_le)
open GateBounds (localError narrow full short)
open Recursion (Node)

open FourierSchur.Uniform (Instance params)

def callKey (x : Instance) := Nat.pair x.1 (Nat.pair x.2.1 x.2.2)
def callParse (q : ℕ) : Instance := (q.unpair.1, q.unpair.2.unpair)
theorem parse_call (x : Instance) : callParse (callKey x) = x := by sorry

theorem uniform_instance {w : ℕ → ℕ} {C : ∀ k, Circuit (w k)}
    (h : Uniform parameters w C) {f : Instance → ℕ}
    (hf : Fast (fun z => f (callParse z))) :
    Uniform params (fun x => w (f x)) (fun x => C (f x)) := by sorry

theorem power_fast (hf : Fast f) (b : ℕ) : Fast (fun q => (f q)^b) := by sorry

def denominator (x : Instance) := 2 * x.1 * x.2.2
def baseKey (b : ℕ) (x : Instance) := coherentRequest (Nat.pair x.2.1 (denominator x ^ b))

theorem denominator_fast : Fast (fun q => denominator (callParse q)) := by sorry

theorem baseKey_fast (b : ℕ) : Fast (fun z => baseKey b (callParse z)) := by sorry

def nodeWidth (b : ℕ) (x : Instance) := rawWidth (baseKey b x)
def nodeQFT (b : ℕ) (x : Instance) : Circuit (nodeWidth b x) := rawCapacity (baseKey b x)

theorem nodeQFT_print (b : ℕ) : Uniform params (nodeWidth b) (nodeQFT b) := by sorry

theorem nodeFit (b : ℕ) (x : Instance) : W x.2.1 ≤ nodeWidth b x := by sorry

end FourierSchur.SmallUniform

end
end
