import Reference.Recursion.PermutationCallsBill
import Reference.Recursion.PermutationCallsCall
import Reference.Workspace.PrintDraw
import Reference.AlphabetCircuits.GridRequestTM

-- Permutation Calls Site
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Room declaration, ordinary atoms and labelled changes. The first
address field distinguishes the permutation table from other tables. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Site
open Model SmallUniform EffectiveLibraryBits A2TM
open MainSpacePrint
open MainSpacePrint.Loop (Entry Recipe atom)
open TransformReduction (Machine Box)
open RowCircuitGenerator (Address)
open InteractionLayerNext (Printed chain)
open InteractionLayerNext.Rows (directed)
open RowEncoding (label)
open PermutationNetwork (key)
variable {U P T : Machine} {z j d L : ℕ} {G : Recipe} {xs ys : List Entry}
    {x y : List ℕ} {u v : Box}

def emit (tag i : ℕ) := [atom (Nat.pair 1 (Nat.pair 1 (Nat.pair tag i)))]
def ask (k : ℕ) := [atom (Nat.pair 0 k)]
def read (tag : ℕ) (U P : Machine) : Machine :=
  RecursiveTransform.select (fun z => U z.unpair.2) P (fun z => decide (z.unpair.1=tag))
def blank (i : ℕ) : Box := ⟨i,[]⟩

theorem blank_printed : Printed blank := by sorry

theorem read_printed (tag : ℕ) (hu : Printed U) (hp : Printed P) :
    Printed (read tag U P) := by sorry

theorem read_hit (tag : ℕ) (U P : Machine) (i : ℕ) :
    read tag U P (Nat.pair tag i) = U i := by sorry

theorem read_skip {k tag : ℕ} (U P : Machine) (i : ℕ) (h : k ≠ tag) :
    read tag U P (Nat.pair k i) = P (Nat.pair k i) := by sorry

structure Part (T P : Machine) (G : Recipe) (L d : ℕ) (xs : List Entry)
    (u : Box) (x : List ℕ) : Prop where
  draws : Draws (coded T P) (Loop.list G L d xs) u
  logs : (table T P).logbook (Loop.list G L d xs) = x

theorem ordinary_part (h : P (Nat.pair 1 (Nat.pair j z)) = u) :
    Part T P G L d (emit j z) u [] := by sorry

theorem shift_part (i : ℕ) :
    Part T P G L d (ask i) (T i.unpair.1) [i] := by sorry

theorem book_append (l r : List Address) :
    (table T P).logbook (l++r) = (table T P).logbook l ++ (table T P).logbook r := by sorry

theorem Part.seq (h : Part T P G L d xs u x) (g : Part T P G L d ys v y) :
    Part T P G L d (xs++ys) (chain u v) (x++y) := by sorry

theorem Part.orient (h : Part T P G L d xs u x) (b : Bool) :
    Part T P G L d (Loop.order b xs) (directed u b) (if b then x.reverse else x) := by sorry

theorem Part.carry (h : Part T P G L d xs u x) (p : ℕ) :
    Part T P G L d (Loop.insert p false xs) (RecursiveCompiler.leave p u) x := by sorry

theorem Part.rev (h : Part T P G L d xs u x) :
    Part T P G L d (Loop.order true xs) (directed u true) x.reverse := by sorry

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Catalog
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordinary routines used between child and T requests. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Site
open Model SmallUniform EffectiveLibraryBits A2TM
open MainSpacePrint
open MainSpacePrint.Loop (Entry Recipe atom)
open TransformReduction (Machine Box)
open RowCircuitGenerator (Address)
open InteractionLayerNext (Printed chain)
open InteractionLayerNext.Rows (directed)
open RowEncoding (label)
open PermutationNetwork (key)

open RecursiveCompiler
open RowExtensionPrinter.Stage (header header_fast tagPos pairSize)
open RowExtension.Integrated (fields fields_fast)
open EffectiveLibraryBinary (nat_sub)

def home (z : ℕ) := Tail.enlarge (fields z).1 (fields z).2.1 (Tail.height z)
def undo (z : ℕ) := Tail.undo (le_max_left _ _)
  (Tail.fits (fields z).1 (fields z).2.1 (Tail.height z))

theorem height_fast : Fast Tail.height := by sorry

theorem home_fast : Fast home := by sorry

theorem undo_printed : Printed undo := by sorry

def erase (z : ℕ) := Erase.gate z.unpair.1 z.unpair.2
theorem erase_printed : Printed erase := by sorry

def m (z : ℕ) := max 1 (fields z).1
def b (z : ℕ) := max 1 (fields z).2.2
def c (z : ℕ) := max 1 (Tail.height z)
def v (z : ℕ) := max 1 (Direct.requested z)
def a (z : ℕ) := RowRecursionChild.cap (m z) (c z) (v z)
def bcap (z : ℕ) := b z*v z
theorem m_fast : Fast m := by sorry

theorem b_fast : Fast b := by sorry

theorem c_fast : Fast c := by sorry

theorem v_fast : Fast v := by sorry

theorem a_fast : Fast a := by sorry

theorem bcap_fast : Fast bcap := by sorry

theorem m_pos (z : ℕ) : 1 ≤ m z := by sorry

theorem a_pos (z : ℕ) : 1 ≤ a z := by sorry

theorem bcap_pos (z : ℕ) : 1 ≤ bcap z := by sorry

def shrink (z : ℕ) := Direct.shrink (m_pos z) (c z) (v z)
def marks (z : ℕ) := Direct.marks (m_pos z) (b z) (c z) (SchurSlice.W (a z))
def frames (z : ℕ) := Direct.frames (a_pos z) (bcap_pos z)

theorem shrink_printed : Printed shrink := by sorry

theorem marks_printed : Printed marks := by sorry

theorem frames_printed : Printed frames := by sorry

def bank (z : ℕ) :=
  RowExtension.Integrated.expand (fields z).1 (fields z).2.1 (fields z).2.2

def clip (z : ℕ) :=
  cutter (M:=bank z) (le_max_left _ _) (fields z).2.2 (RecursiveCompiler.cap z)

theorem bank_fast : Fast bank := by sorry

theorem clip_printed : Printed clip := by sorry

def catalog (U R : Machine) : Machine :=
  read 0 U (read 1 blank (read 2 PermutationNetwork.jump (read 3 undo (read 4 erase (read 5 shrink (read 6 marks (read 7 frames (read 8 RowExtension.Integrated.splitDevice (read 9 clip (R))))))))))

theorem catalog_printed {U R : Machine} (hu : Printed U) (hr : Printed R) :
    Printed (catalog U R) := by sorry

def Holds (P U R : Machine) := ∀ i, P (Nat.pair 1 i) = catalog U R i

variable {P U R : Machine}

theorem Holds.key0 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 0 i)) = U i := by sorry

theorem Holds.key1 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 1 i)) = blank i := by sorry

theorem Holds.key2 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 2 i)) = PermutationNetwork.jump i := by sorry

theorem Holds.key3 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 3 i)) = undo i := by sorry

theorem Holds.key4 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 4 i)) = erase i := by sorry

theorem Holds.key5 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 5 i)) = shrink i := by sorry

theorem Holds.key6 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 6 i)) = marks i := by sorry

theorem Holds.key7 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 7 i)) = frames i := by sorry

theorem Holds.key8 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 8 i)) = RowExtension.Integrated.splitDevice i := by sorry

theorem Holds.key9 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 9 i)) = clip i := by sorry

theorem Holds.other (h : Holds P U R) {j : ℕ} (hj : 10 ≤ j) (i : ℕ) :
    P (Nat.pair 1 (Nat.pair j i)) = R (Nat.pair j i) := by sorry

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single instruction table for the complete halving loop. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Site
open Model SmallUniform EffectiveLibraryBits A2TM
open MainSpacePrint
open MainSpacePrint.Loop (Entry Recipe atom)
open TransformReduction (Machine Box)
open RowCircuitGenerator (Address)
open InteractionLayerNext (Printed chain)
open InteractionLayerNext.Rows (directed)
open RowEncoding (label)
open PermutationNetwork (key)
variable {U P T : Machine} {z j d L : ℕ} {G : Recipe} {xs ys : List Entry}
    {x y : List ℕ} {u v : Box}

open PermutationNetwork (job runAt jump)
open RowHalvingPrint (explicitJ requestAt bridgeKey)
open TMList
variable {M r v A w i : ℕ}

def atCall (L M r v A i : ℕ) :=
  let z := requestAt L M r v (explicitJ L M r A) i
  Loop.order z.1.2.2.2 (ask (label L (z,A)))

def row (L M r v A i : ℕ) :=
  atCall L M r v A (2*i) ++
    (emit 2 (bridgeKey M (axis L M r A i)) ++ atCall L M r v A (2*i+1))

def batch (T : Machine) (L M r v A w : ℕ) :=
  emit 1 (loop T (job L M r v A w)).1 ++ (List.range (explicitJ L M r A)).flatMap (row L M r v A)

theorem one (T P : Machine) (G : Recipe) (L d M r v A i : ℕ) :
    Part T P G L d (atCall L M r v A i) (runAt T (job L M r v A i))
      [label L (requestAt L M r v (explicitJ L M r A) i,A)] := by sorry

theorem pair (h : ∀ j, P (Nat.pair 1 (Nat.pair 2 j)) = jump j) :
    Part T P G L d (row L M r v A i) (step T L M r v A i) (names L M r v A i) := by sorry

theorem list_rows (f : ℕ → List Entry) (l : List ℕ) :
    Loop.list G L d (l.flatMap f) = l.flatMap (fun i => Loop.list G L d (f i)) := by sorry

theorem records (f : ℕ → List Entry) (g : ℕ → List ℕ) (l : List ℕ)
    (h : ∀ i, (table T P).logbook (Loop.list G L d (f i)) = g i) :
    (table T P).logbook (Loop.list G L d (l.flatMap f)) = l.flatMap g := by sorry

theorem halving (hb : ∀ j, P (Nat.pair 1 (Nat.pair 1 j)) = blank j)
    (hj : ∀ j, P (Nat.pair 1 (Nat.pair 2 j)) = jump j) :
    Part T P G L d (batch T L M r v A w) (loop T (job L M r v A w))
      (transcript L M r v A) := by sorry

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extract both terminal halves and the real ordinary gates surrounding
the two child lists. All these atoms retain the original parent address. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Site
open Model SmallUniform EffectiveLibraryBits A2TM
open MainSpacePrint
open MainSpacePrint.Loop (Entry Recipe atom)
open TransformReduction (Machine Box)
open RowCircuitGenerator (Address)
open InteractionLayerNext (Printed chain)
open InteractionLayerNext.Rows (directed)
open RowEncoding (label)
open PermutationNetwork (key)
variable {U P T : Machine} {z j d L : ℕ} {G : Recipe} {xs ys : List Entry}
    {x y : List ℕ} {E F R : Machine} {M r w A i : ℕ}

open RecursiveCompiler
open RowExtensionPrinter.Stage (header pairSize)
open RowExtension.Integrated (fields)
open InteractionLayerNext.Rows (execute inverse)
open PermutationNetwork (job)
open RowHalvingPrint (pairBits)

def codeAt (L M r w A j : ℕ) :=
  Loop.order (inverse j) (ask (terminalLabel L M r w A (3-j)))

def clear (p n : ℕ) := emit 4 (Nat.pair p n)

def first (L M r w A : ℕ) :=
  let z := jobRows L M r w
  let n := home z
  let p := (fields z).2.1+Tail.height z
  let q := codeAt L M r w A
  Loop.order true (Loop.insert (header n) false (q 2) ++
    (emit 3 z ++ (clear (pairSize n) (pairBits n p) ++ q 3)))

def last (L M r w A : ℕ) :=
  let z := jobRows L M r w
  let n := bank z
  let p := (fields z).2.1+(fields z).2.2
  let q := codeAt L M r w A
  Loop.order true (Loop.insert (pairSize n) false (q 0) ++
    (emit 8 z ++ (Loop.insert (header n) false (q 1) ++ emit 9 z))) ++
      clear (pairSize (fields z).1) (pairBits (fields z).1 p)

def between (z : ℕ) (xs ys : List Entry) :=
  let p := header (m z)
  emit 5 z ++ (Loop.insert p false (Loop.order true xs) ++
    (emit 6 z ++ (Loop.insert p false (emit 7 z) ++ Loop.insert p false ys)))

theorem code_part (hj : j < 4) :
    Part T P G L d (codeAt L M r w A j) (execute T j (jobRows L M r w))
      [terminalLabel L M r w A (3-j)] := by sorry

theorem clear_part (h : Holds P U R) (p n : ℕ) :
    Part T P G L d (clear p n) (Erase.gate p n) [] := by sorry

theorem first_part (h : Holds P U R) (i : ℕ) :
    Part T P G L d (first L M r w A) (Tail.beginInverse T (job L M r w A i))
      [terminalLabel L M r w A 0, terminalLabel L M r w A 1] := by sorry

theorem last_part (h : Holds P U R) (i : ℕ) :
    Part T P G L d (last L M r w A) (RecursiveCompiler.recover T (job L M r w A i))
      [terminalLabel L M r w A 2, terminalLabel L M r w A 3] := by sorry

theorem between_part (h : Holds P U R)
    (he : Part T P G L d xs (E z) x) (hf : Part T P G L d ys (F z) y) :
    Part T P G L d (between (request z) xs ys) (Direct.middle E F z) (x.reverse++y) := by sorry

def whole (T : Machine) (L M r w A i : ℕ) (xs ys : List Entry) :=
  let z := job L M r w A i
  emit 0 z ++ (batch T L M r w A i ++
    (first L M r w A ++ (between (jobRows L M r w) xs ys ++ last L M r w A)))

theorem whole_part (h : Holds P U R) (E F : Machine) (i : ℕ)
    (he : Part T P G L d xs (E (job L M r w A i)) x)
    (hf : Part T P G L d ys (F (job L M r w A i)) y) :
    Part T P G L d (whole T L M r w A i xs ys)
      (machine U T E F (job L M r w A i)) (after L M r w A x y) := by sorry

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform computation of the interleaved prescription. The printer
reads binary parameters and child programs only. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Site
open Model SmallUniform EffectiveLibraryBits A2TM
open MainSpacePrint
open MainSpacePrint.Loop (Entry Recipe atom)
open TransformReduction (Machine Box)
open RowCircuitGenerator (Address)
open InteractionLayerNext (Printed chain)
open InteractionLayerNext.Rows (directed)
open RowEncoding (label)
open PermutationNetwork (key)
variable {U P T : Machine} {z j d L : ℕ} {G : Recipe} {xs ys : List Entry}
    {x y : List ℕ} {u v : Box}

open TMList
open RowHalvingPrint (explicitJ requestAt_fast explicitJ_small)
open RowExtensionPrinter.Stage (header_fast pairSize_fast)
open RowExtension.Integrated (fields_fast)
open RecursionNodePrint (append_fast single_fast)
open Loop (insert_fast order_fast atom_fast)
open RowHalvingPrint (pairBits_fast)
variable {α : Type} [Data α] {l M r w A i : α → ℕ}

theorem emit_fast (j : ℕ) (hi : Fast i) : Fast (fun z => Rows.mk (emit j (i z))) := by sorry

theorem ask_fast (hi : Fast i) : Fast (fun z => Rows.mk (ask (i z))) := by sorry

theorem atCall_fast (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Fast i) :
    Fast (fun z => Rows.mk (atCall (l z) (M z) (r z) (w z) (A z) (i z))) := by sorry

theorem row_fast (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Small i) :
    Fast (fun z => Rows.mk (row (l z) (M z) (r z) (w z) (A z) (i z))) := by sorry

theorem batch_fast (ht : Printed T) (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Fast i) :
    Fast (fun z => Rows.mk (batch T (l z) (M z) (r z) (w z) (A z) (i z))) := by sorry

theorem job_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w) :
    Fast (fun z => jobRows (l z) (M z) (r z) (w z)) := by sorry

theorem code_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Fast A) (j : ℕ) :
    Fast (fun z => Rows.mk (codeAt (l z) (M z) (r z) (w z) (A z) j)) := by sorry

theorem clear_fast {p n : α → ℕ} (hp : Fast p) (hn : Fast n) :
    Fast (fun z => Rows.mk (clear (p z) (n z))) := by sorry

theorem first_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w) (ha : Fast A) :
    Fast (fun z => Rows.mk (Site.first (l z) (M z) (r z) (w z) (A z))) := by sorry

theorem last_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w) (ha : Fast A) :
    Fast (fun z => Rows.mk (last (l z) (M z) (r z) (w z) (A z))) := by sorry

variable {X Y : α → List Entry}
theorem between_fast (hi : Fast i) (hx : Fast (fun z => Rows.mk (X z)))
    (hy : Fast (fun z => Rows.mk (Y z))) :
    Fast (fun z => Rows.mk (between (i z) (X z) (Y z))) := by sorry

theorem whole_fast (ht : Printed T) (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Fast i) (hx : Fast (fun z => Rows.mk (X z)))
    (hy : Fast (fun z => Rows.mk (Y z))) :
    Fast (fun z => Rows.mk (whole T (l z) (M z) (r z) (w z) (A z) (i z) (X z) (Y z))) := by sorry

end FourierSchur.PermutationCalls.Site

end
end
