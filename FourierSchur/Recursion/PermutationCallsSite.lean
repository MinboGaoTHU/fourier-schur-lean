import FourierSchur.Recursion.PermutationCallsBill
import FourierSchur.Recursion.PermutationCallsCall
import FourierSchur.Workspace.PrintDraw
import FourierSchur.AlphabetCircuits.GridRequestTM

-- Permutation Calls Site
section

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

theorem blank_printed : Printed blank :=
  ⟨fast_id,InteractionLayerNext.print_nil (fast_id (α:=ℕ)),
    InteractionLayerNext.print_nil (fast_id (α:=ℕ))⟩

theorem read_printed (tag : ℕ) (hu : Printed U) (hp : Printed P) :
    Printed (read tag U P) :=
  RecursiveTransform.selector (hu.reindex TMPair.unpair.snd) hp
    (EffectiveLibraryBinary.nat_eq.comp (TMPair.unpair.fst.pair (fast_const tag)))

theorem read_hit (tag : ℕ) (U P : Machine) (i : ℕ) :
    read tag U P (Nat.pair tag i) = U i := by simp [read,RecursiveTransform.select]

theorem read_skip {k tag : ℕ} (U P : Machine) (i : ℕ) (h : k ≠ tag) :
    read tag U P (Nat.pair k i) = P (Nat.pair k i) := by
  simp [read,RecursiveTransform.select,h]

structure Part (T P : Machine) (G : Recipe) (L d : ℕ) (xs : List Entry)
    (u : Box) (x : List ℕ) : Prop where
  draws : Draws (coded T P) (Loop.list G L d xs) u
  logs : (table T P).logbook (Loop.list G L d xs) = x

theorem ordinary_part (h : P (Nat.pair 1 (Nat.pair j z)) = u) :
    Part T P G L d (emit j z) u [] := by
  rw [← h]
  constructor
  · rw [emit,Loop.list_atom]
    exact draw_ordinary T P _
  · simp [emit,Loop.list_atom,Page.logbook,Page.trace,MainSpacePrint.table]

theorem shift_part (i : ℕ) :
    Part T P G L d (ask i) (T i.unpair.1) [i] := by
  constructor
  · rw [ask,Loop.list_atom]
    exact draw_token T P _
  · simp [ask,Loop.list_atom,Page.logbook,Page.trace,MainSpacePrint.table]

theorem book_append (l r : List Address) :
    (table T P).logbook (l++r) = (table T P).logbook l ++ (table T P).logbook r :=
  List.flatMap_append

theorem Part.seq (h : Part T P G L d xs u x) (g : Part T P G L d ys v y) :
    Part T P G L d (xs++ys) (chain u v) (x++y) := by
  refine ⟨Loop.draws_append G L d h.draws g.draws,?_⟩
  rw [Loop.list_append,book_append,h.logs,g.logs]

theorem Part.orient (h : Part T P G L d xs u x) (b : Bool) :
    Part T P G L d (Loop.order b xs) (directed u b) (if b then x.reverse else x) := by
  have hi : Loop.list G L d (Loop.order b xs) = oriented (Loop.list G L d xs) b := by
    have a : Loop.offset 0 = id := by funext j; simp [Loop.offset]
    have p : MainSpacePrint.shift 0 = id := by funext j; simp [MainSpacePrint.shift]
    simpa only [Loop.insert,a,p,List.map_id] using Loop.list_insert G L d 0 b xs
  constructor
  · rw [hi]
    exact h.draws.orient b
  · rw [hi]
    cases b
    · exact h.logs
    · exact ((table T P).logbook_back _).trans (congrArg List.reverse h.logs)

theorem Part.carry (h : Part T P G L d xs u x) (p : ℕ) :
    Part T P G L d (Loop.insert p false xs) (RecursiveCompiler.leave p u) x := by
  constructor
  · exact Loop.draws_insert G L d p false h.draws
  · rw [Loop.list_insert,Page.logbook_shift]
    exact h.logs

theorem Part.rev (h : Part T P G L d xs u x) :
    Part T P G L d (Loop.order true xs) (directed u true) x.reverse :=
  h.orient true

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Catalog
section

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

theorem height_fast : Fast Tail.height := Direct.height_fast

theorem home_fast : Fast home := by
  have wm := nat_sub.comp ((nplus fields_fast.snd.fst height_fast).pair fields_fast.fst)
  have mf := max_fast (fast_const 1) (max_fast fields_fast.fst wm)
  exact mf

theorem undo_printed : Printed undo := by
  have g := RowExtension.Integrated.binary home_fast fields_fast.snd.fst height_fast
    (fun _ => le_max_left _ _) (fun z => Tail.fits (fields z).1 (fields z).2.1 (Tail.height z))
  exact ⟨g.1,g.2.2,TMAdjoint.uniform_dagger g.2.2⟩

def erase (z : ℕ) := Erase.gate z.unpair.1 z.unpair.2
theorem erase_printed : Printed erase := Erase.binary TMPair.unpair.fst TMPair.unpair.snd

def m (z : ℕ) := max 1 (fields z).1
def b (z : ℕ) := max 1 (fields z).2.2
def c (z : ℕ) := max 1 (Tail.height z)
def v (z : ℕ) := max 1 (Direct.requested z)
def a (z : ℕ) := RowRecursionChild.cap (m z) (c z) (v z)
def bcap (z : ℕ) := b z*v z
theorem m_fast : Fast m := max_fast (fast_const 1) fields_fast.fst
theorem b_fast : Fast b := max_fast (fast_const 1) fields_fast.snd.snd
theorem c_fast : Fast c := max_fast (fast_const 1) height_fast
theorem v_fast : Fast v := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  exact max_fast (fast_const 1) (RowHalvingPrint.width_fast fields_fast.fst u sw.snd)

theorem a_fast : Fast a := RowExtensionPrinter.Stage.clip m_fast (nprod c_fast v_fast)
theorem bcap_fast : Fast bcap := nprod b_fast v_fast
theorem m_pos (z : ℕ) : 1 ≤ m z := le_max_left _ _
theorem a_pos (z : ℕ) : 1 ≤ a z :=
  le_min (m_pos z) (Nat.mul_pos (Direct.guard_pos _) (Direct.guard_pos _))
theorem bcap_pos (z : ℕ) : 1 ≤ bcap z := Nat.mul_pos (Direct.guard_pos _) (Direct.guard_pos _)

def shrink (z : ℕ) := Direct.shrink (m_pos z) (c z) (v z)
def marks (z : ℕ) := Direct.marks (m_pos z) (b z) (c z) (SchurSlice.W (a z))
def frames (z : ℕ) := Direct.frames (a_pos z) (bcap_pos z)

theorem shrink_printed : Printed shrink := by
  have p := header_fast m_fast
  have u := Resize.print p m_fast a_fast c_fast (fun z => tagPos (m_pos z))
  exact ⟨Resize.bank_fast p m_fast a_fast c_fast,u,TMAdjoint.uniform_dagger u⟩

theorem marks_printed : Printed marks := by
  have u := Mark.circuit_print m_fast c_fast b_fast m_pos
  exact onHead_printed (header_fast m_fast) (recordSize_fast.comp a_fast)
    ⟨Mark.room_fast m_fast,u,TMAdjoint.uniform_dagger u⟩

theorem frames_printed : Printed frames := by
  have u := Frames.print a_fast bcap_fast a_pos bcap_pos
  exact ⟨Frames.room_fast a_fast bcap_fast,u,TMAdjoint.uniform_dagger u⟩

def bank (z : ℕ) :=
  RowExtension.Integrated.expand (fields z).1 (fields z).2.1 (fields z).2.2

def clip (z : ℕ) :=
  cutter (M:=bank z) (le_max_left _ _) (fields z).2.2 (RecursiveCompiler.cap z)

theorem bank_fast : Fast bank :=
  max_fast (fast_const 1) (max_fast fields_fast.fst
    (nplus fields_fast.snd.fst fields_fast.snd.snd))

theorem clip_printed : Printed clip := by
  have p := header_fast bank_fast
  have u := Cut.print p bank_fast RecursiveCompiler.cap_fast fields_fast.snd.snd
    (fun z => tagPos (show 1 ≤ bank z from le_max_left _ _))
  exact ⟨nplus (Cut.room_fast p bank_fast RecursiveCompiler.cap_fast fields_fast.snd.snd)
    (fast_const 3),u,TMAdjoint.uniform_dagger u⟩

def catalog (U R : Machine) : Machine :=
  read 0 U (read 1 blank (read 2 PermutationNetwork.jump (read 3 undo (read 4 erase (read 5 shrink (read 6 marks (read 7 frames (read 8 RowExtension.Integrated.splitDevice (read 9 clip (R))))))))))

theorem catalog_printed {U R : Machine} (hu : Printed U) (hr : Printed R) :
    Printed (catalog U R) :=
  read_printed 0 hu
    (read_printed 1 blank_printed
    (read_printed 2 PermutationNetwork.jump_printed
    (read_printed 3 undo_printed
    (read_printed 4 erase_printed
    (read_printed 5 shrink_printed
    (read_printed 6 marks_printed
    (read_printed 7 frames_printed
    (read_printed 8 RowExtension.Integrated.split_printed
    (read_printed 9 clip_printed
    (hr))))))))))

def Holds (P U R : Machine) := ∀ i, P (Nat.pair 1 i) = catalog U R i

variable {P U R : Machine}

theorem Holds.key0 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 0 i)) = U i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key1 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 1 i)) = blank i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key2 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 2 i)) = PermutationNetwork.jump i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key3 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 3 i)) = undo i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key4 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 4 i)) = erase i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key5 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 5 i)) = shrink i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key6 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 6 i)) = marks i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key7 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 7 i)) = frames i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key8 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 8 i)) = RowExtension.Integrated.splitDevice i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.key9 (h : Holds P U R) (i : ℕ) : P (Nat.pair 1 (Nat.pair 9 i)) = clip i := by
  simp [h _,catalog,read,RecursiveTransform.select]
theorem Holds.other (h : Holds P U R) {j : ℕ} (hj : 10 ≤ j) (i : ℕ) :
    P (Nat.pair 1 (Nat.pair j i)) = R (Nat.pair j i) := by
  simp [h _,catalog,read,RecursiveTransform.select,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,show j ≠ 7 by omega,show j ≠ 8 by omega,show j ≠ 9 by omega]

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Loop
section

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
      [label L (requestAt L M r v (explicitJ L M r A) i,A)] := by
  let a := requestAt L M r v (explicitJ L M r A) i
  have b := shift_part (T:=T) (P:=P) (G:=G) (L:=L) (d:=d) (label L (a,A))
  rw [(RowEncoding.tag_read L (a,A)).2] at b
  rw [runAt,PermutationNetwork.fetch_job]
  have h := b.orient a.1.2.2.2
  simp only [List.reverse_singleton,ite_self] at h
  exact h

theorem pair (h : ∀ j, P (Nat.pair 1 (Nat.pair 2 j)) = jump j) :
    Part T P G L d (row L M r v A i) (step T L M r v A i) (names L M r v A i) :=
  (one T P G L d M r v A (2*i)).seq
    ((ordinary_part (h (bridgeKey M (axis L M r A i)))).seq (one T P G L d M r v A (2*i+1)))

theorem list_rows (f : ℕ → List Entry) (l : List ℕ) :
    Loop.list G L d (l.flatMap f) = l.flatMap (fun i => Loop.list G L d (f i)) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil,Loop.list,RecursionNodePrint.empty,List.map_nil]
  | cons i l ih =>
    rw [List.flatMap_cons,Loop.list_append,ih,List.flatMap_cons]

theorem records (f : ℕ → List Entry) (g : ℕ → List ℕ) (l : List ℕ)
    (h : ∀ i, (table T P).logbook (Loop.list G L d (f i)) = g i) :
    (table T P).logbook (Loop.list G L d (l.flatMap f)) = l.flatMap g := by
  induction l with
  | nil =>
    rw [list_rows,List.flatMap_nil]
    rfl
  | cons i l ih =>
    rw [List.flatMap_cons,Loop.list_append,book_append,ih,h,List.flatMap_cons]

theorem halving (hb : ∀ j, P (Nat.pair 1 (Nat.pair 1 j)) = blank j)
    (hj : ∀ j, P (Nat.pair 1 (Nat.pair 2 j)) = jump j) :
    Part T P G L d (batch T L M r v A w) (loop T (job L M r v A w))
      (transcript L M r v A) := by
  let q := job L M r v A w
  have h₀ : Part T P G L d (emit 1 (loop T q).1) (blank (loop T q).1) [] :=
    ordinary_part (hb _)
  have h₁ (i : ℕ) : Part T P G L d (row L M r v A i)
      (step T L M r v A i) (names L M r v A i) := pair hj
  constructor
  · rw [batch,Loop.list_append,list_rows,← ticks_job L M r v A w]
    apply Line.series (U:=selectStep T) (k:=ticks) (q:=q) h₀.draws
    intro i _
    unfold q
    rw [at_job]
    exact (h₁ i).draws
  · rw [batch,Loop.list_append,book_append,h₀.logs,List.nil_append,← pairs]
    exact records _ _ _ (fun i => (h₁ i).logs)

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Terminal
section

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
      [terminalLabel L M r w A (3-j)] := by
  let k := terminalLabel L M r w A (3-j)
  have ht : k.unpair.1 = InteractionLayerNext.Rows.index j (jobRows L M r w) := by
    unfold k
    rw [terminalLabel,(RowEncoding.tag_read ..).2,jobRows,InteractionLayerNext.Rows.index_eq]
    interval_cases j <;> rfl
  have s := shift_part (T:=T) (P:=P) (G:=G) (L:=L) (d:=d) k
  rw [ht] at s
  have u := s.orient (inverse j)
  simp only [List.reverse_singleton,ite_self] at u
  exact u

theorem clear_part (h : Holds P U R) (p n : ℕ) :
    Part T P G L d (clear p n) (Erase.gate p n) [] := by
  apply ordinary_part
  rw [h.key4]
  simp only [erase,Nat.unpair_pair]

theorem first_part (h : Holds P U R) (i : ℕ) :
    Part T P G L d (first L M r w A) (Tail.beginInverse T (job L M r w A i))
      [terminalLabel L M r w A 0, terminalLabel L M r w A 1] := by
  rw [Tail.beginInverse,request_eq]
  let z := jobRows L M r w
  have k (j : ℕ) (hj : j < 4) :=
    code_part (T:=T) (P:=P) (G:=G) (L:=L) (d:=d) (M:=M) (r:=r) (w:=w) (A:=A) hj
  exact (((k 2 (by decide)).carry (header (home z))).seq ((ordinary_part (h.key3 z)).seq
    ((clear_part h (pairSize (home z)) (pairBits (home z) ((fields z).2.1+Tail.height z))).seq
      (k 3 (by decide))))).rev

theorem last_part (h : Holds P U R) (i : ℕ) :
    Part T P G L d (last L M r w A) (RecursiveCompiler.recover T (job L M r w A i))
      [terminalLabel L M r w A 2, terminalLabel L M r w A 3] := by
  simp only [RecursiveCompiler.recover,terminalPass,request_eq]
  let z := jobRows L M r w
  have k (j : ℕ) (hj : j < 4) :=
    code_part (T:=T) (P:=P) (G:=G) (L:=L) (d:=d) (M:=M) (r:=r) (w:=w) (A:=A) hj
  have g := ((k 0 (by decide)).carry (pairSize (bank z))).seq
    ((ordinary_part (h.key8 z)).seq (((k 1 (by decide)).carry (header (bank z))).seq
      (ordinary_part (h.key9 z))))
  exact g.rev.seq (clear_part h _ _)

theorem between_part (h : Holds P U R)
    (he : Part T P G L d xs (E z) x) (hf : Part T P G L d ys (F z) y) :
    Part T P G L d (between (request z) xs ys) (Direct.middle E F z) (x.reverse++y) := by
  let t := RecursiveCompiler.request z
  let p := header (m t)
  exact (ordinary_part (h.key5 t)).seq ((he.rev.carry p).seq
    ((ordinary_part (h.key6 t)).seq (((ordinary_part (h.key7 t)).carry p).seq (hf.carry p))))

def whole (T : Machine) (L M r w A i : ℕ) (xs ys : List Entry) :=
  let z := job L M r w A i
  emit 0 z ++ (batch T L M r w A i ++
    (first L M r w A ++ (between (jobRows L M r w) xs ys ++ last L M r w A)))

theorem whole_part (h : Holds P U R) (E F : Machine) (i : ℕ)
    (he : Part T P G L d xs (E (job L M r w A i)) x)
    (hf : Part T P G L d ys (F (job L M r w A i)) y) :
    Part T P G L d (whole T L M r w A i xs ys)
      (machine U T E F (job L M r w A i)) (after L M r w A x y) := by
  have h₁ := first_part (T:=T) (G:=G) (L:=L) (d:=d) (M:=M) (r:=r) (w:=w) (A:=A) h i
  have h₂ := last_part (T:=T) (G:=G) (L:=L) (d:=d) (M:=M) (r:=r) (w:=w) (A:=A) h i
  have h₃ := between_part (E:=E) (F:=F) (z:=job L M r w A i) h he hf
  rw [request_eq] at h₃
  exact (ordinary_part (h.key0 _)).seq ((halving h.key1 h.key2).seq (h₁.seq (h₃.seq h₂)))

end FourierSchur.PermutationCalls.Site

end
end

-- Permutation Calls Site Fast
section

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

theorem emit_fast (j : ℕ) (hi : Fast i) : Fast (fun z => Rows.mk (emit j (i z))) := by
  have p := TMPair.pair.comp ((fast_const j).pair hi)
  have q := TMPair.pair.comp ((fast_const (1:ℕ)).pair p)
  have r := TMPair.pair.comp ((fast_const (1:ℕ)).pair q)
  have f := single_fast (atom_fast r)
  exact f

theorem ask_fast (hi : Fast i) : Fast (fun z => Rows.mk (ask (i z))) :=
  single_fast (atom_fast (TMPair.pair.comp ((fast_const 0).pair hi)))

theorem atCall_fast (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Fast i) :
    Fast (fun z => Rows.mk (atCall (l z) (M z) (r z) (w z) (A z) (i z))) := by
  have h := requestAt_fast hl.binary hm hr hw (explicitJ_small hl hm hr ha) hi
  have k := RowEncoding.pack_fast.comp (RowCircuitGenerator.address_fast hl.binary (h.pair ha.binary))
  exact order_fast h.fst.snd.snd.snd (ask_fast k)

theorem row_fast (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Small i) :
    Fast (fun z => Rows.mk (row (l z) (M z) (r z) (w z) (A z) (i z))) := by
  have j := RowHalvingPrint.level_fast hl.binary hr (explicitJ_small hl hm hr ha) hi
  have b := nprod (fast_const 2) hi.binary
  exact append_fast (atCall_fast hl hm hr hw ha b)
    (append_fast (emit_fast 2 (RowHalvingPrint.bridgeKey_fast hm j))
      (atCall_fast hl hm hr hw ha (nplus b (fast_const 1))))

theorem batch_fast (ht : Printed T) (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Fast i) :
    Fast (fun z => Rows.mk (batch T (l z) (M z) (r z) (w z) (A z) (i z))) := by
  have p := fast_id (α:=α × Ix)
  have h := row_fast (hl.comp p.fst) (hm.comp p.fst) (hr.comp p.fst) (hw.comp p.fst)
    (ha.comp p.fst) (Small.of_fast p.snd)
  have h₁ := (fast_flatMap h).comp (fast_id.pair (explicitJ_small hl hm hr ha).rows)
  have h₂ := emit_fast 1 ((loop_printed ht).1.comp (PermutationNetwork.job_fast hl hm hr hw ha hi))
  refine append_fast h₂ ?_
  simpa only [List.flatMap_map,Function.comp_def] using h₁

theorem job_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w) :
    Fast (fun z => jobRows (l z) (M z) (r z) (w z)) := by
  have p := TMPair.pair.comp ((npow hl 2).pair hl)
  have q := TMPair.pair.comp (hm.pair hr)
  have t := TMPair.pair.comp ((RowHalvingPrint.base_fast hl hr).pair hw)
  have k := TMPair.pair.comp (p.pair (TMPair.pair.comp (q.pair t)))
  exact k

theorem code_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Fast A) (j : ℕ) :
    Fast (fun z => Rows.mk (codeAt (l z) (M z) (r z) (w z) (A z) j)) := by
  have t := RowHalvingPrint.rowToken_fast hl hr (RowHalvingPrint.base_fast hl hr) hw
    (RowHalvingPrint.finishCode_fast hl hm hr hw (fast_const (3-j)))
  have h := RowEncoding.pack_fast.comp (RowCircuitGenerator.address_fast hl (t.pair ha))
  exact order_fast (fast_const _) (ask_fast h)

theorem clear_fast {p n : α → ℕ} (hp : Fast p) (hn : Fast n) :
    Fast (fun z => Rows.mk (clear (p z) (n z))) :=
  emit_fast 4 (TMPair.pair.comp (hp.pair hn))

theorem first_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w) (ha : Fast A) :
    Fast (fun z => Rows.mk (Site.first (l z) (M z) (r z) (w z) (A z))) := by
  have q := job_fast hl hm hr hw
  have p := (pairSize_fast home_fast).comp q
  have w' := (pairBits_fast home_fast (nplus fields_fast.snd.fst height_fast)).comp q
  have k := code_fast hl hm hr hw ha
  exact order_fast (fast_const true)
    (append_fast (insert_fast ((header_fast home_fast).comp q) (fast_const false) (k 2))
      (append_fast (emit_fast 3 q) (append_fast (clear_fast p w') (k 3))))

theorem last_fast (hl : Fast l) (hm : Fast M) (hr : Fast r) (hw : Fast w) (ha : Fast A) :
    Fast (fun z => Rows.mk (last (l z) (M z) (r z) (w z) (A z))) := by
  have q := job_fast hl hm hr hw
  have k := code_fast hl hm hr hw ha
  exact append_fast (order_fast (fast_const true)
    (append_fast (insert_fast ((pairSize_fast bank_fast).comp q) (fast_const false) (k 0))
      (append_fast (emit_fast 8 q) (append_fast (insert_fast
        ((header_fast bank_fast).comp q) (fast_const false) (k 1)) (emit_fast 9 q)))))
    (clear_fast ((pairSize_fast fields_fast.fst).comp q)
      ((pairBits_fast fields_fast.fst (nplus fields_fast.snd.fst fields_fast.snd.snd)).comp q))

variable {X Y : α → List Entry}
theorem between_fast (hi : Fast i) (hx : Fast (fun z => Rows.mk (X z)))
    (hy : Fast (fun z => Rows.mk (Y z))) :
    Fast (fun z => Rows.mk (between (i z) (X z) (Y z))) := by
  have p := (header_fast m_fast).comp hi
  exact append_fast (emit_fast 5 hi)
    (append_fast (insert_fast p (fast_const false) (order_fast (fast_const true) hx))
      (append_fast (emit_fast 6 hi)
        (append_fast (insert_fast p (fast_const false) (emit_fast 7 hi))
          (insert_fast p (fast_const false) hy))))

theorem whole_fast (ht : Printed T) (hl : Small l) (hm : Fast M) (hr : Fast r) (hw : Fast w)
    (ha : Small A) (hi : Fast i) (hx : Fast (fun z => Rows.mk (X z)))
    (hy : Fast (fun z => Rows.mk (Y z))) :
    Fast (fun z => Rows.mk (whole T (l z) (M z) (r z) (w z) (A z) (i z) (X z) (Y z))) :=
  append_fast (emit_fast 0 (PermutationNetwork.job_fast hl hm hr hw ha hi))
    (append_fast (batch_fast ht hl hm hr hw ha hi)
      (append_fast (first_fast hl.binary hm hr hw ha.binary)
        (append_fast (between_fast (job_fast hl.binary hm hr hw) hx hy)
          (last_fast hl.binary hm hr hw ha.binary))))

end FourierSchur.PermutationCalls.Site

end
end
