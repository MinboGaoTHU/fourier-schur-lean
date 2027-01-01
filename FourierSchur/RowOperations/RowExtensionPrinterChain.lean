import FourierSchur.RowOperations.RowExtensionStop
import FourierSchur.RowOperations.PermutationOrder
import FourierSchur.Interactions.WindowMarks
import FourierSchur.Interactions.LinkPlan
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.RowOperations.RowRecursionPrintJoin
import FourierSchur.CircuitPrimitives.PermutationNetworkPair
import FourierSchur.Recursion.RecursionNodeBatch

-- Row Extension Printer Chain
section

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

theorem fromStage (M r d : ℕ) : width M r d ≤ rearrange M r d :=
  Layout.before _ _ _ _ _ _
theorem toTest (M r d : ℕ) : Guard.size M (header M) (body M d) ≤ rearrange M r d :=
  Layout.after _ _ _ _ _ _
theorem pos (hm : 1 ≤ M) : 0 < bits M := Nat.clog_pos (by decide) (by omega)
theorem tagPos (hm : 1 ≤ M) : 0 < header M := by
  have := pos hm
  unfold header
  omega
theorem stagePad (M r d v : ℕ) : width M r d ≤ total M r d v :=
  (fromStage M r d).trans (Nat.le_add_right _ _)
theorem outPad (M r d v : ℕ) : park M d v+3 ≤ total M r d v :=
  Nat.le_add_left _ _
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
      RowRecursionPrint.Heads.header (bits M) (residualLength z).val (payload hd z) :=
  congrArg (fun k => join k (payload hd z)) (funext (fin_numbered (residualLength z)))

theorem layout_run (hm : 1 ≤ M) (hd : 2 ≤ d) (i : Basis M r d h w) :
    run (layout hm r d) (ReachPad (fromStage M r d) (ket (final hd i))) =
      ReachPad (toTest M r d) (ket (raw hd i)) := by
  let a := leftInput (index i)
  let b := rightInput (index i)
  have he := Layout.run_layout (pos hm) (fitsLow M) (fitsOut M r d)
    (lower i.1) (code (index i).2.1) (RowRecursionPrint.Split.word (retained a))
    (RowRecursionPrint.Split.word (retained b))
    (packet (residualLength a) (target hd a).2.2) (packet (residualLength b) (target hd b).2.2)
  refine he.trans (congrArg (ReachPad (toTest M r d)) (congrArg ket ?_))
  exact congrArg (join (labels i)) (congrArg₂ join (packet_eq hd a) (packet_eq hd b))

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
    run (c ++ g) x = z := by rw [run_append,a,b]
theorem expand_run (h : k ≤ N) {f : Circuit k} {s t : Space k} (e : run f s = t) :
    run (widen h f) (ReachPad h s) = ReachPad h t := by rw [widen_run,e]
theorem enlarge (h : k ≤ N) {f : Circuit k} {a : n ≤ k} {b : m ≤ k}
    {s : Space n} {t : Space m} (e : run f (ReachPad a s) = ReachPad b t) :
    run (widen h f) (ReachPad (a.trans h) s) = ReachPad (b.trans h) t := by
  rw [← ReachPad_comp a h,← ReachPad_comp b h,widen_run,e]
theorem enlarge_input (h : k ≤ N) {f : Circuit k} {a : n ≤ k}
    {s : Space n} {t : Space k} (e : run f (ReachPad a s) = t) :
    run (widen h f) (ReachPad (a.trans h) s) = ReachPad h t := by
  rw [← ReachPad_comp a h,widen_run,e]
end

theorem assembled (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    (i : Basis M r d h w) :
    run (assemble hm hn v) (start hd v i) = finish hd v i := by
  have hp := Nat.le_add_right (rearrange M r d) (park M d v+3)
  have a := expand_run (stagePad M r d v) (action hm hd hn i)
  have b := enlarge hp (layout_run hm hd i)
  have c := enlarge_input (outPad M r d v)
    (Guard.action (tagPos hm) v (labels i) (lengthField (index i)) (lengthField (index i))
      (payload hd (leftInput (index i))) (payload hd (rightInput (index i)))).1
  exact chain_run (chain_run a b) c

theorem coherent (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    {I : Type} [Fintype I] (f : I → Basis M r d h w) (coef : I → ℂ) :
    let a := ∑ i, coef i • start hd v (f i)
    let b := ∑ i, coef i • finish hd v (f i)
    let u := assemble hm hn v
    run u a = b ∧ run (dagger u) b = a := by
  intro a b u
  have e : run u a = b := by
    simp only [a,b,u,map_sum,map_smul,assembled hm hd hn]
  exact ⟨e,by rw [run_dagger,← e,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Encoding Readback
section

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
    ∀ z ∈ pair u v, validV L m W z.1 := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  have := h q hq
  cases q <;> simp only [done,validV]
  trivial

theorem valid_trace {d s v : ℕ} (h : ∀ q ∈ sites L m d s v, q.Valid L m W) :
    ∀ z ∈ trace L m d s v, validV L m W z.1 := by
  induction d generalizing s v with
  | zero => simp [trace]
  | succ d ih =>
    rw [sites] at h
    rw [trace]
    split
    next hs => simp [done,validV]
    next hs =>
      rw [if_neg hs] at h
      dsimp only at h ⊢
      simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h ⊢
      obtain ⟨⟨⟨a,b⟩,_⟩,c,e⟩ := h
      exact ⟨⟨True.intro,⟨⟨⟨ih a,valid_pair b⟩,True.intro⟩,ih c,valid_pair e⟩⟩,True.intro⟩

theorem valid_book (hu : usable L m W) :
    ∀ z ∈ stream L m W, validV L m W z.1 := by
  obtain ⟨hL,hw,hw',hm⟩ := (usable_iff ..).mp hu
  have h := (schedule (by omega : 4 ≤ L) hw hw' hm).1
  rw [stream,if_pos hu]
  unfold program at h
  split
  next => simp [done,validV]
  next hc =>
    rw [if_neg hc] at h
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h ⊢
    exact ⟨valid_trace h.1,h.2⟩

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
    readKey L m W T F (item L m A z) = readMark (ports L m W (A+4) T F) z := by
  have hv := valid_book hu z hz
  obtain ⟨q,b⟩ := z
  cases q with
  | small | leaf => rfl
  | extend u s v =>
    by_cases hx : u = 0
    · simp [readKey,item,keys,script,readMark,hx]
    cases b <;> simp [readKey,item,keys,script,readMark,hx,ports,around,
      decode,RowHalvingPrint.rowToken,RecursionNode.row,RowRecursionPrice.deformation,
      emit,List.append_assoc]
  | perm r v inv =>
    obtain ⟨hL,_,_,_⟩ := (usable_iff ..).mp hu
    obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hv
    have h : RowHalvingScale.Input L (cap m r v) r v :=
      ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
    let M := cap m r v
    let J := RowHalvingPrint.explicitJ L M r (A+4)
    obtain ⟨pre,post,eq,_,hn,he⟩ := split_history h J T
      (promote W F (rect L M r v)) (promote W F (boundary L M r v))
    simp only [readKey,item,keys,tickets,callCode_eq,script,readMark,traffic,ports]
    dsimp only [J,M] at eq he
    simp only [cap] at eq he ⊢
    rw [eq,he,List.length_append,hn,Nat.add_sub_cancel,List.take_left,List.drop_left]

def execution (L m W A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (b : Bool) :=
  (codebook L m W A b).flatMap (fun x =>
    if b then (readKey L m W T F x).reverse else readKey L m W T F x)

theorem execution_eq (hu : usable L m W) (A : ℕ) (T : Call → List ℕ)
    (F : ℕ → ℕ → List ℕ) (b : Bool) :
    execution L m W A T F b = replay L m W A T F b := by
  unfold execution replay
  apply List.flatMap_congr
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have h : z ∈ stream L m W := by cases b <;> simpa [direction] using hz
  rw [readKey_eq hu A T F z h]
  rfl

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
        ‖run (dagger c) (clean D.wires a y) - clean D.wires a x‖ ≤ δ := by
  have h₁ : replay L m W A T F true = forward L m W A T F := two_ways _ hu A true
  have h₂ : replay L m W A T F false = (forward L m W A T F).reverse := by
    rw [forward,List.reverse_reverse]
    exact two_ways _ hu A false
  rw [execution_eq hu,execution_eq hu,h₁,h₂]
  exact both h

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
    Fast (fun i => Rows.mk (inventory (L i) (d i) (m i) (W i) (A i))) := by
  have h := fast_id (α:=α × RecursionNodePrint.Job)
  have l := hl.comp h.fst
  have n := Small.of_fast h.snd.fst
  have w := Small.of_fast h.snd.snd.fst
  have a := Small.of_fast h.snd.snd.snd.fst
  have r := record_fast l n w a
  have p := codebook_fast l n w a (fast_const true)
  have q := codebook_fast l n w a (fast_const false)
  exact (fast_map (r.pair (p.pair q))).comp (fast_id.pair (line_fast hl hd hm hw ha))

theorem project (L d m W A : ℕ) :
    (inventory L d m W A).map Prod.fst = RecursionNodePrint.table L d m W A := by
  rw [inventory,List.map_map]
  rfl

theorem inventory_next (h : usable L m W) (d A : ℕ) :
    inventory L (d+1) m W A = [block L m W A] ++
      (fourierChildren L m W).flatMap (fun i => inventory L d i.1 i.2 (A+7)) := by
  rw [inventory,line_valid h,forest_next h,List.map_append,List.map_flatMap]
  refine congrArg (List.append [block L m W A]) ?_
  apply List.flatMap_congr
  intro i hi
  rw [inventory,line_valid (child_usable h hi).1]

def fetch (m W A : ℕ) (b : Bool) : List Block → List Item
  | [] => []
  | x::xs =>
    if x.1.1 = m ∧ x.1.2.1 = W ∧ x.1.2.2.1 = A
    then if b then x.2.1.vals else x.2.2.vals
    else fetch m W A b xs

def Sound (L : ℕ) (xs : List Block) : Prop :=
  ∀ x ∈ xs, x = block L x.1.1 x.1.2.1 x.1.2.2.1

theorem inventory_sound (L d m W A : ℕ) : Sound L (inventory L d m W A) := by
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  rfl

theorem lookup {xs : List Block} (h : Sound L xs) (hs : block L m W A ∈ xs) (b : Bool) :
    fetch m W A b xs = codebook L m W A b := by
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    rw [fetch]
    split
    next he =>
      have he' := h x List.mem_cons_self
      rw [he.1,he.2.1,he.2.2] at he'
      rw [he']
      cases b <;> rfl
    next he =>
      apply ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rcases List.mem_cons.mp hs with h'|h'
      · subst x
        exact (he ⟨rfl,rfl,rfl⟩).elim
      · exact h'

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
      if b then l else l.reverse := by
  rw [readTree]
  dsimp only
  rw [lookup h hs]
  change execution L m W A _ _ b = _
  rw [execution_eq hu]
  unfold replay
  rw [two_ways _ hu]
  cases b <;> simp [forward]

end FourierSchur.RowEncoding.Driver

end
end

-- Row Extension Dual
section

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

theorem Paid.under (p : Paid lib c j M H) : Paid (Under lib) c j M H := by
  obtain ⟨u,hu,v,hv,hb⟩ := p
  exact ⟨u,hu,v,hv,plain_bill hb⟩

theorem Cut.replace (p : Covers graph lib P Q H (x++y))
    (h : Cut graph M r d hd x (x++y) c j) :
    ∃ u, run u = run c ∧ Billed (Extended (Under graph)) u j (x++y) ∧
      Cut graph M r d hd x (x++y) u j ∧
      Paid (Under lib) u (j+(x.map P).sum+22*(y.map P).sum) ((x++y).map Q).sum H := by
  obtain ⟨a,b,i,k,t,rfl,rfl,eq,pa,pb,_,K,hx,hK,hp,hs⟩ := h
  have et : y = t := List.append_cancel_left eq
  subst t
  have ax : Covers graph lib P Q H x := fun i hi => p i (List.mem_append_left _ hi)
  have by' : Covers graph lib P Q H y := fun i hi => p i (List.mem_append_right _ hi)
  obtain ⟨v,ev,bv,hv⟩ := by'.replace pb
  refine ⟨a++v,?_,.seq (plain_bill pa) bv,
    ⟨a,v,i,k,y,rfl,rfl,rfl,pa,bv,bv.dagger,K,hx,hK,hp,?_⟩,?_⟩
  · apply LinearIsometryEquiv.ext
    intro z
    rw [run_append,run_append,ev]
  · intro z
    dsimp only
    rw [run_dagger,ev,← run_dagger]
    exact hs z
  · rw [List.map_append,List.sum_append]
    exact ((ax.expand pa).under.append hv).relax (by omega)

theorem Booked.refine_plain (p : Covers graph lib P Q H l)
    (h : Booked graph M r d k w hu hs G E ε l (fun _ _ _ => True)) :
    Booked graph M r d k w hu hs G E ε l
      (fun _ u i => Paid lib u (i+(l.map P).sum) (l.map Q).sum H) := by
  obtain ⟨N,hx,hy,u,i,hi,hb,hb',_,hp,hp',e⟩ := h
  exact ⟨N,hx,hy,u,i,hi,hb,hb',p.expand hb,hp,hp',e⟩

theorem Booked.refine_stop (p : Covers graph lib P Q H (x++y)) (f : ℕ → ℝ)
    (price : Fits graph f) (eq : G+(x.map f).sum+22*(y.map f).sum = E)
    (h : Booked (Under graph) M r d k w hu hs G E ε (x++y)
      (fun _ u i => Cut graph M r d hd x (x++y) u i)) :
    Booked (Under graph) M r d k w hu hs G E ε (x++y)
      (fun _ u i => Cut graph M r d hd x (x++y) u i ∧
        Paid (Under lib) u (i+(x.map P).sum+22*(y.map P).sum) ((x++y).map Q).sum H) := by
  obtain ⟨N,hx,hy,u,i,hi,_,_,stop,_,_,e⟩ := h
  obtain ⟨v,ev,bv,cut,paid⟩ := Cut.replace p stop
  have hc : (v.length:ℝ) ≤ E := (cut.payment price).trans
    ((add_le_add (add_le_add hi le_rfl) le_rfl).trans_eq eq)
  refine ⟨N,hx,hy,v,i,hi,bv,bv.dagger,⟨cut,paid⟩,hc,by rw [dagger_cost]; exact hc,?_⟩
  intro I inst i a
  dsimp only
  rw [run_dagger,ev,← run_dagger]
  exact e i a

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
      (itinerary (Rows.pack N L M u s w)) := by
  have sub (i : ℕ) (hi : i < 4) :
      Paid lib (T (Rows.index i (Rows.pack N L M u s w))).2 B B H := by
    rw [Rows.index_eq]
    have hm : Rows.row L M u s w i ∈ changes L M u s w := by
      interval_cases i <;> simp [Rows.row,changes]
    have tr := (h.1 _ hm).1
    obtain ⟨j,hj,hb,_⟩ := tr.2.2.1
    exact ⟨j,hj,_,tr.bounded,hb⟩
  intro i hi n v hv
  change (⟨n,v⟩ : Σ m, Circuit m) = select T a b i at hv
  have ok : Paid lib (select T a b i).2 (localCharge a b B i) (deviceCharge B i) H := by
    simp only [itinerary,start,rest,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sub 0 (by decide)
    · exact sub 1 (by decide)
    · exact Paid.gates lib b.2 H
    · exact Paid.gates lib b.2 H
    · exact Paid.gates lib b.2 H
    · exact Paid.gates lib a.2 H
    · exact sub 2 (by decide)
    · exact sub 3 (by decide)
  rw [← hv] at ok
  exact ok

theorem local_charge (a b : Σ n, Circuit n) (B z : ℕ) :
    ((itinerary z).map (localCharge a b B)).sum = 4*B + 3*b.2.length + a.2.length ∧
    ((start z).map (localCharge a b B)).sum = B ∧
    ((rest z).map (localCharge a b B)).sum = 3*B + 3*b.2.length + a.2.length ∧
    ((itinerary z).map (deviceCharge B)).sum = 4*B := by
  simp only [itinerary,start,rest,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,deviceCharge,localCharge]
  omega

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
    Dual lib B H T N h A E g η C c := by
  obtain ⟨a,b,ha,hb,plain,stop⟩ := p
  let z := Rows.pack N L M u s w
  have cv := b₀.covers a b
  obtain ⟨all,first,last,total⟩ := local_charge a b B z
  refine ⟨a,b,ha,hb,?_,?_⟩
  · have q := Booked.refine_plain cv plain
    rw [all,total] at q
    exact q
  · intro hη
    have q := Booked.refine_stop (x:=start z) (y:=rest z) cv (rate T E g)
      (fits_address T ha hb) (controlled_total T N L M u s w E g C c) (stop hη)
    unfold itinerary at total
    rw [first,last,total] at q
    exact q

end FourierSchur.RowExtension

end
end

-- Row Extension Result
section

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
    Witness lib x y P ε l F R H := by
  obtain ⟨N,hx,hy,c,j,hj,hb,he⟩ := h.circuit
  have hr' := extended_priced hr
  refine ⟨N,hx,hy,c,j,hj,hb,hb.dagger,trivial,hp,hp.flip,
    (priced hr' hb).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.1) j),
    (priced hr' hb.dagger).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.flip.1) j),?_⟩
  intro I _ f a
  dsimp only
  refine ⟨h.iso f a,he f a,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev,← h.iso]
  exact he f a

variable {test : Condition}

theorem Witness.replay (h : Witness lib x y P ε l F R H test) :
    TracedMove lib x y P ε l ∧ TracedMove lib y x P ε l.reverse ∧
    RectShift.Move x y (P+((F*R:ℕ):ℝ)) ε ∧ RectShift.Move y x (P+((F*R:ℕ):ℝ)) ε := by
  obtain ⟨N,hx,hy,c,j,hj,hb,hb',_,_,_,hL,hL',e⟩ := h
  have hj' : ((j+F*R:ℕ):ℝ) ≤ P+((F*R:ℕ):ℝ) := by
    rw [Nat.cast_add]
    exact add_le_add hj le_rfl
  exact ⟨⟨fun f a => (e f a).1,N,hx,hy,c,j,hj,hb,fun f a => (e f a).2.1⟩,
    ⟨fun f a => (e f a).1.symm,N,hy,hx,dagger c,j,hj,hb',fun f a => (e f a).2.2⟩,
    ⟨fun f a => (e f a).1,N,hx,hy,c,(Nat.cast_le.mpr hL).trans hj',fun f a => (e f a).2.1⟩,
    ⟨fun f a => (e f a).1.symm,N,hy,hx,dagger c,(Nat.cast_le.mpr hL').trans hj',
      fun f a => (e f a).2.2⟩⟩

variable {M r d k w : ℕ} {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+k)}

def Realized (lib : Library) (M r d k w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+k))
    (P ε : ℝ) (l : List ℕ) (F R : ℕ) (H : ℝ)
    (test : Condition := fun _ _ _ => True) : Prop :=
  Witness lib (fun q : Source M r d k w =>
    RectShift.front (lower r d k q) (RectEncoder.output hu (label (restrict r d k q))))
    (fun q => RectEncoder.output hs (label q)) P ε l F R H test

theorem Realized.extend (h : Realized lib M r d k w hu hs P ε l F R H test) :
    Extend lib M r d k w hu hs P ε l :=
  (Witness.replay h).1

theorem Realized.extension (h : Realized lib M r d k w hu hs P ε l F R H test) :
    AppendPort.Extension M r d k w hu hs (P+((F*R:ℕ):ℝ)) ε :=
  (Witness.replay h).2.2.1

theorem Stopped.realized {hd : 1 ≤ d} {l₁ : List ℕ}
    (h : Stopped lib M r d k w hu hs hd P ε l₁ l)
    (hp : Bounded F H l) (hr : Priced (Under lib) R) :
    Realized (Under lib) M r d k w hu hs P ε l F R H (fun _ c j => Cut lib M r d hd l₁ l c j) := by
  obtain ⟨N,hx,hy,c,j,hj,hb,hb',halt,e⟩ := h
  have hr' := extended_priced hr
  exact ⟨N,hx,hy,c,j,hj,hb,hb',halt,hp,hp.flip,
    (priced hr' hb).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.1) j),
    (priced hr' hb').trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.flip.1) j),e⟩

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
    (q : Safe A B C c) : Assembly V T t N e A B C c := by
  intro lib L M u s w G R δ E g η lE lF E' W' HE HW h hA hm hs hg hi hb hl hL hη child hf he hw
  obtain ⟨bills,b⟩ := issue hT hn h ha hA hm hs hg hi
  obtain ⟨straight,stopped⟩ := q h hb hl hL b.shifts hη child hf
  have hwe := (scale h).2.2.1
  have hr : Priced lib R := (hi.2.2.1 1 Nat.one_pos (by omega)).prices
  have bound := b.script he hw
  exact ⟨bills,b,b.four hp,checked straight bound hr,
    fun hε => (stopped hε).realized bound (under_priced hr)⟩

theorem lemma_5_5 (hp : Printed T) (hT : Rows52 V T t N₀ e) (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ N ≥ N₀, Assembly V T t N e A B C c := by
  obtain ⟨C,c,q⟩ := physical A B ha
  exact ⟨C,c,fun _ hn => assemble hp hT hn ha q⟩

theorem lemma_5_5_uniform (hp : Printed T) (hT : Rows52 V T t N₀ e) (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A ≥ (1:ℝ), ∀ N ≥ N₀, Assembly V T t N e A B C c := by
  obtain ⟨C,c,q⟩ := safe_uniform B hb
  exact ⟨C,c,fun _ ha _ hn => assemble hp hT hn (zero_lt_one.trans_le ha) (q ha)⟩

end FourierSchur.RowExtension

end
end

-- Permutation Network Audit
section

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

theorem runAt_printed {T : Driver} (h : Printed T) : Printed (runAt T) :=
  Rows.printed_signed h fetch_fast.fst fetch_fast.snd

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
      L^5 * ((fourier L M r v).map Prod.fst).sum ≤ 90*M := by
  have hr := (RowHalvingScale.data h).2.2.1
  obtain ⟨hmin,hfit,hcap,_,he⟩ := RowHalvingPrint.schedule L M r A (by omega)
  obtain ⟨hw,_⟩ := RowHalvingPrint.bound (A:=A) h ha hB
  have hj : explicitJ L M r A ≤ initialWidth L M r A := by
    rw [initBits_eq] at hcap
    unfold initialWidth InitSchedule.bits
    omega
  have hl : 4 ≤ L := by
    unfold factor at hb
    exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) A] : 4 ≤ (L:ℝ))
  exact ⟨hmin,hfit,hj,hw,he,RowHalvingPaid.total_calls hl hb hj hw,RowHalvingScale.six h⟩

theorem same_bill (h : Input L M r v) (hp : ∀ a ∈ calls L M r v (explicitJ L M r A),
    Paid V T lib t (L^2) L M r v e a (bills a))
    {i : ℕ} {a : Call} (hi : (calls L M r v (explicitJ L M r A))[i]? = some a) :
    let u := runAt T (job L M r v A i)
    u.1 ≤ M*(L^2)^e ∧
    ∃ g ≤ M*(L^2)^e, Billed (Extended lib) u.2 g (emit bills a) ∧
      Billed (Extended lib) (dagger u.2) g (emit bills a).reverse := by
  intro u
  obtain ⟨ht,_,_⟩ := hp a (List.mem_of_getElem? hi)
  obtain ⟨hw,_,⟨g,hg,hc,hd⟩,_⟩ := ht
  have hb : Billed (Extended lib) u.2 g (emit bills a) := by
    unfold u
    rw [runAt_eq T h hi]
    simp only [Rows.directed,emit]
    split
    · exact hd
    · exact hc
  exact ⟨by unfold u; rw [runAt_eq T h hi]; exact hw,g,hg,hb,hb.dagger⟩

theorem all_prices (hp : ∀ a ∈ calls L M r v J,
    Paid V T lib t N L M r v e a (bills a)) (hw : Weighted lib w) :
    let f := address N L r v
    let as := calls L M r v J
    (as.map (fun a => ((T (f a)).2.length:ℝ))).sum ≤
      ((2*J+4:ℕ):ℝ)*(M*N^e:ℕ) + ((logbook L M r v J bills).map w).sum := by
  intro f as
  have h (us : List Call) (hu : ∀ a ∈ us, a ∈ as) :
      (us.map (fun a => ((T (f a)).2.length:ℝ))).sum ≤
        (us.length:ℝ)*(M*N^e:ℕ) + ((us.flatMap bills).map w).sum := by
    induction us with
    | nil => simp
    | cons a us ih =>
      obtain ⟨ht,_,_⟩ := hp a (hu _ List.mem_cons_self)
      obtain ⟨g,hg,hc,_⟩ := ht.2.2.1
      have one : ((T (f a)).2.length:ℝ) ≤ ((M*N^e:ℕ):ℝ) + ((bills a).map w).sum :=
        (hw.extend.billed hc).trans (add_le_add (Nat.cast_le.mpr hg) le_rfl)
      have next := ih (fun k hk => hu k (List.mem_cons_of_mem _ hk))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,List.flatMap_cons,
        List.map_append,List.sum_append]
      linarith only [one,next]
  have hs := h as (fun _ => id)
  rw [show as.length = 2*J+4 from RowHalvingScale.call_count ..] at hs
  rw [logbook,RowHalvingPaid.emit_sum]
  exact hs

theorem inner_bounds (hc : Compiled lib L M r v J (M*N^e) (M*N^e)
    (((M:ℝ)/r)*(N:ℝ)^e) (allot A L) bills) (hJ : 2*J+4 ≤ N) :
    let l := logbook L M r v J bills
    Bounded (N*(M*N^e)) (((M:ℝ)/r)*(N:ℝ)^e) l ∧
    Bounded (N*(M*N^e)) (((M:ℝ)/r)*(N:ℝ)^e) l.reverse := by
  have h := book_bound hc
  have hb : Bounded (N*(M*N^e)) (((M:ℝ)/r)*(N:ℝ)^e) (logbook L M r v J bills) :=
    ⟨h.1.trans (Nat.mul_le_mul_right _ hJ),h.2⟩
  exact ⟨hb,hb.flip⟩

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Slices
section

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
    src x a = inSum (Nat.le_of_lt_succ a.isLt) (slice a x) := rfl
theorem dst_packet (x : Images n → ℂ) (a : Digit n) :
    dst x a = outSum (Nat.le_of_lt_succ a.isLt) (slice a x) := rfl

theorem tiny_sum (hk : k<2) (h : k≤n) (x : Perm k → ℂ) :
    inSum h x = outSum h x := by
  let _ : Subsingleton (Fin k) := ⟨fun i j => Fin.ext (by omega)⟩
  have hc : Fintype.card (FourierLabel k) = 1 := by
    rw [YoungComplete.label_count]
    exact Fintype.card_eq_one_iff.mpr ⟨1,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨L,hL⟩ := Fintype.card_eq_one_iff.mp hc
  have e : imageCols (1 : Perm k) = FourierCode.coords L := Subsingleton.elim _ _
  rw [inSum,outSum,Finset.sum_eq_single_of_mem (1 : Perm k) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem L (Finset.mem_univ _)]
  · rw [SmallFourier.transform,Finset.sum_eq_single_of_mem (1 : Perm k) (Finset.mem_univ _)]
    · rw [SmallCapacity.trivial_entry hk,Complex.ofReal_one,one_mul,e]
    · exact fun _ _ he => False.elim (he (Subsingleton.elim _ _))
  · exact fun l _ he => False.elim (he (hL l))
  · exact fun _ _ he => False.elim (he (Subsingleton.elim _ _))

theorem tiny_sector (x : Images n → ℂ) (a : Digit n) (ha : a.val<2) :
    src x a = dst x a := tiny_sum ha (Nat.le_of_lt_succ a.isLt) (slice a x)

def frontier (r : ℕ) (x : Images n → ℂ) (a : Digit n) :=
  if a.val < r then dst x a else src x a
def sectorSum (r : ℕ) (x : Images n → ℂ) := ∑ a, frontier r x a

theorem sectorSum_start (x : Images n → ℂ) :
    sectorSum 2 x = load (FourierCode.code n).input x := by
  rw [sectorSum,SignPost.load_eq,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  change frontier 2 x a = src x a
  unfold frontier
  split
  · exact (tiny_sector x a ‹_›).symm
  · rfl

theorem sectorSum_end (x : Images n → ℂ) (hr : n<r) :
    sectorSum r x = load (FourierCode.code n).output (qft YoungForm.young x) := by
  rw [sectorSum,SignPost.load_eq,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  change frontier r x a = dst x a
  rw [frontier,if_pos (by omega)]

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Entry
section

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
theorem canLoad (M : ℕ) : pairSize M+bits M ≤ Scan.space M 0 := by
  apply le_trans _ (Scan.left M 0)
  unfold pairSize Split.span Scan.span Scan.width Split.digitWidth
  omega
theorem beforeLoad (M r d : ℕ) : entrance M r d ≤ loadSize M r d := Load.before _ _ _ _ _
theorem afterLoad (M r d : ℕ) : width M r d ≤ loadSize M r d := Load.after _ _ _ _ _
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
      padBits (Scan.left M 0) (Scan.lower i.1 (zeros 0)) := by
  have e (x y : Bits (Split.span M)) (k : Bits (bits M)) :
      basisPad (Scan.space M 0) (join (join x y) k) =
        basisPad (Scan.space M 0) (join x (join y (join k (zeros 0)))) := by
    rw [← basisPad_assoc x y,← basisPad_assoc,basisPad_trailing]
  exact ket_inj (e (Split.word (record (key (r+d) i.1) false))
    (Split.word (record (key (r+d) i.1) true)) (code (index i).2.1))

theorem load_run (hm : 1 ≤ M) (hd : 2 ≤ d) (i : Basis M r d h w) :
    run (loader hm r d) (ReachPad (beforeLoad M r d) (ket (packed hd i))) =
      ReachPad (afterLoad M r d) (ket (initial hd i)) := by
  have e := Load.run_load (pos hm) (canLoad M) (fitsIn M r d) (pair i)
    (code (index i).2.1) (letters hd (leftInput (index i))) (letters hd (rightInput (index i)))
  unfold Load.banks at e
  rw [first_bank i] at e
  exact e

abbrev full (M r d v : ℕ) := max (loadSize M r d) (total M r d v)
def prefixGates (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (v : ℕ) : Circuit (full M r d v) :=
  widen (le_max_left _ _) (loader hm r d) ++ widen (le_max_right _ _) (assemble hm hn v)
def pre (hd : 2 ≤ d) (v : ℕ) (i : Basis M r d h w) :=
  ReachPad ((beforeLoad M r d).trans (le_max_left _ (total M r d v))) (ket (packed hd i))
def post (hd : 2 ≤ d) (v : ℕ) (i : Basis M r d h w) :=
  ReachPad (le_max_right (loadSize M r d) _) (finish hd v i)
theorem prefix_run (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    (i : Basis M r d h w) :
    run (prefixGates hm hn v) (pre hd v i) = post hd v i := by
  have e := assembled hm hd hn v i
  unfold start at e
  have a := enlarge (le_max_left (loadSize M r d) (total M r d v)) (load_run hm hd i)
  have b := enlarge_input (le_max_right (loadSize M r d) (total M r d v)) e
  have ab := chain_run a b
  unfold prefixGates pre post
  exact ab

theorem prefix_both (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (v : ℕ)
    {I : Type} [Fintype I] (f : I → Basis M r d h w) (coef : I → ℂ) :
    let a := ∑ i, coef i • pre hd v (f i)
    let b := ∑ i, coef i • post hd v (f i)
    let u := prefixGates hm hn v
    run u a = b ∧ run (dagger u) b = a := by
  intro a b u
  have e : run u a = b := by
    simp only [a,b,u,map_sum,map_smul,prefix_run hm hd hn]
  exact ⟨e,by rw [run_dagger,← e,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Extension Printer Machine
section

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
    Fast (fun q => rearrange (L q) (R q) (D q)) :=
  Layout.room_fast (size_fast hl) (bits_fast hl) (RowRecursionPrint.Split.span_fast hl)
    (span_fast hl hd) (RowRecursionPrint.Scan.space_fast hl (fast_const 0)) (Path.work_fast hl hr hd)

theorem park_fast (hl : Fast L) (hd : Fast D) (hv : Fast V) :
    Fast (fun q => park (L q) (D q) (V q)) :=
  Guard.room_fast hl (header_fast hl) (body_fast hl hd) hv

theorem total_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) (hv : Fast V) :
    Fast (fun q => total (L q) (R q) (D q) (V q)) :=
  nplus (rearrange_fast hl hr hd) (nplus (park_fast hl hd hv) (fast_const 3))

theorem layout_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => rearrange (L q) (R q) (D q))
      (fun q => layout (hm q) (R q) (D q)) :=
  Layout.print (size_fast hl) (bits_fast hl) (RowRecursionPrint.Split.span_fast hl)
    (span_fast hl hd) (RowRecursionPrint.Scan.space_fast hl (fast_const 0)) (Path.work_fast hl hr hd)
    (fun q => pos (hm q)) (fun _ => fitsLow _) (fun _ => fitsOut _ _ _)

theorem assemble_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hv : Fast V)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => total (L q) (R q) (D q) (V q))
      (fun q => assemble (hm q) (hn q) (V q)) := by
  have hw := total_fast hl hr hd hv
  have hc := Guard.gates_print hl (header_fast hl) (body_fast hl hd) hv (fun q => tagPos (hm q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform (gates_print hl hr hd hm hn) hw (fun _ => stagePad _ _ _ _))
    (widen_uniform (layout_print hl hr hd hm) hw (fun _ => Nat.le_add_right _ _)))
    (widen_uniform hc hw (fun _ => outPad _ _ _ _))

def budget (M r d v : ℕ) :=
  cost M r d + (48+width M r d+2*Guard.size M (header M) (body M d)) +
    (12*RowRecursionPrint.count (bits M)+3+
      29*(48+Guard.size M (header M) (body M d)+2*Guard.size v (header M) (body M d)))

theorem price (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (v : ℕ) :
    (assemble hm hn v).length ≤ budget M r d v ∧
      (dagger (assemble hm hn v)).length ≤ budget M r d v := by
  rw [dagger_cost]
  have he : (assemble hm hn v).length ≤ budget M r d v := by
    simp only [assemble,List.length_append,widen_length]
    exact Nat.add_le_add (Nat.add_le_add (bound hm hn)
      (Layout.price (pos hm) (fitsLow M) (fitsOut M r d)))
        (Guard.price (tagPos hm) M (body M d) v)
  exact ⟨he,he⟩

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Encoding Audit
section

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
    ∀ q ∈ program L m W, Have lib L m (A+4) ((L^2)^e) (ticket L ts) q := by
  intro q hq a ha
  have hc := (RowHalvingPaid.batch_clock hl hw hw' hm he hb hq (ht q hq) a ha).1
  rw [← align ht (by omega) hw hw' hm q hq] at ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have hz := ticket_clock hl hw hw' hm he hb hq (ht q hq) hx
  rw [ticket,token_decode (by omega) hz.1 hz.2.2.1,← hc]
  obtain ⟨ht',ha⟩ := h q hq x hx
  exact ⟨ht'.bounded,fun hd => ht'.shift (ha hd)⟩

theorem exact_tickets (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L) (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : Schedule L m W A b) (ts : Token → List ℕ) :
    (tape L m W A).flatMap (ticket L ts) = (tokens L m W A).flatMap ts := by
  unfold tape tokens
  rw [List.flatMap_assoc,List.flatMap_assoc]
  apply List.flatMap_congr
  intro q hq
  rw [← align ht (by omega) hw hw' hm q hq,List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  have hz := ticket_clock hl hw hw' hm he hb hq (ht q hq) hx
  exact congrArg ts (token_decode (by omega) hz.1 hz.2.2.1)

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
      ((fourierChildren L m W).map (fun i => ((F i.1 i.2).map f).sum)).sum := by
  obtain ⟨k,run⟩ := recursive_circuit stop
  refine ⟨k,?_⟩
  intro lib L m W A hN hl hw hw' hm he hb hL hs
  obtain ⟨b,ht,_,_,act⟩ := run (lib:=lib) hl hw hw' hm he hb hL
  obtain ⟨ts,hh,_⟩ := collect_node hl hw hw' hm he hb ht layer hN hs
  refine ⟨b,ts,ht,hh,?_⟩
  intro F g hF
  refine ⟨act (actual_log hl hw hw' hm he hb ht hh) hF,?_⟩
  intro f
  rw [total_sum (by omega) hw hw' hm,exact_tickets hl hw hw' hm he hb ht]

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
      (fourierChildren L m W).flatMap (fun i => RowCircuitGenerator.tape L d i.1 i.2 (A+7)) := by
  rw [RowCircuitGenerator.tape,table_next h,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.flatMap_assoc]
  congr 1
  simp only [RowCircuitGenerator.sequence,record,planList,if_pos h,List.flatMap_map,statement,tokens,List.map_flatMap]

theorem prices {F : ℕ → ℕ → List ℕ} (xs : List (ℕ × ℕ)) (f : ℕ → ℝ)
    (h : ∀ i ∈ xs, Gives L d i.1 i.2 A ts (F i.1 i.2)) :
    (xs.map (fun i => ((F i.1 i.2).map f).sum)).sum =
      ((((xs.flatMap (fun i => RowCircuitGenerator.tape L d i.1 i.2 A)).flatMap ts).map f).sum) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.flatMap_append,
      List.map_append,List.sum_append,h _ List.mem_cons_self f,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

def level (stop : Bool) (lib : Library) : ℕ → Library
  | 0 => lib
  | d+1 => raise stop (level stop lib d)

theorem plain_level (lib : Library) (d : ℕ) : level false lib d = lib := by
  induction d with
  | zero => rfl
  | succ d ih => rw [level,ih]; rfl

theorem level_priced (d : ℕ) (stop : Bool) {R : ℕ} (hr : Priced lib R) :
    Priced (level stop lib d) ((if stop then 22 else 1)^d*R) := by
  induction d with
  | zero => simpa [level] using hr
  | succ d ih =>
    rw [level,pow_succ',Nat.mul_assoc]
    cases stop
    · simpa [raise] using ih
    · exact RowRecursionLedger.under_priced ih

theorem level_calls {P : ℕ} {B : RowHalvingScale.Call → List ℕ} {q : Site}
    (d : ℕ) (stop : Bool) (h : Have lib L m A P B q) :
    Have (level stop lib d) L m A P B q := by
  induction d with
  | zero => exact h
  | succ d ih =>
    intro a ha
    exact ⟨(ih a ha).1,fun hd => liftS stop ((ih a ha).2 hd)⟩

/-- A shift may carry a tensor log or a literal TM-address log.
The elementary bill is kept independent of this choice. -/
def Segment (lib : Library) (L e : ℕ) (z : Ticket) (l : List ℕ) : Prop :=
  let a := decode z.1
  ∀ hd : 1 ≤ a.change.alphabet, RowHalvingScale.Shift lib a.change.cap a.change.alphabet
    a.change.limit hd (RowHalvingPaid.time a) (a.change.cap*((L^2)^e):ℕ) (tolerance z.2 L) l

theorem segment {z : Ticket} {l : List ℕ}
    (h : TransformReduction.actual V₀ T lib L e z l) : Segment lib L e z l :=
  fun hd => h.1.shift (h.2 hd)

theorem use_segment {b : Site → ℕ}
    (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L) (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : Schedule L m W A b)
    (h : ∀ z ∈ (tokens L m W A).map (fun x => (x,A+4)), Segment lib L e z (ts z))
    (d : ℕ) (stop : Bool) :
    ∀ q ∈ RecursionNode.program L m W,
      Access (level stop lib d) L m (A+4) ((L^2)^e) (ticket L (fun x => ts (x,A+4))) q := by
  intro q hq a ha
  have hc := (RowHalvingPaid.batch_clock hl hw hw' hm he hb hq (ht q hq) a ha).1
  rw [← align ht (by omega) hw hw' hm q hq] at ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have hz := TransformReduction.ticket_clock hl hw hw' hm he hb hq (ht q hq) hx
  rw [ticket,TransformReduction.token_decode (by omega) hz.1 hz.2.2.1,← hc]
  have hu := h _ (List.mem_map.mpr ⟨x,List.mem_flatMap.mpr ⟨q,hq,hx⟩,rfl⟩)
  intro hd
  induction d with
  | zero => exact hu hd
  | succ _ ih => exact liftS stop ih

theorem tree (stop : Bool) :
    ∃ c : ℕ, ∀ {L m W A d e : ℕ} {lib : Library} {ts : Ticket → List ℕ},
    usable L m W → (m:ℝ) ≤ Real.exp L → m < 2^d →
    1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) →
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, Segment lib L e z (ts z)) →
    ∀ {xs : List Block}, Sound L xs → inventory L d m W A ⊆ xs →
    let l := readTree L ts xs d m W A true
    Fourier (level stop lib d) m W (2*treeRate L c ((L^2)^e:ℕ)*m)
      (Real.exp (-(A:ℝ)*L)) l ∧ Gives L d m W A ts l ∧
    l.reverse = readTree L ts xs d m W A false := by
  obtain ⟨k,run⟩ := recorded stop
  obtain ⟨c,hc⟩ := rawPrice_le k
  refine ⟨c,?_⟩
  intro L m W A d e lib ts hu he hd hL hs xs sound subset
  induction d generalizing m W A with
  | zero =>
    obtain ⟨_,hw,hw',_⟩ := (usable_iff ..).mp hu
    simp only [pow_zero] at hd
    omega
  | succ d ih =>
    rw [Nat.cast_succ] at hL
    have hn : (0:ℝ) ≤ d := by positivity
    have ha : (0:ℝ) ≤ A := by positivity
    have hl : 1000 ≤ L := by exact_mod_cast (show (1000:ℝ) ≤ L by linarith)
    obtain ⟨h100,hw,hw',hm⟩ := (usable_iff ..).mp hu
    have hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) := by
      unfold InitCapacity.factor
      linarith
    obtain ⟨b,ht,hv,_,act⟩ := run (lib:=level stop lib d) h100 hw hw' hm he hb (by linarith)
    rw [next hu d A] at hs
    let T₁ := fun x : Token => ts (x,A+4)
    have ht' := use_segment (ts:=ts) (lib:=lib) (e:=e) h100 hw hw' hm he hb ht
      (fun z hz => hs z (List.mem_append.mpr (.inl hz))) d stop
    let R := treeRate L c ((L^2)^e:ℕ)
    let F := fun u v => readTree L ts xs d u v (A+7) true
    rw [inventory_next hu] at subset
    have head : block L m W A ∈ xs := subset (List.mem_append.mpr (Or.inl List.mem_cons_self))
    have sub (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) :
        Fourier (level stop lib d) i.1 i.2 (2*R*i.1) (tolerance ((A:ℝ)+4) L/80) (F i.1 i.2) ∧
          Gives L d i.1 i.2 (A+7) ts (F i.1 i.2) := by
      obtain ⟨h₁,h₂,_⟩ := child_usable hu hi
      obtain ⟨hf,hg,_⟩ := ih (A:=A+7) h₁ ((Nat.cast_le.mpr h₂.le).trans he)
        (small_children h100 hw hw' hm hd _ hi) (by push_cast; linarith)
        (fun z hz => hs z (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hz⟩))))
        (fun _ hz => subset (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hz⟩))))
      exact ⟨upgrade hf le_rfl (by push_cast; exact child_precision h100 A),hg⟩
    dsimp only
    rw [Driver.descend sound head hu,Driver.descend sound head hu]
    change Fourier _ _ _ _ _ (forward L m W A (ticket L T₁) F) ∧
      Gives _ _ _ _ _ _ (forward L m W A (ticket L T₁) F) ∧ _
    have hact := act (g:=fun n _ => 2*R*n) (F:=F) ht' (fun i hi => (sub i hi).1)
    refine ⟨upgrade hact (whole_rate hl hw hw' hm he hb
      (hc (by omega) (by linarith) (by linarith)) ht _) le_rfl,?_,rfl⟩
    intro w
    rw [total_sum (by omega) hw hw' hm,exact_tickets h100 hw hw' hm he hb ht,
      prices (F:=F) (A:=A+7) (d:=d) (L:=L) (ts:=ts) _ w (fun i hi => (sub i hi).2),
      allLogs,next hu d A,List.flatMap_append,List.flatMap_map,List.map_append,List.sum_append]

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
    (xs.map (fun y => if y = x then (1:ℝ) else 0)).sum = (xs.count x : ℝ) := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    by_cases h : y = x <;> simp [h,ih,add_comm]

theorem Gives.perm (h : Gives L d m W A ts l) : l.Perm (allLogs L d m W A ts) := by
  apply List.perm_iff_count.mpr
  intro x
  have hx := h (fun y => if y = x then (1:ℝ) else 0)
  rw [indicator,indicator] at hx
  exact_mod_cast hx

theorem bound_sum (xs : List Ticket)
    (h : ∀ z ∈ xs, TransformReduction.actual V₀ T lib L e z (ts z)) :
    squares (xs.flatMap ts) ≤ volume (xs.map (restore L))*((L^2)^e) := by
  induction xs with
  | nil => simp [squares,volume]
  | cons x xs ih =>
    have hx := (h x List.mem_cons_self).1.bounded.1
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons,squares_append,List.map_cons,volume,List.map_cons,List.sum_cons,
      Nat.add_mul]
    exact Nat.add_le_add hx hr

theorem bound_logs (h : Gives L d m W A ts l)
    (ha : ∀ z ∈ RowCircuitGenerator.tape L d m W A, TransformReduction.actual V₀ T lib L e z (ts z))
    (hb : volume ((RowCircuitGenerator.tape L d m W A).map (restore L)) ≤ 2*L^6*m)
    (hr : ∀ r ∈ (RowCircuitGenerator.tape L d m W A).map (restore L),
      max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius m W) :
    Bounded (2*L^6*m*((L^2)^e)) (radius m W*((L^2)^e:ℕ)) l := by
  constructor
  · rw [squares,(h.perm.map (fun x => x^2)).sum_eq]
    exact (bound_sum _ ha).trans (Nat.mul_le_mul_right _ hb)
  · intro i hi
    obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp (h.perm.mem_iff.mp hi)
    have hp := (ha z hz).1.bounded.2 i hi
    exact hp.trans (mul_le_mul_of_nonneg_right
      (hr _ (List.mem_map.mpr ⟨z,hz,rfl⟩)) (by positivity))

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
    Complete stop V₀ T lib L d m W A e c δ := by
  obtain ⟨c,run⟩ := tree stop
  obtain ⟨_,make⟩ := expand_priced
  refine ⟨c,?_⟩
  intro lib L d m W A δ hn hu he hd ha hL hδ hs
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
  have hA : 0 < (A:ℝ) := Nat.cast_pos.mpr ha
  obtain ⟨p,hp,_,_⟩ := make hA hL hw hw' hd hm he
  have ht := tape_clock hp (A:=A) rfl hu he hL
  choose! ts hts using (fun z hz => serve layer hn (ht z hz) (hs z hz))
  obtain ⟨hf,hg,rev⟩ := run (ts:=ts) (lib:=lib) (e:=e) hu he hd hL
    (fun z hz => segment (hts z hz)) (Driver.inventory_sound L d m W A) (fun _ h => h)
  obtain ⟨hvol,hr⟩ := basis_geometry hp hw hw' hm he hA hL
  rw [← RowCircuitGenerator.tape_eq hp hu] at hvol hr
  refine ⟨ts,_,rfl,rev,hts,hg.perm,bound_logs hg hts hvol hr,upgrade hf ?_ hδ⟩
  have h₀ : 1000 ≤ L := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) d] : (1000:ℝ) ≤ L)
  exact mul_le_mul_of_nonneg_right (treeRate_le h₀ c (by positivity)) (by positivity)

theorem at_precision (stop : Bool) (layer : Layer61 V₀ T t N₀ e) :
    ∃ c : ℕ, ∀ {lib : Library} {k n W : ℕ} {ε : ℝ},
    2 ≤ k → N₀ ≤ (2000*k)^2 → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ k →
    (∀ z ∈ RowCircuitGenerator.tape (2000*k) (2*k+1) n W 1,
      ready V₀ lib t ((2000*k)^2) (decode z.1)) →
    Complete stop V₀ T lib (2000*k) (2*k+1) n W 1 e c ε := by
  obtain ⟨c,run⟩ := compile stop layer
  refine ⟨c,?_⟩
  intro lib k n W ε hk hN hw hw' he he' hx hs
  obtain ⟨hL,hlarge,hd,hm,hsize,herr⟩ :=
    RecursionNode.internal_precision hk (hw.trans hw') he he' hx
  exact run hN ((usable_iff ..).mpr ⟨by omega,hw,hw',hm⟩) hsize hd (by decide)
    (by simpa using hlarge) (by simpa using herr) hs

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
        ‖Model.run (Model.dagger u) (Model.clean D.wires a y) - Model.clean D.wires a x‖ ≤ δ := by
  intro D
  obtain ⟨ts,l,ff,rr,ht,hp,hb,hf⟩ := hc
  obtain ⟨a,u,k,hk,hu,hv,hr,ha⟩ := RowEncoding.both hf
  exact ⟨ts,l,a,u,k,ff,rr,ht,hp,hb,hk,hu,hv,fun _ h => hr _ (level_priced d stop h),ha⟩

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
    Have lib L m A (P*(1+R)) (fun _ => []) q := by
  intro a ha
  refine ⟨by simp [RowHalvingScale.Bounded,squares],?_⟩
  intro hd
  have o := (h a ha).2 hd
  obtain ⟨n,hx,hy,u,j,hj,hb,he⟩ := o.circuit
  refine ⟨o.iso,n,hx,hy,u,u.length,?_,.gates u,he⟩
  have hs : j ≤ q.cap m*P := by exact_mod_cast hj
  apply Nat.cast_le.mpr
  exact (priced (extended_priced hr) hb).trans
    ((Nat.add_le_add hs (Nat.mul_le_mul_right _ (h a ha).1.1)).trans_eq (by ring))

theorem empty_forward (hl : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (A : ℕ) :
    forward L m W A (fun _ => []) (fun _ _ => []) = [] := by
  have h := total_sum hl hw hw' hm (fun _ => []) (fun _ _ => []) A (fun _ => (1:ℝ))
  simp at h
  exact h

theorem stopped_tree :
    ∃ c : ℕ, ∀ {L m W A d e R : ℕ} {V₀ T : Machine} {lib : Library}
      {ts : RowCircuitGenerator.Ticket → List ℕ},
    usable L m W → (m:ℝ) ≤ Real.exp L → m < 2^d →
    1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) → Priced lib R →
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, TransformReduction.actual V₀ T lib L e z (ts z)) →
    (narrow Main.data m W).both (2*treeRate L c (((L^2)^e)*(1+R):ℕ)*m)
      (Real.exp (-(A:ℝ)*L)) := by
  obtain ⟨k,run⟩ := recursive_circuit true
  obtain ⟨c,hc⟩ := rawPrice_le k
  refine ⟨c,?_⟩
  intro L m W A d e R V₀ T lib ts hu he hd hL hr hs
  induction d generalizing m W A with
  | zero =>
    obtain ⟨_,hw,hw',_⟩ := (usable_iff ..).mp hu
    simp only [pow_zero] at hd
    omega
  | succ d ih =>
    rw [Nat.cast_succ] at hL
    have hn : (0:ℝ) ≤ d := by positivity
    have ha : (0:ℝ) ≤ A := by positivity
    have hl : 1000 ≤ L := by exact_mod_cast (show (1000:ℝ) ≤ L by linarith)
    obtain ⟨h100,hw,hw',hm⟩ := (usable_iff ..).mp hu
    have hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) := by
      unfold InitCapacity.factor
      linarith
    obtain ⟨b,ht,_,_,act⟩ := run (lib:=lib) h100 hw hw' hm he hb (by linarith)
    rw [next hu d A] at hs
    let T₁ := fun x : Token => ts (x,A+4)
    have hh : LocalFiles V₀ T lib L m W A e T₁ := by
      intro q hq x hx
      exact hs _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨x,List.mem_flatMap.mpr ⟨q,hq,hx⟩,rfl⟩)))
    have ht' := actual_log h100 hw hw' hm he hb ht hh
    let B := treeRate L c (((L^2)^e)*(1+R):ℕ)
    have sub (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) :
        Fourier lib i.1 i.2 (2*B*i.1) (tolerance ((A:ℝ)+4) L/80) [] := by
      obtain ⟨h₁,h₂,_⟩ := child_usable hu hi
      have child := ih (A:=A+7) h₁ ((Nat.cast_le.mpr h₂.le).trans he)
        (small_children h100 hw hw' hm hd _ hi) (by push_cast; linarith)
        (fun z hz => hs z (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hz⟩))))
      obtain ⟨a,u,hg,ha⟩ := child
      apply Fourier.local_gates
      refine ⟨a,u,hg,fun x y h n => (ha x y h n).1.trans ?_⟩
      push_cast
      exact child_precision h100 A
    have r := act (g:=fun n _ => 2*B*n) (F:=fun _ _ => []) (fun q hq => cash (ht' q hq) hr) sub
    rw [empty_forward (by omega) hw hw' hm] at r
    have k := upgrade r (whole_rate hl hw hw' hm he hb
      (hc (by omega) (by linarith) (by linarith)) ht _) le_rfl
    apply GateBounds.reverse
    simpa only [squares,List.map_nil,List.sum_nil,zero_mul,Nat.cast_zero,add_zero] using
      k.has (under_priced hr)

theorem stopped (layer : Layer61 V₀ T t N₀ e) :
    ∃ c : ℕ, ∀ {lib : Library} {L d m W A R : ℕ} {δ : ℝ},
    N₀ ≤ L^2 → usable L m W → (m:ℝ) ≤ Real.exp L → m < 2^d → 0 < A →
    1000+64*((A:ℝ)+7*d) ≤ (L:ℝ) → Real.exp (-(A:ℝ)*L) ≤ δ → Priced lib R →
    (∀ z ∈ RowCircuitGenerator.tape L d m W A, ready V₀ lib t (L^2) (decode z.1)) →
    (narrow Main.data m W).both
      ((L:ℝ)^(c+6)*((1:ℝ)+(((L^2)^e)*(1+R):ℕ))*m) δ := by
  obtain ⟨c,run⟩ := stopped_tree
  obtain ⟨_,issue⟩ := compile true layer
  refine ⟨c,?_⟩
  intro lib L d m W A R δ hn hu he hd ha hL hδ hr hs
  obtain ⟨ts,_,_,_,ht,_⟩ := issue hn hu he hd ha hL hδ hs
  obtain ⟨a,u,hg,h⟩ := run hu he hd hL hr ht
  have h₀ : 1000 ≤ L := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) A] : (1000:ℝ) ≤ L)
  exact ⟨a,u,hg.trans (mul_le_mul_of_nonneg_right (treeRate_le h₀ c (by positivity))
    (by positivity)),fun x y hv hx => ⟨(h x y hv hx).1.trans hδ,(h x y hv hx).2.trans hδ⟩⟩

end FourierSchur.RowEncoding

end
end
end
end
end

-- Row Extension Ready
section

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
    (hn : N₀ ≤ N) (ha : 0 < A) (q : Safe A D C c) : Complete V T t N e A D C c := by
  intro lib L M u s w G R δ E g η h hA hm hs hg hi hb hl hL hη ch hf
  obtain ⟨bills,b⟩ := issue hT hn h ha hA hm hs hg hi
  have p := b.run q h hb hl hL hη ch hf
  exact ⟨⟨bills,b,b.four hp⟩,p.dual b⟩

theorem algorithm_5_2 (hp : Printed T) (hT : Rows52 V T t N₀ e) (A D : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ N ≥ N₀, Complete V T t N e A D C c := by
  obtain ⟨C,c,q⟩ := physical A D ha
  exact ⟨C,c,fun _ hn => complete hp hT hn ha q⟩

theorem algorithm_5_2_uniform (hp : Printed T) (hT : Layer61 V T t N₀ e)
    (D : ℝ) (hb : 0 ≤ D) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A ≥ (1:ℝ), ∀ N ≥ N₀, Complete V T t N e A D C c := by
  obtain ⟨C,c,q⟩ := safe_uniform D hb
  exact ⟨C,c,fun _ ha _ hn => complete hp hT.rows52 hn (zero_lt_one.trans_le ha) (q ha)⟩

theorem Dual.physical {h : Input L M u s w} (p : Dual lib B H T N h A E g η C c) :
    let P := gatePrice T N L M u s w
    let hu := (dimensions h).2.2.2.1
    let hs := (dimensions h).2.2.2.2
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (linearCost L M u s w P E g C c) (η + Real.exp (-A*L)) ∧
    (η ≤ tolerance A L → AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (cost L M u s w P E g C c) (Real.exp (-A*L))) := by
  obtain ⟨_,_,_,_,hf,hg⟩ := p
  exact ⟨hf.export_both.1,fun hη => (hg hη).export_both.1⟩

end FourierSchur.RowExtension

end
end

-- Permutation Network Result
section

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

theorem catalog_fast : Fast catalog := by
  have h := TMPair.unpair.comp TMPair.unpair.fst
  have m := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp m.snd
  have y := TMPair.unpair.comp u.snd
  have l := RowHalvingPrint.small_clog.comp h.fst
  have a := RowHalvingPrint.small_clog.comp h.snd
  have b := RowHalvingPrint.initialWidth_small l m.fst u.fst a
  have j := RowHalvingPrint.explicitJ_small l m.fst u.fst a
  have p := program_fast (SmallUniform.npow l.binary 2) l m.fst u.fst y.fst a
  exact b.binary.pair (j.binary.pair (p.pair
    (RowHalvingPrint.bridges_fast l.binary m.fst u.fst j)))

theorem catalog_job (L M r v A i : ℕ) :
    let J := explicitJ L M r A
    catalog (job L M r v A i) = (initialWidth L M r A,J,
      TMList.Rows.mk (program (L^2) L M r v J),TMList.Rows.mk (RowHalvingPrint.bridges L M r J)) := by
  simp only [catalog,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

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
      (tariff M N e J x y (logbook L M r v J bills)) := by
  rw [program_eq h]
  obtain ⟨K,hu,hz,c,g,hg,hc,hd,hl,hl',he⟩ := hr
  refine ⟨K,hu,hz,c,g,hg,hc,hd,?_,he⟩
  intro w hw
  have hfee : actualCost T x y (address N L r v) (calls L M r v J) ≤
      tariff M N e J x y (logbook L M r v J bills) w :=
    add_le_add (mul_le_mul_of_nonneg_left (all_prices hp hw) (by norm_num)) le_rfl
  exact ⟨hl.trans (add_le_add le_rfl hfee),hl'.trans (add_le_add le_rfl hfee)⟩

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
          ((program N L M r v J).map Prod.fst) lib (tariff M N e J x y l) := by
  obtain ⟨K,C,i,j,hc⟩ := assemble hT B hB
  refine ⟨catalog_fast,runAt_printed ht,jump_printed,hT.rows52,K,C,i,j,?_⟩
  intro A lib L M r v h hn ha hb hl N J b d q hi
  obtain ⟨hmin,hfit,hJ,hw,he,hN,h₆,_,hsize⟩ := schedule h ha hB hb
  obtain ⟨bs,hp,hs,hu⟩ := hc h hn ha hb hl hi
  obtain ⟨hf,hf'⟩ := inner_bounds hs hN
  refine ⟨hmin,hfit,hJ,hw,he,program_length ..,RowHalvingScale.call_count ..,h₆,hsize,
    bs,hp,?_,hf,hf',?_⟩
  · exact fun _ _ hk => ⟨runAt_eq T h hk,same_bill h hp hk⟩
  · intro x y hx hy
    exact realize h hp (hu x y hx hy)

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Advance
section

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
    run C (ReachPad hn (frontier k x a)) - ReachPad hn (frontier (k+1) x a) = 0 := by
  obtain ⟨hu,hv⟩ := hi (slice a x)
  rw [frontier,frontier,src_packet,dst_packet]
  by_cases ha : a.val<k
  · rw [if_pos ha,if_pos (by omega),hv,sub_self]
  · rw [if_neg ha,if_neg (by omega),hu,sub_self]

theorem selected_frontier (a : Digit n) (hk : 2≤a.val) (hd : 0≤δ)
    (he : packetSelected (Nat.le_of_lt_succ a.isLt) hn C δ) (x : SmallCapacity.Inputs n) :
    ‖run C (ReachPad hn (frontier a.val x.val a)) -
      ReachPad hn (frontier (a.val+1) x.val a)‖ ≤ δ := by
  rw [frontier,frontier,if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _),src_packet,dst_packet]
  have hs := he (slice a x.val)
  rw [SmallConvert.size (by omega)] at hs
  exact hs.trans (mul_le_of_le_one_right hd (SmallCapacity.bound a x))

theorem advance_of_sectors (hk : 2≤k) (h : k≤n) (hd : 0≤δ)
    (he : packetSelected h hn C δ)
    (hi : ∀ m (hm : m≤n), m≠k → packetIdle hm hn C) : Advances hn C k δ := by
  intro x
  let a : Digit n := ⟨k,Nat.lt_succ_of_le h⟩
  rw [sectorSum,sectorSum,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · exact selected_frontier a hk hd he x
  · intro b _ hne
    have hb : b.val≠k := fun e => hne (Fin.ext e)
    exact idle_frontier k b hb (hi _ _ hb) _

theorem sectorGate_advances (hk : 2≤k) (h : k≤n) (D : ℕ) :
    Advances (capData n D) (sectorGate hk h D) k (((2:ℝ)^D)⁻¹) :=
  advance_of_sectors hk h (by positivity) (sectorGate_run hk h D)
    (fun _ hm hne => sectorGate_skips hk h D hm hne)

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Charge
section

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
    budget M r d v + 6*total M r d v ≤ 200000*allowance M := by
  have hw : Split.digitWidth M ≤ bits M+1 := AppendRoute.size_le M
  have hM : M*(bits M+1) ≤ allowance M :=
    Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)
  have h₁ : bits M+1 ≤ allowance M := (Nat.le_mul_of_pos_left _ hm).trans hM
  have h₂ : M ≤ allowance M := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hM
  have h₃ : Split.span M ≤ allowance M := (Nat.mul_le_mul_left M hw).trans hM
  have h₄ : Scan.size M ≤ 20*allowance M :=
    (RowRecursionPrint.scan_cost_le hm).trans (Nat.mul_le_mul_left _ hM)
  have h₅ : Scan.span M 0 ≤ 3*allowance M := by
    change Split.span M+(Split.span M+(bits M+0)) ≤ _
    omega
  have h₆ : Scan.full M 0 ≤ 4*allowance M := by unfold Scan.full; omega
  have h₇ : Scan.space M 0 ≤ 28*allowance M := by unfold Scan.space; omega
  have h₈ : amount M ≤ 36*allowance M := by
    unfold amount fee countPair sumFee
    have he : M*Split.digitWidth M ≤ allowance M := h₃
    nlinarith only [hm,h₂,he]
  have h₉ (n : ℕ) (h : n ≤ 2*M+1) : M*dim n ≤ allowance M :=
    (Nat.mul_le_mul_left M (Nat.clog_mono_right 2 h)).trans h₃
  have h₁₀ (n : ℕ) (h : n ≤ 2*M+1) : span M n ≤ 2*allowance M :=
    Nat.add_le_add (Nat.le_of_succ_le h₁) (h₉ n h) |>.trans (two_mul _).ge
  have ht : span M (2*M+1) ≤ 2*allowance M := h₁₀ _ le_rfl
  have shortcuts (n : ℕ) (h : n ≤ 2*M+1) :
      space M n ≤ 41*allowance M ∧ RowExtensionPrinter.cost M n ≤ 870*allowance M := by
    have := h₁₀ n h
    unfold space RowExtensionPrinter.cost
    omega
  obtain ⟨he₁,he₂⟩ := shortcuts (r+d) (by omega)
  obtain ⟨hf₁,hf₂⟩ := shortcuts d (by omega)
  have hg : Path.head M ≤ 2*allowance M := by unfold Path.head; omega
  have hs := RowRecursionPrint.Stage.total_bound hm
  have hw' : width M r d ≤ RowRecursionPrint.Stage.room M+240*allowance M := by
    unfold width Layout.work Path.work RowRecursionPrint.Stage.room
    omega
  have hc : cost M r d ≤ RowRecursionPrint.Stage.cost M+4500*allowance M := by
    unfold cost Path.gateBound RowRecursionPrint.Stage.cost
    omega
  have htag : header M ≤ 6*allowance M := by unfold header size; omega
  have hb : body M d ≤ allowance M := h₉ _ (by omega)
  have hu : bits v ≤ bits M := Nat.clog_mono_right _ (Nat.succ_le_succ hv)
  have hinput : Guard.size M (header M) (body M d) ≤ 10*allowance M := by
    unfold Guard.size Heads.span
    omega
  have houtput : Guard.size v (header M) (body M d) ≤ 10*allowance M := by
    unfold Guard.size Heads.span
    omega
  have hm' : RowRecursionPrint.count (bits M) ≤ 14*allowance M := by
    unfold RowRecursionPrint.count RowRecursionPrint.block
    omega
  have hl : rearrange M r d ≤ width M r d+13*allowance M := by
    change width M r d+Guard.size M (header M) (body M d)+2+1 ≤ _
    omega
  have hp : park M d v ≤ 26*allowance M := by
    apply max_le
    · change Guard.size M (header M) (body M d)+(1+(RowRecursionPrint.count (bits M)+1)) ≤ _
      omega
    · change Guard.size M (header M) (body M d)+Guard.size v (header M) (body M d)+2+1 ≤ _
      omega
  unfold total budget
  omega

theorem charged (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : v ≤ M) :
    let C := assemble hm hn v
    C.length + 6*total M r d v ≤ AppendRoute.fee M ∧
      (dagger C).length + 6*total M r d v ≤ AppendRoute.fee M := by
  have ht := price hm hn v
  have hb := charge hm hn hv
  have he : 200000*allowance M ≤ AppendRoute.fee M := by
    unfold AppendRoute.fee
    rw [Nat.mul_assoc 15000000]
    exact Nat.mul_le_mul_right _ (by decide)
  exact ⟨(Nat.add_le_add_right ht.1 _).trans (hb.trans he),
    (Nat.add_le_add_right ht.2 _).trans (hb.trans he)⟩

end FourierSchur.RowExtensionPrinter.Stage

end

-- Small Uniform Chronology Skip Product
section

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
      ReachPad hn (sectorSum (r+2) x.val)‖ ≤ (r:ℝ)*δ := by
  induction r with
  | zero =>
    change ‖ReachPad hn (sectorSum 2 x.val) - ReachPad hn (sectorSum 2 x.val)‖ ≤ _
    simp
  | succ r ih =>
    rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
      Nat.cast_succ,add_mul,one_mul]
    have he := ih (fun i hi => h i (by omega))
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run (U r) (ReachPad hn (sectorSum (r+2) x.val))) _).trans (add_le_add ?_ (h r (by omega) x))
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact he

theorem sector_complete {U : ℕ → Circuit N} (hr : n<r+2)
    (h : ∀ i<r, Advances hn (U i) (i+2) δ) :
    PacketAction hn (rowRange U r) ((r:ℝ)*δ) := by
  intro x
  have hs := sector_product h x
  rw [sectorSum_start,sectorSum_end _ hr] at hs
  exact hs

theorem sector_trivial (hn : W n ≤ N) (h : n<2) :
    PacketAction hn [] 0 := by
  have hh := sector_complete (hn:=hn) (r:=0) (δ:=0) (U:=fun _ => []) h (fun _ hi => by omega)
  rw [mul_zero] at hh
  exact hh

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Core
section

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

theorem pairSize_fast (hl : Fast L) : Fast (fun q => pairSize (L q)) :=
  nplus (RowRecursionPrint.Split.span_fast hl) (RowRecursionPrint.Split.span_fast hl)
theorem loadSize_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) :
    Fast (fun q => loadSize (L q) (R q) (D q)) :=
  Load.room_fast (pairSize_fast hl) (bits_fast hl) (body_fast hl (nplus hr hd))
    (RowRecursionPrint.Scan.space_fast hl (fast_const 0)) (Path.work_fast hl hr hd)
theorem load_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => loadSize (L q) (R q) (D q))
      (fun q => loader (hm q) (R q) (D q)) :=
  Load.print (pairSize_fast hl) (bits_fast hl) (body_fast hl (nplus hr hd))
    (RowRecursionPrint.Scan.space_fast hl (fast_const 0)) (Path.work_fast hl hr hd)
    (fun q => pos (hm q)) (fun _ => canLoad _) (fun _ => fitsIn _ _ _)

abbrev sepSize (M r d : ℕ) := max (loadSize M r d) (rearrange M r d)
def separate (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : Circuit (sepSize M r d) :=
  widen (le_max_left _ _) (loader hm r d) ++
    widen ((fromStage M r d).trans (le_max_right _ _)) (gates hm hn) ++
    widen (le_max_right _ _) (layout hm r d)
theorem sepIn (M r d : ℕ) : entrance M r d ≤ sepSize M r d :=
  (beforeLoad M r d).trans (le_max_left _ _)
theorem sepOut (M r d : ℕ) : Guard.size M (header M) (body M d) ≤ sepSize M r d :=
  (toTest M r d).trans (le_max_right _ _)

theorem separate_run (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (i : Basis M r d h w) :
    run (separate hm hn) (ReachPad (sepIn M r d) (ket (packed hd i))) =
      ReachPad (sepOut M r d) (ket (raw hd i)) := by
  have hp := le_max_right (loadSize M r d) (rearrange M r d)
  have a := enlarge (le_max_left (loadSize M r d) (rearrange M r d)) (load_run hm hd i)
  have b := expand_run ((fromStage M r d).trans hp) (action hm hd hn i)
  have c := enlarge hp (layout_run hm hd i)
  have abc := chain_run (chain_run a b) c
  unfold separate
  exact abc

theorem separate_print (hl : Fast L) (hr : Fast R) (hd : Fast D)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => sepSize (L q) (R q) (D q))
      (fun q => separate (hm q) (hn q)) := by
  have hw := max_fast (loadSize_fast hl hr hd) (rearrange_fast hl hr hd)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform (load_print hl hr hd hm) hw (fun _ => le_max_left _ _))
    (widen_uniform (gates_print hl hr hd hm hn) hw
      (fun _ => (fromStage _ _ _).trans (le_max_right _ _))))
    (widen_uniform (layout_print hl hr hd hm) hw (fun _ => le_max_right _ _))

theorem prefix_print (hl : Fast L) (hr : Fast R) (hd : Fast D) (hv : Fast V)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => full (L q) (R q) (D q) (V q))
      (fun q => prefixGates (hm q) (hn q) (V q)) := by
  have hw := max_fast (loadSize_fast hl hr hd) (total_fast hl hr hd hv)
  exact TMAdjoint.uniform_append
    (widen_uniform (load_print hl hr hd hm) hw (fun _ => le_max_left _ _))
    (widen_uniform (assemble_print hl hr hd hv hm hn) hw (fun _ => le_max_right _ _))

theorem load_estimate (hm : 1 ≤ M) (r d : ℕ) :
    entrance M r d ≤ width M r d ∧ loadSize M r d ≤ 2*width M r d+3 ∧
      (loader hm r d).length ≤ 48+3*width M r d := by
  have ha := (Nat.le_add_right (pairSize M) (bits M)).trans (canLoad M)
  have hb := fitsIn M r d
  have hx : entrance M r d ≤ width M r d := Nat.add_le_add ha (Nat.add_le_add hb hb)
  have he : (loader hm r d).length ≤ 48+entrance M r d+2*width M r d :=
    Load.price (pos hm) (canLoad M) (fitsIn M r d)
  change _ ∧ entrance M r d+width M r d+2+1 ≤ _ ∧ _
  exact ⟨hx,by omega,by omega⟩

theorem complete_price (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : v ≤ M) :
    (prefixGates hm hn v).length + 6*full M r d v ≤ 600000*allowance M ∧
    (separate hm hn).length + 6*sepSize M r d ≤ 600000*allowance M := by
  have hb := charge hm hn hv
  have hf := (price hm hn v).1
  have hs : (gates hm hn).length + (layout hm r d).length ≤ budget M r d v :=
    (Nat.add_le_add (bound hm hn)
      (Layout.price (pos hm) (fitsLow M) (fitsOut M r d))).trans (Nat.le_add_right _ _)
  have ht : 1 ≤ allowance M := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  have hx := stagePad M r d v
  have hy : rearrange M r d ≤ total M r d v := Nat.le_add_right _ _
  obtain ⟨_,hsize,hcost⟩ := load_estimate hm r d
  simp only [prefixGates,separate,List.length_append,widen_length,full,sepSize]
  omega

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Small Uniform Chronology Skip Family
section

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
theorem capWidth_fast : Fast capWidth := capacityWidth_fast degree_fast TMPair.unpair.snd
theorem capList_print : Uniform parameters capWidth capList := by
  apply uniform_range capRows capWidth_fast count_fast
  · intro q
    exact row_length_lower _ (fun j => (sectorGate_fee _ _ _).1) _
  · exact sectorGate_print (degree_fast.comp TMPair.unpair.fst)
      (nplus level_fast (fast_const 1)) (TMPair.unpair.snd.comp TMPair.unpair.fst)
      (fun z => Nat.succ_le_succ (level_pos z.unpair.1 z.unpair.2))
      (fun z => level_lt z.unpair.1 z.unpair.2)

theorem capList_action (q : ℕ) :
    PacketAction (capData (degree q) q.unpair.2) (capList q)
      ((count q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹) := by
  apply sector_complete (U:=capRows q) (show degree q < count q+2 from Nat.lt_succ_self _)
  intro i hi
  have he : i+2 = level q i+1 := by rw [level_eq hi]
  rw [he]
  exact sectorGate_advances _ _ _

theorem coherent_generated :
    Fast capWidth ∧ Uniform parameters capWidth capList ∧
    Uniform parameters capWidth (fun q => dagger (capList q)) ∧
    ∀ q, PacketAction (capData (degree q) q.unpair.2) (capList q)
      ((count q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹) :=
  ⟨capWidth_fast,capList_print,TMAdjoint.uniform_dagger capList_print,capList_action⟩

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Program
section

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

theorem positive (q : ℕ) : 1 ≤ cap q := Nat.succ_pos _
theorem valid (q : ℕ) : kept q+small q ≤ 2*cap q := by unfold kept small; omega
abbrev physicalWidth (q : ℕ) := full (cap q) (kept q) (small q) (window q)
abbrev physical (q : ℕ) : Circuit (physicalWidth q) := prefixGates (positive q) (valid q) (window q)
theorem clip {x y : ℕ → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun q => min (x q) (y q)) :=
  min_fast.comp (hx.pair hy)
theorem minus {x y : ℕ → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun q => x q-y q) :=
  nat_sub.comp (hx.pair hy)
theorem left_fast : Fast (fun q : ℕ => q.unpair.1.unpair) :=
  TMPair.unpair.comp TMPair.unpair.fst
theorem right_fast : Fast (fun q : ℕ => q.unpair.2.unpair) :=
  TMPair.unpair.comp TMPair.unpair.snd
theorem cap_fast : Fast cap := by
  unfold cap
  exact nplus left_fast.fst (fast_const 1)
theorem small_fast : Fast small := by
  unfold small
  exact clip right_fast.fst (nprod (fast_const 2) cap_fast)
theorem kept_fast : Fast kept := by
  unfold kept
  exact clip left_fast.snd (minus (nprod (fast_const 2) cap_fast) small_fast)
theorem window_fast : Fast window := by
  unfold window
  exact cutoff_fast cap_fast kept_fast small_fast right_fast.snd
theorem sizes : Fast cap ∧ Fast kept ∧ Fast small ∧ Fast window :=
  ⟨cap_fast,kept_fast,small_fast,window_fast⟩

theorem split_binary :
    Uniform parameters (fun q => sepSize (cap q) (kept q) (small q))
      (fun q => separate (positive q) (valid q)) ∧
    Uniform parameters (fun q => sepSize (cap q) (kept q) (small q))
      (fun q => dagger (separate (positive q) (valid q))) := by
  obtain ⟨m,r,d,_⟩ := sizes
  have h := separate_print m r d positive valid
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

theorem physical_binary :
    Uniform parameters (fun q => full (cap q) (kept q) (small q) (window q))
      (fun q => prefixGates (positive q) (valid q) (window q)) ∧
    Uniform parameters (fun q => full (cap q) (kept q) (small q) (window q))
      (fun q => dagger (prefixGates (positive q) (valid q) (window q))) := by
  obtain ⟨m,r,d,v⟩ := sizes
  have h := prefix_print m r d v positive valid
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

def chain (M r d w : ℕ) (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : Σ n, Circuit n :=
  ⟨full M r d (d*cutoff M (r+d) w),prefixGates hm hn (d*cutoff M (r+d) w)⟩

theorem physical_exact (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (w : ℕ) :
    let q := RowRecursionPrint.request (M-1) r d w
    (⟨physicalWidth q,physical q⟩ : Σ n, Circuit n) = chain M r d w hm hn := by
  intro q
  have hc : cap q = M := by
    simp only [q,cap,RowRecursionPrint.request,Nat.unpair_pair]
    omega
  have hs : small q = d := by
    rw [small,hc]
    simp only [q,RowRecursionPrint.request,Nat.unpair_pair]
    omega
  have hr : kept q = r := by
    rw [kept,hc,hs]
    simp only [q,RowRecursionPrint.request,Nat.unpair_pair]
    omega
  change chain (cap q) (kept q) (small q) q.unpair.2.unpair.2 (positive q) (valid q) = _
  have f {M₁ r₁ d₁ b₁ : ℕ} (h₁ : 1 ≤ M₁) (h₂ : r₁+d₁ ≤ 2*M₁)
      (e₁ : M₁=M) (e₂ : r₁=r) (e₃ : d₁=d) (e₄ : b₁=w) :
      chain M₁ r₁ d₁ b₁ h₁ h₂ = chain M r d w hm hn := by
    subst M₁ r₁ d₁ b₁
    rfl
  exact f _ _ hc hr hs (by simp [q,RowRecursionPrint.request])

theorem physical_price (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : d*cutoff M (r+d) w ≤ M) :
    let q := RowRecursionPrint.request (M-1) r d w
    (physical q).length+6*physicalWidth q ≤ 600000*allowance M ∧
    (dagger (physical q)).length+6*physicalWidth q ≤ 600000*allowance M := by
  intro q
  rw [dagger_cost]
  have e := congrArg (fun z : Σ n, Circuit n => z.2.length+6*z.1) (physical_exact hm hn w)
  have g := e.trans_le (complete_price hm hn hv).1
  exact ⟨g,g⟩

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Extension Printer Typed
section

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
    code (Ports.front hd (index i)) = packed hd i := by
  simp only [Ports.front,old,HodgeLift.code_prod]
  rfl

theorem back_layout (hd : 2 ≤ d) (i : Basis M r d h w) :
    code (Ports.back hd (index i)) = raw hd i := by
  simp only [Ports.back,RowRecursionSplit.pairTarget,HodgeLift.code_prod]
  exact congrArg (join (labels i)) (congrArg₂ join
    (packet_eq hd (leftInput (index i))) (packet_eq hd (rightInput (index i))))

theorem block (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun i : Basis M r d h w => ket (code (old hd (index i))))
      (fun i => ket (rawBits (d:=d) (by omega) (index i))) (2*AppendRoute.fee M) := by
  have hm : 1 ≤ M := by omega
  have a := (Ports.enter hm hd hn).reindex (index (h:=h) (w:=w))
  have b := (Ports.exit hm hd hn).reindex (index (h:=h) (w:=w))
  simp only [front_layout] at a
  simp only [back_layout] at b
  have p := (complete_price hm hn (Nat.zero_le M)).2
  have c : Reach (fun i : Basis M r d h w => ket (packed hd i))
      (fun i => ket (raw hd i)) (600000*allowance M) :=
    ⟨sepSize M r d,sepIn M r d,sepOut M r d,by omega,by omega,
      separate hm hn,by omega,separate_run hm hd hn⟩
  apply ((a.trans c).trans b).mono
  change _ ≤ 2*(15000000*M*(Nat.clog 2 (M+1)+1)^3)
  rw [Nat.mul_assoc 15000000]
  change _ ≤ 2*(15000000*allowance M)
  omega

theorem tested (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w v : ℕ) :
    Reach (RowRecursionLength.unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (RowRecursion.tested (by omega) t v) (splitPrice M) := by
  have e := RowRecursionLedger.Stage.lift hd ht (block hd hn h w)
  exact (e.trans (RowRecursionPrint.generated_test (by omega) M r h w v t)).mono
    (Nat.add_le_add le_rfl (RowRecursion.price_bound (d:=d) (by omega) (by omega)))

theorem ready (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (hδ : 0 ≤ δ)
    (hc : Shift lib M (r+2*Δ) w (by omega) (parameter L Δ) G δ l) :
    RowRecursionLedger.Step lib (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (entry (by omega))
      (ideal (by omega) (parameter L Δ) (cutoff M (r+2*Δ) w))
      ((RowRecursionLength.cost M:ℝ)+G+splitPrice M) (δ + Real.exp (-A*L)) l := by
  have hd : 2 ≤ 2*Δ := by omega
  have hn : r+2*Δ ≤ 2*M := by omega
  have t := tested hd hn (zero_lt_one.trans (parameter_gt hL hΔ)) h w (cutoff M (r+2*Δ) w)
  have a := (RowRecursionLedger.Stage.shift_first (by omega) hd hn h hδ hc).trans
    (RowRecursionLedger.Step.local_gates lib (RowRecursion.Step.of_reach (weight:=fun ψ => ‖ψ‖) t))
  rw [add_zero,List.append_nil] at a
  have b := a.trans (RowRecursionLedger.Step.local_gates lib (RowRecursion.Step.of_norm (tested_error hL hC hA hΔ hu hs)))
  rw [List.append_nil,add_zero] at b
  obtain ⟨N,hx,hy,c,j,hj,hb,he⟩ := b
  exact ⟨N,hx,hy,c,j,hj.trans (add_le_add (le_add_of_nonneg_left
    (Nat.cast_nonneg (RowRecursionLength.cost M))) le_rfl),hb,he⟩

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Small Uniform Chronology Skip Raw
section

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

theorem capRequest_fast : Fast capRequest :=
  fast_two (f:=request) request_fast TMPair.unpair.fst TMPair.unpair.snd
theorem rawWidth_fast : Fast rawWidth := capWidth_fast.comp capRequest_fast
theorem rawCount_fast : Fast rawCount :=
  nat_sub.comp (TMPair.unpair.fst.pair (fast_const 1))

theorem rawCapacity_print : Uniform parameters rawWidth rawCapacity := by
  apply uniform_range (fun q => capRows (capRequest q)) rawWidth_fast rawCount_fast
  · intro q
    exact row_length_lower _ (fun j => (sectorGate_fee _ _ _).1) _
  · have hu := capRequest_fast.comp TMPair.unpair.fst
    have hv := level_pair_fast.comp (hu.pair TMPair.unpair.snd)
    exact sectorGate_print (degree_fast.comp hu) (nplus hv (fast_const 1)) (TMPair.unpair.snd.comp hu)
      (fun z => Nat.succ_le_succ (level_pos (capRequest z.unpair.1) z.unpair.2))
      (fun z => level_lt (capRequest z.unpair.1) z.unpair.2)

theorem record_mono (h : k≤n) : W k ≤ W n :=
  Nat.mul_le_mul (show k*4+1≤n*4+1 by omega) (split_mono h)

theorem capDecoded (q : ℕ) :
    q.unpair.1 ≤ degree (capRequest q) ∧
    (capRequest q).unpair.2=q.unpair.2 ∧
    (2≤q.unpair.1 → degree (capRequest q)=q.unpair.1 ∧ count (capRequest q)=rawCount q) := by
  simp only [capRequest,degree,count,request,rawCount,Nat.unpair_pair]
  refine ⟨by omega, trivial, fun h => ⟨by omega, by omega⟩⟩

theorem rawFit (q : ℕ) : W q.unpair.1 ≤ rawWidth q :=
  (record_mono (capDecoded q).1).trans (capData _ _)

theorem packet_retarget (h : m=n) (hm : W m≤N) (ha : PacketAction hn C δ) :
    PacketAction hm C δ := by
  subst m
  exact ha

theorem rawCapacity_action (q : ℕ) :
    PacketAction (rawFit q) (rawCapacity q) ((rawCount q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹) := by
  by_cases hk : 2≤q.unpair.1
  · obtain ⟨hu,hv⟩ := (capDecoded q).2.2 hk
    have ht := packet_retarget hu.symm (rawFit q) (capList_action (capRequest q))
    rw [hv,(capDecoded q).2.1,capList,hv] at ht
    exact ht
  · have he : rawCount q = 0 := by unfold rawCount; omega
    rw [rawCapacity,he,Nat.cast_zero,zero_mul]
    exact sector_trivial _ (by omega)

end FourierSchur.SmallUniform

end
end

-- Row Extension Integrated
section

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

theorem room (M r d : ℕ) : r+d ≤ 2*expand M r d :=
  le_trans (le_max_of_le_right (le_max_right _ _))
    (Nat.le_mul_of_pos_left _ (by decide))

def device (M r d : ℕ) : Σ n, Circuit n :=
  ⟨sepSize (expand M r d) r d,separate (le_max_left _ _) (room M r d)⟩

def splitDevice (z : ℕ) := device (fields z).1 (fields z).2.1 (fields z).2.2

theorem binary {M R D : ℕ → ℕ} (m : Fast M) (r : Fast R) (d : Fast D)
    (hm : ∀ q, 1 ≤ M q) (hn : ∀ q, R q+D q ≤ 2*M q) :
    Printed (fun q => ⟨sepSize (M q) (R q) (D q),separate (hm q) (hn q)⟩) := by
  have hu := separate_print m r d hm hn
  have hw : Fast (fun q => sepSize (M q) (R q) (D q)) :=
    max_fast (loadSize_fast m r d) (rearrange_fast m r d)
  exact ⟨hw,hu,TMAdjoint.uniform_dagger hu⟩

theorem device_printed {M R D : ℕ → ℕ} (m : Fast M) (r : Fast R) (d : Fast D) :
    Printed (fun q => device (M q) (R q) (D q)) := by
  have hx : Fast (fun q => expand (M q) (R q) (D q)) :=
    max_fast (fast_const 1) (max_fast m (nplus r d))
  exact binary hx r d (fun _ => le_max_left _ _) (fun q => room (M q) (R q) (D q))

theorem caps_fast {L M u : ℕ → ℕ} (l : Fast L) (m : Fast M) (a : Fast u) :
    Fast (fun z => (M z,retained (L z) (u z),2*delta (L z) (u z))) := by
  have d := nprod (fast_const 2) (RowHalvingPrint.delta_fast l a)
  exact m.pair ((nat_sub.comp (a.pair d)).pair d)

theorem leading : Fast (fun z : ℕ => z.unpair.1.unpair.2) :=
  (TMPair.unpair.comp TMPair.unpair.fst).snd

theorem middle : Fast (fun z : ℕ => z.unpair.2.unpair.1.unpair) :=
  TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.snd).fst

theorem fields_fast : Fast fields := by
  unfold fields
  exact caps_fast leading middle.fst middle.snd

theorem split_printed : Printed splitDevice := by
  unfold splitDevice
  exact device_printed fields_fast.fst fields_fast.snd.fst fields_fast.snd.snd

theorem device_exact {M r d : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ M) :
    device M r d = ⟨sepSize M r d,separate hm (by omega : r+d ≤ 2*M)⟩ := by
  have e : expand M r d = M := by unfold expand; omega
  unfold device
  have q {a : ℕ} (ha : 1 ≤ a) (hb : r+d ≤ 2*a) (eq : a = M) :
      (⟨sepSize a r d,separate ha hb⟩ : Σ n, Circuit n) =
        ⟨sepSize M r d,separate hm (by omega : r+d ≤ 2*M)⟩ := by
    subst a
    rfl
  exact q _ _ e

theorem split_exact {N L M u s w : ℕ} (h : Input L M u s w) :
    let hm := (scale h).2.2.2
    let hn := (dimensions h).1.trans_le h.site
    splitDevice (Rows.pack N L M u s w) =
      ⟨sepSize M (retained L u) (2*delta L u),
       separate hm (by omega : retained L u+2*delta L u ≤ 2*M)⟩ := by
  intro hm hn
  simp only [splitDevice,fields,Rows.pack,Nat.unpair_pair]
  exact device_exact hm hn

open Model NandCompiler QueryPhysical RowRecursionLedger
open AppendInsert (parameter parameter_gt Source)
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm)

theorem plan {A B C : ℝ} {c : ℕ} (decode : Decoder A B C c) :
    Plan Stopped A B C c := by
  unfold Decoder at decode
  intro lib l₁ l₂ l₃ l₄ lE lF M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have f := RowExtensionPrinter.Stage.ready hl hb hA hΔ hu hs hδ c₁
  have dm := decode hd hv hvw hl hA he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step lib wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) (l₂.reverse ++ (triple lF).reverse) := by
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionInsert.insert hd hs hn ht w))
  have enc := child_step hl hb hA hΔ hu hs w (add_nonneg hη hδ) child c₃
  have last := tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  constructor
  · have q := f.trans ((Step.local_gates lib (clean_flag (by omega) t v)).trans tail)
    simp only [RowRecursionLedger.chain,List.nil_append,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hδ]
  · intro hε
    have q := splice f (guard_suffix (by omega) tail)
    simp only [RowRecursionLedger.chain,List.append_nil,List.append_assoc] at q ⊢
    refine stop hd hs q ?_
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hε]

variable {V T : ℕ → Σ n, Circuit n} {t N₀ e : ℕ}

theorem both (hp : Printed T) (hT : Rows52 V T t N₀ e) (A B : ℝ) (ha : 0 < A) :
    Printed splitDevice ∧ (∀ i, Printed (Rows.execute T i)) ∧
    ∃ C : ℝ, ∃ c : ℕ, ∀ N ≥ N₀,
      Assembly V T t N e A B C c ∧ Complete V T t N e A B C c := by
  obtain ⟨C,c,decode⟩ := projected_fourier (A+1) B (by linarith)
  have h : Decoder A B C c := by
    intro lib l lF M d v w L g t G δ hd hv hvw hl _ he hδ c₂ hf r h W
    exact decode hd hv hvw hl he hδ c₂ hf
  have q : Safe A B C c := dispatch (plan h)
  exact ⟨split_printed,Rows.execute_printed hp,C,c,
    fun _ hn => ⟨assemble hp hT hn ha q,complete hp hT hn ha q⟩⟩

theorem family (hp : Printed T) (hT : Layer61 V T t N₀ e) (B : ℝ) (hb : 0 ≤ B) :
    Printed splitDevice ∧ (∀ i, Printed (Rows.execute T i)) ∧
    ∃ C : ℝ, ∃ c : ℕ, ∀ A ≥ (1:ℝ), ∀ N ≥ N₀,
      Assembly V T t N e A B C c ∧ Complete V T t N e A B C c := by
  obtain ⟨C,c,decode⟩ := projected_uniform B hb
  refine ⟨split_printed,Rows.execute_printed hp,C,c,?_⟩
  intro A ha N hn
  have h : Decoder A B C c := by
    intro lib l lF M d v w L g t G δ hd hv hvw hl hA he hδ c₂ hf r h W
    exact decode (A:=A+1) (by linarith) hd hv hvw hl (by linarith) he hδ c₂ hf
  have q : Safe A B C c := dispatch (plan h)
  have hA := zero_lt_one.trans_le ha
  exact ⟨assemble hp hT.rows52 hn hA q,complete hp hT.rows52 hn hA q⟩

end FourierSchur.RowExtension.Integrated

end
end

-- Small Uniform Chronology Skip Rate
section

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

theorem rate_exists : ∃ A : ℝ, 0<A ∧ ∃ s : ℕ, RawRate A s := by
  obtain ⟨A,hA,s,h⟩ := lemma_A_7.2.2.2.2
  exact ⟨A,hA,s,fun k ε hk he hu => (h k ε hk he hu).2.1⟩

theorem length_price (n : ℕ) : 2*(12*skipFee (bits n)+1) ≤ (n+2)*rowCost n := by
  change 2*(12*(2+(exactCost (bits n)+1)*1)+1) ≤
    (n+2)*(100000*(n+1)*(bits n+1)^3)
  unfold exactCost
  ring_nf
  omega

theorem common_price (hA : 0<A) (hr : RawRate A s) (hk : 2≤k) (h : k≤n)
    (hd : 0<δ) (hu : δ≤1/10) :
    ((generatedQFT (request k (capExponent n δ))).length:ℝ) ≤
      A*3^s*(n:ℝ)^3*Real.log (n/δ)^(s+3) := by
  obtain ⟨he,hb,ht⟩ := SmallCapacity.adjusted (hk.trans h) hd hu
  have hg := hr k _ hk he (by linarith)
  have hv := (Krovi.logarithm hk he hb).1
  have hp := (Krovi.logarithm (hk.trans h) hd hu).1
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (k:ℝ) ≤ n := by exact_mod_cast h
  have hq : Real.sqrt k ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h₀ : 0 ≤ Real.log (k/(δ/((n:ℝ)+1))) := by linarith
  have hl := Real.log_le_log (show 0<(k:ℝ)/(δ/(n+1)) by positivity)
    (div_le_div_of_nonneg_right hs he.le)
  have hx := hl.trans ht
  refine hg.trans ?_
  calc
    _ ≤ A*(n:ℝ)^2*n*(3*Real.log (n/δ))^s := by gcongr
    _ = A*3^s*(n:ℝ)^3*Real.log (n/δ)^s := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp (Nat.le_add_right _ _)) (by positivity)

theorem sector_price (hA : 0<A) (hr : RawRate A s) (hk : 2≤k) (h : k≤n)
    (hd : 0<δ) (hu : δ≤1/10) :
    ((sectorGate hk h (capExponent n δ)).length:ℝ) ≤
      (29*A*3^s+30*SmallConvert.K)*(n:ℝ)^3*Real.log (n/δ)^(s+3) := by
  have hn := hk.trans h
  have h₁ := common_price hA hr hk h hd hu
  have h₂ := conversion hn hd hu
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr (length_price n)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (sectorGate_fee hk h (capExponent n δ)).2
  push_cast at ht h₂ h₃
  have hp := (Krovi.logarithm hn hd hu).1
  have hv : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hg := K_pos
  have he : SmallConvert.K*(n:ℝ)^2*Real.log (n/δ)^3 ≤
      SmallConvert.K*(n:ℝ)^3*Real.log (n/δ)^(s+3) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : (1:ℝ)≤n)
      (by decide : (2:ℕ)≤3)) hg.le) (pow_le_pow_right₀ hp (Nat.le_add_left _ _))
        (by have : 0≤Real.log (n/δ) := by linarith
            positivity) (by positivity)
  linarith only [ht,h₁,h₂,h₃,he]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Estimate
section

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

theorem baseConstant_pos (ha : 0<A) (s : ℕ) : 0<baseConstant A s := by
  have := K_pos
  unfold baseConstant
  positivity

theorem real_rows {U : ℕ → Circuit N} (r : ℕ) (h : ∀ j, ((U j).length:ℝ) ≤ G) :
    ((rowRange U r).length:ℝ) ≤ r*G := by
  induction r with
  | zero => simp [rowRange]
  | succ r ih =>
    rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      Nat.cast_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (h r)

theorem row_price (hA : 0<A) (hr : RawRate A s) (hd : 0<δ) (hu : δ≤1/10)
    (hq : q.unpair.2=capExponent (degree q) δ) (j : ℕ) :
    ((capRows q j).length:ℝ) ≤
      baseConstant A s*(degree q:ℝ)^3*Real.log (degree q/δ)^(s+3) := by
  have hk : 2 ≤ level q j+1 := Nat.succ_le_succ (level_pos q j)
  have ht := sector_price hA hr hk (level_lt q j) hd hu
  rw [← hq] at ht
  exact ht

theorem rawLength (hA : 0<A) (hr : RawRate A s) (hd : 0<δ) (hu : δ≤1/10)
    (hn : 2≤q.unpair.1) (he : q.unpair.2=capExponent q.unpair.1 δ) :
    ((rawCapacity q).length:ℝ) ≤
      baseConstant A s*(q.unpair.1:ℝ)^4*Real.log (q.unpair.1/δ)^(s+3) := by
  have hq := (capDecoded q).2.2 hn
  have hv : (capRequest q).unpair.2 = capExponent (degree (capRequest q)) δ := by
    rw [hq.1,(capDecoded q).2.1,he]
  have hl := real_rows (U:=capRows (capRequest q)) (rawCount q) (row_price hA hr hd hu hv)
  refine hl.trans ?_
  rw [hq.1]
  have hm : (rawCount q:ℝ) ≤ q.unpair.1 := by exact_mod_cast (Nat.sub_le _ 1)
  have hp := (Krovi.logarithm hn hd hu).1
  have hx := baseConstant_pos hA s
  have hg : 0≤Real.log (q.unpair.1/δ) := by linarith
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)

theorem rawBudget (hd : 0<δ) (he : q.unpair.2=capExponent q.unpair.1 δ) :
    (rawCount q:ℝ)*((2:ℝ)^q.unpair.2)⁻¹ ≤ δ := by
  have hm : (rawCount q:ℝ) ≤ (q.unpair.1:ℝ)+1 := by
    have : (rawCount q:ℝ) ≤ q.unpair.1 := by exact_mod_cast (Nat.sub_le _ 1)
    linarith
  rw [he]
  have he' : 0<δ/((q.unpair.1:ℝ)+1) := by positivity
  refine (mul_le_mul hm (SmallQFT.digits_ok he') (by positivity) (by positivity)).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Task
section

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
    PacketBoth hn C G δ := by
  refine ⟨hg,?_⟩
  rintro cut _ _ ⟨x,_,rfl,rfl⟩ hx
  have he := (h ⟨x,hx⟩).trans ht
  refine ⟨he,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

theorem PacketBoth.task (h : PacketBoth hn C G δ) (cut : Pairs n → Prop) :
    (GateBounds.fourierTask YoungForm.young (FourierCode.code n) cut).both G δ := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨a,C,h.1,?_⟩
  intro x y hv hx
  have he := h.2 cut x y hv hx
  rw [ReachPad_add] at he
  exact he

theorem PacketBoth.mono {G' δ' : ℝ} (h : PacketBoth hn C G δ) (hg : G ≤ G') (hd : δ ≤ δ') :
    PacketBoth hn C G' δ' := by
  refine ⟨h.1.trans hg,?_⟩
  intro cut x y hxy hx
  obtain ⟨hu,hv⟩ := h.2 cut x y hxy hx
  exact ⟨hu.trans hd,hv.trans hd⟩

theorem raw_packet (hA : 0<A) (hr : RawRate A s) (hd : 0<δ) (hu : δ≤1/10)
    (hn : 2≤q.unpair.1) (he : q.unpair.2=capExponent q.unpair.1 δ) :
    PacketBoth (rawFit q) (rawCapacity q)
      (baseConstant A s*(q.unpair.1:ℝ)^4*Real.log (q.unpair.1/δ)^(s+3)) δ :=
  both_of_packet (rawCapacity_action q) (rawBudget hd he) (rawLength hA hr hd hu hn he)

theorem raw_tiny (h : q.unpair.1<2) :
    PacketBoth (rawFit q) (rawCapacity q) 0 0 := by
  apply both_of_packet (rawCapacity_action q)
  · have he : rawCount q = 0 := by unfold rawCount; omega
    rw [he,Nat.cast_zero,zero_mul]
  · have he : rawCount q = 0 := by unfold rawCount; omega
    simp [rawCapacity,he,rowRange]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Direct
section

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
    (baseCall n δ).unpair.1=n ∧ (baseCall n δ).unpair.2=capExponent n δ := by
  simp [baseCall]

theorem pairFit (n D : ℕ) : W n ≤ rawWidth (Nat.pair n D) := by
  have h := rawFit (Nat.pair n D)
  have he : (Nat.pair n D).unpair.1 = n := by simp
  exact (congrArg W he).symm.trans_le h

theorem baseFit (n : ℕ) (δ : ℝ) : W n ≤ rawWidth (baseCall n δ) := pairFit n _

theorem PacketBoth.retarget (e : m=n) (hm : W m ≤ N) (h : PacketBoth hn C G δ) :
    PacketBoth hm C G δ := by subst m; exact h

theorem coherent_tiny (h : n<2) (D : ℕ) :
    PacketBoth (pairFit n D) (rawCapacity (Nat.pair n D)) 0 0 :=
  PacketBoth.retarget (by simp : n = (Nat.pair n D).unpair.1) _
    (raw_tiny (q:=Nat.pair n D) (by simpa using h))

theorem coherent_estimate (hA : 0<A) (hr : RawRate A s)
    (hn : 2≤n) (hd : 0<δ) (hu : δ≤1/10) :
    PacketBoth (baseFit n δ) (rawCapacity (baseCall n δ))
      (baseConstant A s*(n:ℝ)^4*Real.log (n/δ)^(s+3)) δ := by
  obtain ⟨hf,hg⟩ := baseCall_decode n δ
  have hv := raw_packet (q:=baseCall n δ) hA hr hd hu (by rw [hf]; exact hn)
    (hg.trans (congrArg (fun k => capExponent k δ) hf.symm))
  have hp := PacketBoth.retarget hf.symm (baseFit n δ) hv
  have he : baseConstant A s*((baseCall n δ).unpair.1:ℝ)^4*Real.log ((baseCall n δ).unpair.1/δ)^(s+3)
      = baseConstant A s*(n:ℝ)^4*Real.log (n/δ)^(s+3) :=
    congrArg (fun k : ℕ => baseConstant A s*(k:ℝ)^4*Real.log (k/δ)^(s+3)) hf
  exact hp.mono he.le le_rfl

def CapacityPrinted : Prop :=
  Fast (fun z : ℕ × ℕ => Nat.pair z.1 z.2) ∧ Fast rawWidth ∧
  Uniform parameters rawWidth rawCapacity ∧
  Uniform parameters rawWidth (fun q => dagger (rawCapacity q))

theorem capacityPrinted : CapacityPrinted :=
  ⟨TMPair.pair,rawWidth_fast,rawCapacity_print,TMAdjoint.uniform_dagger rawCapacity_print⟩

theorem coherent_direct :
    CapacityPrinted ∧
    (∀ n D : ℕ, n<2 → PacketBoth (pairFit n D) (rawCapacity (Nat.pair n D)) 0 0) ∧
    ∃ C : ℝ, 0<C ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2≤n → 0<δ → δ≤1/10 →
      PacketBoth (baseFit n δ) (rawCapacity (baseCall n δ))
        (C*(n:ℝ)^4*Real.log (n/δ)^d) δ := by
  obtain ⟨A,hA,s,hr⟩ := rate_exists
  exact ⟨capacityPrinted,fun _ D h => coherent_tiny h D,baseConstant A s,baseConstant_pos hA s,
    s+3,fun _ _ hn hd hu => coherent_estimate hA hr hn hd hu⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Skip Scale
section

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
      BaseAt m (error A L) (m*L^c) (Real.exp (-(A*L))) := by
  obtain ⟨_,ht,C,hC,s,h⟩ := coherent_direct
  obtain ⟨c₀,hc,hb⟩ := SmallCapacity.absorb s r hC ha
  refine ⟨c₀,hc,?_⟩
  intro c he m L hl h₁ h₂
  by_cases hm : 2≤m
  · obtain ⟨hd,hu,hh⟩ := error_le ha hl
    exact (h m _ hm hd hu).mono (hb c he m L hm hl h₁ h₂) hh
  · have hp : 0<L := by linarith
    exact (ht m (capExponent m (error A L)) (by omega)).mono (by positivity) (by positivity)

theorem coherent_leaf (ha : 0<A) :
    ∃ b : ℕ, ∀ (N : ℕ) (L : ℝ), 1≤N → 2≤L → (N:ℝ)≤L^20 →
      BaseAt N (error (A+80) (20*L)) (N*(20*L)^b) (Real.exp (-(A*L))/80) := by
  obtain ⟨c,_,h⟩ := coherent_base 20 (show 0<A+80 by linarith)
  obtain ⟨b,hb⟩ := exists_nat_ge c
  refine ⟨b,?_⟩
  intro N L hn hl hs
  have h₁ : (N:ℝ) ≤ (20*L)^20 := hs.trans (by gcongr;linarith)
  have h₂ := h b hb N (20*L) (by linarith) (SmallCapacity.area hn hl hs).1 h₁
  rw [Real.rpow_natCast] at h₂
  exact PacketBoth.mono h₂ le_rfl (SmallCapacity.allowance ha hl)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reciprocal
section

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
    SmallQFT.accuracy (reciprocal t) = SmallValid.bits t := by
  simp [SmallQFT.accuracy,reciprocal,SmallValid.bits]

theorem recip_quotient (n t : ℕ) :
    reciprocal t / ((n:ℝ)+1) = reciprocal (denom n t) := by
  simp [reciprocal,denom,div_eq_mul_inv,mul_comm]

theorem recip_call (ht : 0<t) :
    baseCall n (reciprocal t)=Nat.pair n (SmallValid.bits (denom n t)) := by
  unfold baseCall capExponent
  rw [recip_quotient,recip_accuracy (by unfold denom; positivity)]

def directRequest (q : ℕ) := request q.unpair.1 (SmallValid.bits q.unpair.2)

def coherentRequest (q : ℕ) :=
  Nat.pair q.unpair.1 (SmallValid.bits (denom q.unpair.1 q.unpair.2))

theorem directRequest_fast : Fast directRequest :=
  fast_two (f:=request) request_fast TMPair.unpair.fst (small_index.binary.comp TMPair.unpair.snd)

theorem coherentRequest_fast : Fast coherentRequest :=
  fast_two (f:=Nat.pair) TMPair.pair TMPair.unpair.fst
    (small_index.binary.comp (nprod (nplus TMPair.unpair.fst (fast_const 1)) TMPair.unpair.snd))

theorem coherentRequest_eq (n : ℕ) (ht : 0<t) :
    coherentRequest (Nat.pair n t) = baseCall n (reciprocal t) := by
  rw [recip_call ht]
  simp [coherentRequest]

theorem directRequest_eq (n : ℕ) (ht : 0<t) :
    directRequest (Nat.pair n t) = request n (SmallQFT.accuracy (reciprocal t)) := by
  rw [recip_accuracy ht]
  simp [directRequest]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reciprocal A7
section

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

theorem directQFT_print : Uniform parameters directWidth directQFT :=
  uniform_reindex generatedQFT_forward directRequest_fast

theorem reciprocal_bounds (ht : 2≤t) : 0<reciprocal t ∧ reciprocal t ≤ 1/2 := by
  unfold reciprocal
  have hu : (2:ℝ)≤t := by exact_mod_cast ht
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hu⟩

theorem recip_log (n : ℕ) (ht : 0<t) :
    Real.log (n/reciprocal t) = Real.log ((n:ℝ)*t) := by
  simp [reciprocal]

theorem lemma_A_7_reciprocal :
    Fast directWidth ∧ Uniform parameters directWidth directQFT ∧
    Uniform parameters directWidth (fun q => dagger (directQFT q)) ∧
    ∃ K : ℝ, 0<K ∧ ∃ d : ℕ, ∀ n t : ℕ, 2≤n → 2≤t →
      let q := Nat.pair n t
      (directWidth q:ℝ) ≤ K * ((n:ℝ)*Real.log n + Real.log ((n:ℝ)*t)^d) ∧
      ((directQFT q).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log ((n:ℝ)*t)^d ∧
      ((dagger (directQFT q)).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log ((n:ℝ)*t)^d ∧
      SmallQFT.Action n (directWidth q) (directQFT q) (1/(t:ℝ)) := by
  obtain ⟨_,_,_,_,K,hK,d,h⟩ := lemma_A_7
  refine ⟨work_fast.comp directRequest_fast,directQFT_print,
    TMAdjoint.uniform_dagger directQFT_print,K,hK,d,?_⟩
  intro n t hn ht
  obtain ⟨hd,hu⟩ := reciprocal_bounds ht
  have he := h n _ hn hd hu
  dsimp only at he ⊢
  rw [← directRequest_eq n (by omega : 0<t),recip_log n (by omega : 0<t)] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Reciprocal Input
section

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
theorem parse_call (x : Instance) : callParse (callKey x) = x := by simp [callParse,callKey]

theorem uniform_instance {w : ℕ → ℕ} {C : ∀ k, Circuit (w k)}
    (h : Uniform parameters w C) {f : Instance → ℕ}
    (hf : Fast (fun z => f (callParse z))) :
    Uniform params (fun x => w (f x)) (fun x => C (f x)) := by
  have he := uniform_pullback (uniform_reindex h hf) callKey params id
    EffectiveLibraryScan.poly_id (fun _ _ => rfl)
  have ha : (fun x => f (callParse (callKey x))) = f := by simp only [parse_call]
  exact (congrArg (fun d : Instance → ℕ =>
    Uniform params (fun x => w (d x)) (fun x => C (d x))) ha).mp he

theorem power_fast (hf : Fast f) (b : ℕ) : Fast (fun q => (f q)^b) := by
  induction b with
  | zero => simpa only [pow_zero] using (fast_const (α:=ℕ) (1:ℕ))
  | succ b ih => simpa only [pow_succ] using (nprod ih hf)

def denominator (x : Instance) := 2 * x.1 * x.2.2
def baseKey (b : ℕ) (x : Instance) := coherentRequest (Nat.pair x.2.1 (denominator x ^ b))

theorem denominator_fast : Fast (fun q => denominator (callParse q)) :=
  nprod (nprod (fast_const 2) TMPair.unpair.fst) (TMPair.unpair.snd.comp TMPair.unpair.snd)

theorem baseKey_fast (b : ℕ) : Fast (fun z => baseKey b (callParse z)) :=
  coherentRequest_fast.comp (fast_two (f:=Nat.pair) TMPair.pair
    (TMPair.unpair.fst.comp TMPair.unpair.snd) (power_fast denominator_fast b))

def nodeWidth (b : ℕ) (x : Instance) := rawWidth (baseKey b x)
def nodeQFT (b : ℕ) (x : Instance) : Circuit (nodeWidth b x) := rawCapacity (baseKey b x)

theorem nodeQFT_print (b : ℕ) : Uniform params (nodeWidth b) (nodeQFT b) :=
  uniform_instance rawCapacity_print (f:=baseKey b) (baseKey_fast b)

theorem nodeFit (b : ℕ) (x : Instance) : W x.2.1 ≤ nodeWidth b x := by
  have h := rawFit (baseKey b x)
  have he : (baseKey b x).unpair.1 = x.2.1 := by simp [baseKey,coherentRequest]
  exact (congrArg W he).symm.trans_le h

end FourierSchur.SmallUniform

end
end
