import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Arithmetic.ConditionalProbabilities

-- Main Space Print Draw
section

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

theorem positioned_printed (h : Printed A) : Printed (positioned A) :=
  leave_printed TMPair.unpair.snd (InteractionLayerNext.Rows.printed_signed
    h TMPair.unpair.fst (fast_const false))

def shift (q : ℕ) (a : Address) : Address := (a.1,a.2.1,q+a.2.2)
def invert (a : Address) : Address := (a.1,!a.2.1,a.2.2)
def backward (l : List Address) := l.reverse.map invert
def issue (q : ℕ) (a : Address) : Address :=
  (Nat.pair a.1 (q+a.2.2),a.2.1,0)
def cells (A : Machine) (N q : ℕ) (l : List Address) :=
  block (data (positioned A)) N (l.map (issue q))

def size (A : Machine) (a : Address) := a.2.2+(A a.1).1

theorem issue_size (A : Machine) (a : Address) (q : ℕ) :
    widths (positioned A) (issue q a).1 = q+size A a := by
  simp only [widths,positioned,issue,Nat.unpair_pair,leave,size,Nat.add_assoc]

theorem nested {n m a b : ℕ} (e : Layout N n a) (f : Layout n m b)
    (c : Circuit m) : run (place e (place f c)) = run (place (nest e f) c) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (split e).injective
  apply PiLp.ext
  intro t
  rw [place_run,run_place,run_place,nested_action]

theorem run_same {n a b : ℕ} (e : Layout N n a) (f : Layout N n b)
    (h : ∀ i, (e (.inl i)).val = (f (.inl i)).val) (c : Circuit n) :
    run (place e c) = run (place f c) := by
  rw [run_place,run_place]
  exact extend_eq_of_active (fun i => Fin.ext (h i)) _

theorem issue_head (A : Machine) (i q : ℕ) {a : ℕ}
    (e : Layout N (A i).1 a) (h : q + (A i).1 ≤ N)
    (ho : ∀ j, (e (.inl j)).val = q + j.val) :
    run (cells A N q [(i,false,0)]) = run (place e (A i).2) := by
  change run (lineGate (data (positioned A)) N (issue q (i,false,0)) ++ []) = _
  rw [List.append_nil]
  have hs : widths (positioned A) (issue q (i,false,0)).1 ≤ N := by
    rw [issue_size]
    simpa only [size,Nat.zero_add] using h
  rw [lineGate,dif_pos hs]
  have seq : run (widen hs (gates (data (positioned A)) (issue q (i,false,0)))) =
      run (widen h (SchurControl.carry q (A i).2)) := by
    have e' : positioned A (issue q (i,false,0)).1 = leave q (A i) := by
      simp only [positioned,issue,Nat.add_zero,Nat.unpair_pair]
    have congr {x y : Box} (e : x = y) (hx : x.1 ≤ N) (hy : y.1 ≤ N) :
        run (widen hx x.2) = run (widen hy y.2) := by cases e; rfl
    exact congr e' hs h
  rw [seq,widen,SchurControl.carry,nested]
  apply run_same
  exact fun j => (ho j).symm

structure Draws (A : Machine) (l : List Address) (u : Box) : Prop where
  fits : ∀ a ∈ l, size A a ≤ u.1
  full : ∃ a ∈ l, size A a = u.1
  length : u.2.length = (l.map (fun a => (A a.1).2.length)).sum
  run_eq : ∀ {N b : ℕ} (q : ℕ) (e : Layout N u.1 b), q+u.1 ≤ N →
    (∀ i, (e (.inl i)).val = q+i.val) → run (cells A N q l) = run (place e u.2)

theorem draw (A : Machine) (i : ℕ) : Draws A [(i,false,0)] (A i) := by
  refine ⟨?_,⟨_,List.mem_cons_self,?_⟩,by simp,fun q e h ho => issue_head A i q e h ho⟩
  · simp [size]
  · exact Nat.zero_add _

namespace Draws
theorem thenDo (hl : Draws A l u) (hr : Draws A r v) :
    Draws A (l++r) (chain u v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact (hl.fits a h).trans (le_max_left ..)
    · exact (hr.fits a h).trans (le_max_right ..)
  · obtain ⟨a,ha,ea⟩ := hl.full
    obtain ⟨b,hb,eb⟩ := hr.full
    by_cases h : v.1 ≤ u.1
    · exact ⟨a,List.mem_append_left _ ha,ea.trans (max_eq_left h).symm⟩
    · exact ⟨b,List.mem_append_right _ hb,eb.trans (max_eq_right (le_of_not_ge h)).symm⟩
  · rw [InteractionLayerNext.chain_length,hl.length,hr.length,List.map_append,List.sum_append]
  · intro N b q e h ho
    have h₁ := hl.run_eq q (nest e (widenLayout (le_max_left u.1 v.1)))
      ((Nat.add_le_add_left (le_max_left ..) q).trans h)
      (fun i => ho (widenLayout (le_max_left u.1 v.1) (.inl i)))
    have h₂ := hr.run_eq q (nest e (widenLayout (le_max_right u.1 v.1)))
      ((Nat.add_le_add_left (le_max_right ..) q).trans h)
      (fun i => ho (widenLayout (le_max_right u.1 v.1) (.inl i)))
    rw [← nested] at h₁ h₂
    have e₁ : cells A N q (l++r) = cells A N q l ++ cells A N q r := by
      simp only [cells,RowCircuitGenerator.block,List.map_append,List.flatMap_append]
    have e₂ : place e (chain u v).2 =
        place e (widen (le_max_left _ _) u.2) ++ place e (widen (le_max_right _ _) v.2) :=
      List.map_append
    apply LinearIsometryEquiv.ext
    intro x
    rw [e₁,e₂,run_append,run_append,h₁,h₂]
    rfl

theorem carried (hl : Draws A l u) (p : ℕ) :
    Draws A (l.map (shift p)) (leave p u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simpa only [size,shift,leave,Nat.add_assoc] using Nat.add_le_add_left (hl.fits b hb) p
  · obtain ⟨a,ha,e⟩ := hl.full
    refine ⟨_,List.mem_map_of_mem ha,?_⟩
    simpa only [size,shift,leave,Nat.add_assoc] using congrArg (p+·) e
  · simp only [RecursiveCompiler.leave_length,hl.length,List.map_map,Function.comp_def,shift]
  · intro N b q e h ho
    have ht : cells A N q (l.map (shift p)) = cells A N (q+p) l := by
      rw [cells,cells,List.map_map]
      have ee : issue q ∘ shift p = issue (q+p) := by
        funext a
        simp only [Function.comp_apply,issue,shift,Nat.add_assoc]
      rw [ee]
    have h₁ := hl.run_eq (q+p) (nest e (GridFlagAux.turn (flat p u.1)))
      (by rw [Nat.add_assoc]; exact h) (fun i => by
        exact (ho (GridFlagAux.turn (flat p u.1) (.inl i))).trans
          (Nat.add_assoc q p i.val).symm)
    rw [ht,h₁,← nested]
    rfl

end Draws
end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Execution
section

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

theorem flip_flip (x : Cell) : flip (flip x) = x := by simp [flip]
theorem turn_turn (xs : List Cell) : turn (turn xs) = xs := by
  simp [turn,List.map_reverse,Function.comp_def,flip_flip]
theorem turn_append (xs ys : List Cell) : turn (xs ++ ys) = turn ys ++ turn xs := by
  simp [turn]

def showOne (f : Payload → List ℕ) (x : Cell) :=
  if x.1 then (f x.2).reverse else f x.2

def showAll (f : Payload → List ℕ) (xs : List Cell) := xs.flatMap (showOne f)
variable {f : Payload → List ℕ}

theorem show_single (f : Payload → List ℕ) (x : Cell) : showAll f [x] = showOne f x := by
  simp [showAll]

theorem show_append (f : Payload → List ℕ) (xs ys : List Cell) :
    showAll f (xs ++ ys) = showAll f xs ++ showAll f ys :=
  List.flatMap_append

theorem show_turn (f : Payload → List ℕ) (xs : List Cell) :
    showAll f (turn xs) = (showAll f xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,turn_append,show_append,show_append,ih,List.reverse_append]
    congr 1
    obtain ⟨b,x⟩ := x
    cases b <;> simp [turn,showAll,showOne,flip]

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
    showAll f (packet p) = triple (f p) := by
  simp [showAll,packet,triple,showOne,List.append_assoc]

def Valid (L m W : ℕ) (q : Site) : Prop :=
  (∃ s v, q = .extend 0 s v) ∨ q.Valid L m W

theorem valid_trace {s v : ℕ} (h : ∀ q ∈ sites L m d s v, q.Valid L m W) :
    ∀ z ∈ trace L m d s v, Valid L m W z.1 := by
  have aux {u w : ℕ} (hh : ∀ q ∈ convertPair u w, q.Valid L m W) :
      ∀ z ∈ pair u w, Valid L m W z.1 := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact .inr (hh q hq)
  induction d generalizing s v with
  | zero => simp [trace]
  | succ d ih =>
    rw [sites] at h
    rw [trace]
    split
    next hs =>
      rw [if_pos hs] at h
      simp only [List.mem_singleton,forall_eq]
      exact .inr (h _ List.mem_cons_self)
    next hs =>
      rw [if_neg hs] at h
      dsimp only at h ⊢
      simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h ⊢
      obtain ⟨⟨⟨a,b⟩,e⟩,c,g⟩ := h
      exact ⟨⟨.inl ⟨_,_,rfl⟩,⟨⟨⟨ih a,aux b⟩,.inr e⟩,ih c,aux g⟩⟩,.inr e⟩

theorem valid_stream (hu : usable L m W) : ∀ z ∈ stream L m W, Valid L m W z.1 := by
  obtain ⟨hL,hw,hw',hm⟩ := (usable_iff ..).mp hu
  have h := (RecursionNode.schedule (by omega : 4 ≤ L) hw hw' hm).1
  rw [stream,if_pos hu]
  unfold program at h
  split
  next hs =>
    rw [if_pos hs] at h
    simp only [List.mem_singleton,forall_eq]
    exact .inr (h _ List.mem_cons_self)
  next hs =>
    rw [if_neg hs] at h
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h ⊢
    exact ⟨valid_trace h.1,.inr h.2⟩

open TransformReduction (tokenOf token_decode ticket_form)
open RowHalvingPaid (emit)
open RowEncoding.Driver (both_halves)

theorem tokens_exact (hu : usable L m W) (A : ℕ) {x : Item}
    (hx : x ∈ codebook L m W A true) :
    ∀ z ∈ x.2.vals, tokenOf L (decode z) = z := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have hb : a ∈ stream L m W := by simpa [RowEncoding.Driver.direction] using ha
  have hL : 2 ≤ L := by have := (usable_iff ..).mp hu; omega
  have h := valid_stream hu a hb
  obtain ⟨q,b⟩ := a
  change Valid L m W q at h
  intro z hz
  change z ∈ keys L m A b q at hz
  rcases h with ⟨s,v,rfl⟩|hv
  · simp [keys] at hz
  have hh : z ∈ RecursionNodePrint.tickets L m (A+4) q := by
    cases q with
    | extend u s v =>
      by_cases h : u = 0
      · simp [keys,h] at hz
      rw [← both_halves _ _ _ _ _ _ (by omega : 0 < u)]
      exact List.mem_append.mpr (by cases b; exact .inl hz; exact .inr hz)
    | _ => exact hz
  exact token_decode hL (ticket_form hL hv hh) (RowCircuitGenerator.fraction hL hv hh).1

def localCall (f : Payload → List ℕ) (L A : ℕ) (a : RowHalvingScale.Call) :=
  f (leaf (tokenOf L a,A+4))
def subCall (f : Payload → List ℕ) (m W A u v : ℕ) := f (request (min m u) (min W v) (A+7))

theorem show_keys (f : Payload → List ℕ) (A : ℕ) {xs : List Token}
    (h : ∀ z ∈ xs, tokenOf L (decode z) = z) :
    showAll f (xs.map (address A)) = (xs.map decode).flatMap (emit (localCall f L A)) := by
  simp only [showAll,List.flatMap_map]
  apply List.flatMap_congr
  intro z hz
  change (if z.1.2.2.2 then (f (leaf (z,A+4))).reverse else f (leaf (z,A+4))) = _
  simp only [emit,localCall,h z hz]
  rfl

theorem show_item (f : Payload → List ℕ) (hu : usable L m W) {x : Item}
    (hx : x ∈ codebook L m W A true) :
    showAll f (expandItem L m W A x) =
      (RowEncoding.Driver.readKey L m W (localCall f L A) (subCall f m W A) x).reverse := by
  rw [expandItem,show_turn]
  have h := tokens_exact hu A hx
  obtain ⟨⟨q,b⟩,⟨ks⟩⟩ := x
  change ∀ z ∈ ks, _ at h
  congr 1
  cases q with
  | small | leaf => rfl
  | extend u s v =>
    by_cases ht : u = 0
    · simp [unfoldSite,RowEncoding.Driver.readKey,RowEncoding.Driver.script,ht,showAll]
    cases b <;>
      simp [unfoldSite,RowEncoding.Driver.readKey,RowEncoding.Driver.script,ht,show_append,
        show_turn,show_packet,show_keys f A h,RowEncoding.promote,child,subCall]
  | perm r v inv =>
    have ht := show_keys f A (L:=L) (xs:=ks.take (ks.length-2))
      (fun z hz => h z (List.mem_of_mem_take hz))
    have hd := show_keys f A (L:=L) (xs:=ks.drop (ks.length-2))
      (fun z hz => h z (List.mem_of_mem_drop hz))
    cases inv <;> simp only [unfoldSite,RowEncoding.Driver.readKey,RowEncoding.Driver.script,
      Bool.false_eq_true,if_false,if_true,show_append,show_turn,show_packet,ht,hd,
      List.length_map,← List.map_take,← List.map_drop,RowEncoding.promote,child,subCall,
      ← min_assoc,min_self]

theorem show_body (f : Payload → List ℕ) (hu : usable L m W) (A : ℕ) :
    showAll f (body L m W A) =
      RowEncoding.forward L m W A (localCall f L A) (subCall f m W A) := by
  rw [showAll,body,List.flatMap_assoc]
  have h := RowEncoding.Driver.execution_eq hu A (localCall f L A) (subCall f m W A) true
  unfold RowEncoding.Driver.replay at h
  rw [RowEncoding.Driver.two_ways _ hu] at h
  refine Eq.trans ?_ h
  exact List.flatMap_congr (fun x hx => show_item f hu hx)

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
    Fast (fun a => Rows.mk (turn (xs a))) := by
  have i := fast_id (α:=α × Cell)
  have hh : Fast (fun z : α × Cell => flip z.2) :=
    i.snd.fst.not.pair i.snd.snd
  exact (fast_map hh).comp (fast_id.pair (TMWord.fast_reverse.comp h))

theorem prefix_fast {xs : α → List Token} (h : Fast (fun a => Rows.mk (xs a))) :
    Fast (fun a => Rows.mk ((xs a).take ((xs a).length-2))) := by
  have cut (l : List Token) (n : ℕ) :
      l.take (l.length - n) = (l.reverse.drop n).reverse := by
    induction l using List.reverseRecOn generalizing n with
    | nil => simp
    | append_singleton ys y ih =>
      cases n
      · simp
      · simp [List.take_append,ih]
  simp only [cut]
  exact TMWord.fast_reverse.comp (fast_drop.comp
    ((TMWord.fast_reverse.comp h).pair (fast_const [false,false])))

theorem suffix_fast {xs : α → List Token} (h : Fast (fun a => Rows.mk (xs a))) :
    Fast (fun a => Rows.mk ((xs a).drop ((xs a).length-2))) := by
  have hh : Small (fun a => (xs a).length) :=
    writes_length (e:=code) (xs:=xs) h
  have ht := fast_drop.comp (h.pair (hh.sub (Small.const 2)).digits)
  simpa only [List.length_replicate] using ht

theorem addresses_fast {xs : α → List Token} (ha : Fast A)
    (h : Fast (fun a => Rows.mk (xs a))) :
    Fast (fun a => Rows.mk ((xs a).map (address (A a)))) := by
  have k := fast_id (α:=α × Token)
  have hl := (fast_const false).pair ((fast_const (Ix.mk 0)).pair ((fast_const (Ix.mk 0)).pair
    ((fast_const (Ix.mk 0)).pair (k.snd.pair (SmallUniform.nplus (ha.comp k.fst) (fast_const 4))))))
  exact (fast_map (k.snd.fst.snd.snd.snd.pair hl)).comp (fast_id.pair h)

theorem req_fast (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun a => request (m a) (W a) (A a)) :=
  (fast_const true).pair (Fast.pair hm (Fast.pair hw (Fast.pair ha (fast_const (default : Ticket)))))

theorem packet_fast (hm : Small m) (hw : Small W) (ha : Small A)
    {u : α → ℕ} (hu : Fast u) :
    Fast (fun a => Rows.mk (packet (child (m a) (W a) (A a) (u a)))) := by
  have h := req_fast (small_of_cap (least_fast hm.binary hu) hm (fun _ => min_le_left ..))
    (small_of_cap (least_fast hw.binary hu) hw (fun _ => min_le_left ..))
    (ha.add (Small.const 7))
  have ht := single_fast ((fast_const true).pair h)
  exact append_fast ht (append_fast (single_fast ((fast_const false).pair h)) ht)

theorem unfoldSite_fast (hl : Fast L) (hm : Small m) (hw : Small W) (ha : Small A)
    {b : α → Bool} {ks : α → List Token} {q : α → Site}
    (hb : Fast b) (hk : Fast (fun a => Rows.mk (ks a))) (hq : Fast q) :
    Fast (fun a => Rows.mk (unfoldSite (L a) (m a) (W a) (A a) (b a) (ks a) (q a))) := by
  have blank := fast_const (α:=α) (Rows.mk ([] : List Cell))
  refine select_site hq (fun a s =>
    Rows.mk (unfoldSite (L a) (m a) (W a) (A a) (b a) (ks a) s))
    blank (fun _ _ => blank) ?_ ?_
  · intro u s v hu hs hv
    have hz := RowHalvingPrint.width_fast (least_fast hm.binary (nprod hs hv)) hu hv
    have hu' := RowHalvingPrint.delta_fast hl hu
    have hp := packet_fast hm hw ha (nprod (nprod (fast_const 2) hu') hz)
    have hp' : Fast (fun a => Rows.mk (if b a then [] else
        turn (packet (child (m a) (W a) (A a) (boundary (L a) (cap (m a) (s a) (v a)) (u a) (v a)))))) := by
      simp only [apply_ite Rows.mk]
      exact hb.branch blank (turn_fast hp)
    simp only [unfoldSite,apply_ite Rows.mk]
    exact A2TM.choose (nat_eq.comp (hu.pair (fast_const 0))) blank
      (append_fast (addresses_fast ha.binary hk) hp')
  · intro r v inv hr hv hi
    have hz := RowHalvingPrint.width_fast (least_fast hm.binary (nprod hr hv)) hr hv
    have hd := RowHalvingPrint.delta_fast hl hr
    have hx := packet_fast hm hw ha (nprod (nprod (fast_const 3) hd) hz)
    have hy := packet_fast hm hw ha (nprod (nprod (fast_const 2) hd) hz)
    have ht := append_fast (append_fast (append_fast
      (addresses_fast ha.binary (prefix_fast hk)) (turn_fast hx)) hy)
      (addresses_fast ha.binary (suffix_fast hk))
    simp only [unfoldSite,apply_ite Rows.mk]
    exact hi.branch (turn_fast ht) ht

theorem body_fast (hl : Small L) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun a => Rows.mk (body (L a) (m a) (W a) (A a))) := by
  have h := fast_id (α:=α × Item)
  have k := unfoldSite_fast (hl.binary.comp h.fst) (hm.comp h.fst) (hw.comp h.fst)
    (ha.comp h.fst) h.snd.fst.snd (ks:=fun a => a.2.2.vals) h.snd.snd h.snd.fst.fst
  exact (fast_flatMap (turn_fast k)).comp
    (fast_id.pair (RowEncoding.Driver.codebook_fast hl hm hw ha (fast_const true)))

theorem step_fast (hl : Small L) {x : α → Cell} (hx : Fast x) :
    Fast (fun a => Rows.mk (step (L a) (x a))) := by
  have k := hx.snd.snd
  have h : Fast (fun a => Rows.mk (act (L a) (x a).2)) := by
    simp only [act,apply_ite Rows.mk]
    exact hx.snd.fst.branch
      (body_fast hl (Small.of_fast k.fst) (Small.of_fast k.snd.fst) (Small.of_fast k.snd.snd.fst))
      (single_fast ((fast_const false).pair hx.snd))
  simp only [step,apply_ite Rows.mk]
  exact hx.fst.branch (turn_fast h) h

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
    history P L m d s v = history Q L m d s v := by
  have aux {u w : ℕ} (hh : ∀ q ∈ convertPair u w, P q = Q q) :
      flips P u w = flips Q u w := by
    unfold flips
    apply List.flatMap_congr
    intro q hq
    have he := hh q hq
    cases q <;> simp only [traffic,he]
  induction d generalizing s v with
  | zero => rfl
  | succ d ih =>
    rw [sites] at h
    rw [history,history]
    split
    next => rfl
    next hs =>
      rw [if_neg hs] at h
      dsimp only at h ⊢
      simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h
      obtain ⟨⟨⟨a,b⟩,e⟩,c,g⟩ := h
      rw [ih a,aux b,e,ih c,aux g]

theorem congr_forward {F G : ℕ → ℕ → List ℕ}
    (h : ∀ i ∈ fourierChildren L m W, F i.1 i.2 = G i.1 i.2)
    (T : RowHalvingScale.Call → List ℕ) (A : ℕ) :
    RowEncoding.forward L m W A T F = RowEncoding.forward L m W A T G := by
  have aux : ∀ q ∈ program L m W, ports L m W (A+4) T F q = ports L m W (A+4) T G q := by
    intro q hq
    have sub (z v : ℕ) (hz : (z,v) ∈ q.requests L m) : promote W F z = promote W G z := by
      apply h (z,min W z)
      exact List.mem_map.mpr ⟨z,List.mem_map.mpr ⟨(z,v),
        List.mem_flatMap.mpr ⟨q,hq,hz⟩,rfl⟩,rfl⟩
    cases q with
    | small | leaf => rfl
    | extend u s v =>
      rw [ports,ports,sub (boundary L (cap m s v) u v) v (by
        simp [Site.requests,RowRecursionPrice.fourier,cap])]
    | perm r v inv =>
      have e := sub (rect L (cap m r v) r v) v (by
        cases inv <;> simp [Site.requests,RowHalvingScale.fourier,cap])
      have e' := sub (boundary L (cap m r v) r v) v (by
        cases inv <;> simp [Site.requests,RowHalvingScale.fourier,cap])
      simp only [ports,e,e']
  unfold RowEncoding.forward inverseLog
  unfold program at aux
  split
  · rfl
  next hs =>
    rw [if_neg hs] at aux
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at aux
    rw [congr_history aux.1,aux.2]

def runCell (L d : ℕ) (p : Payload) := sweep (step L) d [(false,p)]

theorem step_flip (L : ℕ) (x : Cell) : step L (flip x) = turn (step L x) := by
  obtain ⟨b,x⟩ := x
  cases b <;> simp [step,turn_turn,flip]

theorem advance_turn (L : ℕ) (xs : List Cell) :
    (turn xs).flatMap (step L) = turn (xs.flatMap (step L)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,turn_append,List.flatMap_append,List.flatMap_append,
      turn_append,ih]
    simp only [turn,List.reverse_singleton,List.map_singleton,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,step_flip]

theorem sweep_turn (L d : ℕ) (xs : List Cell) :
    sweep (step L) d (turn xs) = turn (sweep (step L) d xs) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (sweep (step L) d.succ (turn xs)) = _
    simp only [sweep,Function.iterate_succ_apply']
    change (sweep (step L) d (turn xs)).flatMap (step L) = _
    rw [ih,advance_turn]
    rfl

theorem run_leaf (L d : ℕ) (t : Ticket) : runCell L d (leaf t) = [(false,leaf t)] :=
  freeze (by rfl) _

theorem run_request (L d m W A : ℕ) :
    runCell L (d+1) (request m W A) = sweep (step L) d (body L m W A) :=
  first _ _ _

theorem show_sweep (L d : ℕ) (f : Payload → List ℕ) (xs : List Cell) :
    showAll f (sweep (step L) d xs) =
      showAll (fun p => showAll f (runCell L d p)) xs := by
  induction xs with
  | nil => rw [empty]; rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,spread,show_append,show_append,ih]
    congr 1
    rw [show_single]
    obtain ⟨b,x⟩ := x
    cases b
    · rfl
    · change showAll f (sweep (step L) d (turn [(false,x)])) =
        (showAll f (runCell L d x)).reverse
      rw [sweep_turn,show_turn]
      rfl

def value (ts : Ticket → List ℕ) (p : Payload) :=
  if p.1 then [] else ts p.2.2.2.2

theorem read_forward (hu : usable L m W) {xs : List RowEncoding.Driver.Block}
    (hs : Sound L xs) (hsub : inventory L d m W A ⊆ xs) (ts : Ticket → List ℕ) :
    showAll (value ts) (runCell L d (request m W A)) = readTree L ts xs d m W A true := by
  induction d generalizing m W A with
  | zero => simp [readTree,runCell,sweep,showAll,showOne,value,request]
  | succ d ih =>
    rw [inventory_next hu] at hsub
    have hh : block L m W A ∈ xs := hsub (List.mem_append.mpr (.inl List.mem_cons_self))
    rw [run_request,show_sweep,show_body _ hu,RowEncoding.Driver.descend hs hh hu]
    let f := fun p => showAll (value ts) (runCell L d p)
    have e : localCall f L A = fun a => ts (TransformReduction.tokenOf L a,A+4) := by
      funext a
      simp only [localCall,f,run_leaf,show_single]
      rfl
    dsimp only
    rw [e]
    apply congr_forward
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := child_usable hu hi
    rw [subCall,min_eq_right h₂.le,min_eq_right h₃]
    exact ih h₁ (fun _ hz => hsub (List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨i,hi,hz⟩))))

def oriented (b : Bool) (xs : List Cell) := if b then xs else turn xs

theorem read (hu : usable L m W) {xs : List RowEncoding.Driver.Block}
    (hs : Sound L xs) (hsub : inventory L d m W A ⊆ xs) (ts : Ticket → List ℕ) (b : Bool) :
    showAll (value ts) (oriented b (runCell L d (request m W A))) =
      readTree L ts xs d m W A b := by
  cases b
  · rw [oriented,if_neg (by decide),show_turn,read_forward hu hs hsub]
    cases d with
    | zero => rfl
    | succ d =>
      rw [inventory_next hu] at hsub
      have hh : block L m W A ∈ xs := hsub (List.mem_append.mpr (.inl List.mem_cons_self))
      rw [RowEncoding.Driver.descend hs hh hu,RowEncoding.Driver.descend hs hh hu]
      rfl
  · exact read_forward hu hs hsub ts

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

theorem price_sum (xs : List Cell) : (showAll price xs).sum = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,show_append,List.sum_append,ih,mass_append,show_single]
    obtain ⟨b,p⟩ := x
    cases b <;> simp [showOne,price,mass_single,size_pair,size_bool]

def amount (L d : ℕ) (p : Payload) := showAll price (runCell L d p)
def keyMass (L m W A : ℕ) :=
  ((tape L m W A).flatMap (localCall price L A)).sum

theorem cast_total (xs : List ℕ) :
    (xs.sum:ℝ) = (xs.map fun z : ℕ => (z:ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons,Nat.cast_add,List.map_cons,ih]

theorem split_sum (hu : usable L m W) (d A : ℕ) :
    mass (runCell L (d+1) (request m W A)) = keyMass L m W A +
      ((fourierChildren L m W).map
        (fun i => mass (runCell L d (request i.1 i.2 (A+7))))).sum := by
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
  rw [← price_sum,run_request,show_sweep,show_body _ hu]
  have eh : localCall (amount L d) L A = localCall price L A := by
    funext a
    simp [localCall,amount,run_leaf,show_single,showOne]
  change (RowEncoding.forward L m W A (localCall (amount L d) L A)
    (subCall (amount L d) m W A)).sum = _
  rw [eh]
  have h := total_sum (by omega : 4 ≤ L) hw hw' hm (localCall price L A)
    (subCall (amount L d) m W A) A (fun z => (z:ℝ))
  have hm : ((fourierChildren L m W).map (fun i =>
      ((subCall (amount L d) m W A i.1 i.2).map (fun z : ℕ => (z:ℝ))).sum)) =
      ((fourierChildren L m W).map
        (fun i => (mass (runCell L d (request i.1 i.2 (A+7))) : ℝ))) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨_,h₂,h₃⟩ := child_usable hu hi
    rw [subCall,min_eq_right h₂.le,min_eq_right h₃,amount,← price_sum,cast_total]
  rw [hm] at h
  apply Nat.cast_injective (R:=ℝ)
  simpa only [keyMass,Nat.cast_add,cast_total,List.map_map,Function.comp_def] using h

theorem keyMass_bound (hu : usable L m W) (A : ℕ) :
    keyMass L m W A ≤ mass (body L m W A) :=
  by
    have h := split_sum hu 0 A
    rw [run_request] at h
    exact le_trans (Nat.le_add_right _ _) h.symm.le

def row (L : ℕ) (j : Job) :=
  let m := j.1.val
  let W := j.2.1.val
  let A := j.2.2.1.val
  [(false,request m W A)] ++ body L m W A

def budget (L d m W A : ℕ) := (line L d m W A).flatMap (row L)
theorem budget_next (hu : usable L m W) (d A : ℕ) :
    budget L (d+1) m W A =
      ([(false,request m W A)] ++ body L m W A) ++
      (fourierChildren L m W).flatMap (fun i => budget L d i.1 i.2 (A+7)) := by
  rw [budget,line_valid hu,forest_next hu,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.flatMap_assoc]
  refine congrArg (List.append _) ?_
  apply List.flatMap_congr
  intro i hi
  rw [budget,line_valid (child_usable hu hi).1]

theorem sum_bound {α : Type} (xs : List α) (f : α → ℕ) (g : α → List Cell)
    (h : ∀ i ∈ xs, f i ≤ mass (g i)) : (xs.map f).sum ≤ mass (xs.flatMap g) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,mass_append]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem run_bound (hu : usable L m W) (d A k : ℕ) (hk : k ≤ d) :
    mass (runCell L k (request m W A)) ≤ mass (budget L d m W A) := by
  induction d generalizing m W A k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [budget,line_valid hu]
    change mass [(false,request m W A)] ≤ mass
      (([(false,request m W A)] ++ body L m W A) ++ [])
    rw [List.append_nil,mass_append]
    exact Nat.le_add_right ..
  | succ d ih =>
    rw [budget_next hu,mass_append,mass_append]
    cases k with
    | zero => exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    | succ k =>
      rw [split_sum hu]
      exact Nat.add_le_add ((keyMass_bound hu A).trans (Nat.le_add_left ..))
        (sum_bound _ _ _ fun i hi => ih (child_usable hu hi).1 _ _ (by omega))

def seed (L m W A : ℕ) : List Cell := if usable L m W then [(false,request m W A)] else []
def chronology (L d m W A : ℕ) := sweep (step L) d (seed L m W A)

section
open RecursionNodePrint (append_fast single_fast usable_fast sweep_fast)
variable {α : Type} [Data α] {L d m W A : α → ℕ}

theorem bind_fast {β γ : Type} [Data β] [Data γ] (l : α → List β) (f : α → β → List γ)
    (hl : Fast (fun a => Rows.mk (l a)))
    (hf : Fast (fun a : α × β => Rows.mk (f a.1 a.2))) :
    Fast (fun a => Rows.mk ((l a).flatMap (f a))) :=
  (fast_flatMap hf).comp ((fast_id (α:=α)).pair hl)

theorem row_fast (hl : Small L) :
    Fast (fun q : α × Job => Rows.mk (row (L q.1) q.2)) := by
  have j := fast_id (α:=α × Job)
  have hu := Small.of_fast j.snd.fst
  have hv := Small.of_fast j.snd.snd.fst
  have hk := Small.of_fast j.snd.snd.snd.fst
  have hbody := body_fast (hl.comp j.fst) hu hv hk
  have head := single_fast ((fast_const false).pair (req_fast hu hv hk))
  have h := append_fast (β:=Cell)
    (f:=fun p : α × Job => [(false,request p.2.1.val p.2.2.1.val p.2.2.2.1.val)])
    (g:=fun p => body (L p.1) p.2.1.val p.2.2.1.val p.2.2.2.1.val)
    head hbody
  exact h

theorem budget_fast (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W)
    (ha : Small A) :
    Fast (fun a => Rows.mk (budget (L a) (d a) (m a) (W a) (A a))) := by
  unfold budget
  exact bind_fast (fun a => line (L a) (d a) (m a) (W a) (A a)) (fun a => row (L a))
    (line_fast hl hd hm hw ha) (row_fast hl)

theorem chronology_fast (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W)
    (ha : Small A) :
    Fast (fun a => Rows.mk (chronology (L a) (d a) (m a) (W a) (A a))) := by
  have hs : Fast (fun a => Rows.mk (seed (L a) (m a) (W a) (A a))) := by
    simp only [seed,apply_ite Rows.mk]
    exact (usable_fast hl hm.binary hw.binary).branch
      (single_fast ((fast_const false).pair (req_fast hm hw ha))) (fast_const (Rows.mk []))
  obtain ⟨P,hP⟩ := EffectiveLibraryTime.Writes.output_bound (budget_fast hl hd hm hw ha)
  have j := fast_id (α:=α × Cell)
  refine sweep_fast (d:=d) (start:=fun a => seed (L a) (m a) (W a) (A a))
    (g:=fun a => step (L a)) hd hs (step_fast (hl.comp j.fst) j.snd) P ?_
  intro a k hk
  unfold seed
  split
  next hu => exact (run_bound hu (d a) (A a) k hk).trans (hP a)
  next => rw [RecursionNodePrint.empty,mass_nil]; exact Nat.zero_le _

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
    (xs.flatMap finish).flatMap (segment ts) = showAll (value ts) xs := by
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  rintro ⟨b,c,z⟩ _
  cases c <;> cases b <;> simp [showOne,finish,segment,value]

theorem invalid (K : ℕ) {x : Instance} (hx : valid x = false) (b : Bool) :
    (streamOut K x b).vals = [] := by
  have hu : usable (clock K x) (natural x) (width x) = false := by
    simp [usable,width,hx]
  cases b <;> simp [streamOut,chronology,seed,hu,RecursionNodePrint.empty,oriented,turn]

theorem expand_script (K : ℕ) (x : Instance) (b : Bool) (ts : Ticket → List ℕ) :
    (streamOut K x b).vals.flatMap (segment ts) = RowEncoding.script K x ts b := by
  by_cases hx : valid x
  · have hu : usable (clock K x) (natural x) (width x) := by
      rw [(RowCircuitGenerator.cap hx).2.2.1]
      exact (RowCircuitGenerator.capacity K hx).1
    simp only [streamOut,expand,chronology,seed,if_pos hu,RowEncoding.script,
      RowEncoding.Driver.output]
    exact read hu (RowEncoding.Driver.inventory_sound _ _ _ _ _) (fun _ h => h) ts b
  · have he := Bool.eq_false_iff.mpr hx
    rw [invalid K he,RowEncoding.script,RowEncoding.Driver.invalid_empty K he]
    rw [depth,RowEncoding.Driver.readTree,RowEncoding.Driver.fetch]
    rfl

theorem names (K : ℕ) (x : Instance) (b : Bool) :
    (streamOut K x b).vals.map (fun e => RowEncoding.label (clock K x) e.2) =
      RowEncoding.names K x b := by
  rw [RowEncoding.names,← expand_script]
  have hh : ∀ l : List Entry, l.flatMap (segment (RowEncoding.stamp (clock K x))) =
      l.map (fun e => RowEncoding.label (clock K x) e.2) := by
    intro l
    induction l with
    | nil => rfl
    | cons z l ih =>
      rcases z with ⟨c,t⟩
      cases c <;> simp [segment,RowEncoding.stamp] at ih ⊢ <;> exact ih
  exact (hh _).symm

theorem finish_fast : Fast (fun z => Rows.mk (finish z)) := by
  have h := fast_id (α:=Cell)
  simp only [finish,apply_ite Rows.mk]
  exact h.snd.fst.branch (fast_const (Rows.mk []))
    (RecursionNodePrint.single_fast (h.fst.pair h.snd.snd.snd.snd.snd))

theorem binary (K : ℕ) (b : Bool) :
    Writes cost (query params) (fun q => code (streamOut K q.1 b)) := by
  have hn := bounded (f:=natural) natural_fast (fun _ => le_rfl)
  have hw := bounded (f:=width) width_fast (fun x => by
    unfold natural width
    split
    · exact min_le_right ..
    · exact le_rfl)
  have hx := EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => callKey q.1)
    (g:=fun q => (Ix.mk (natural q.1),Ix.mk (width q.1))) public_input
    (EffectiveLibraryInteger.tuple hn hw)
  have hi := fast_id (α:=ℕ × Ix × Ix)
  have hm := chronology_fast ((clock_small K).comp hi.fst)
    ((depth_small K).comp hi.fst) (Small.of_fast hi.snd.fst) (Small.of_fast hi.snd.snd)
    (Small.const 1)
  have ha : Fast (fun z : ℕ × Ix × Ix => Rows.mk
      (oriented b (chronology (clock K (SmallUniform.callParse z.1))
        (depth K (SmallUniform.callParse z.1)) z.2.1.val z.2.2.val 1))) := by
    cases b
    · exact turn_fast hm
    · exact hm
  have j := fast_id (α:=(ℕ × Ix × Ix) × Cell)
  have ht := (fast_flatMap (finish_fast.comp j.snd)).comp (fast_id.pair ha)
  simpa only [parse_call,streamOut] using ht.apply
    (u:=fun q : Instance × ℕ => (callKey q.1,Ix.mk (natural q.1),Ix.mk (width q.1))) hx

theorem charged (K : ℕ) (b : Bool) {w : Instance → ℕ}
    (C : ∀ x, Circuit (w x)) (h : ∀ x, natural x ≤ (C x).length) :
    Writes (charge params C) (query params) (fun q => code (streamOut K q.1 b)) :=
  (binary K b).reindex id X (fun q => by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (h q.1) _) _)

def dispatched (L : ℕ) (e : Entry) : RowCircuitGenerator.Address :=
  (PermutationNetwork.key (L^2) e.2.1,e.1,RowEncoding.label L e.2)

def schedule (K : ℕ) (x : Instance) (b : Bool) :=
  (streamOut K x b).vals.map (dispatched (clock K x))

theorem labels (K : ℕ) (x : Instance) (b : Bool) :
    (schedule K x b).map (fun a => a.2.2) = RowEncoding.names K x b := by
  rw [schedule,List.map_map]
  exact names K x b

theorem synchronized (K : ℕ) (x : Instance) (b : Bool) :
    ∀ z ∈ schedule K x b, z.2.2.unpair.1 = z.1 := by
  intro z hz
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
  exact (RowEncoding.tag_read _ _).2

theorem schedule_binary (K : ℕ) (b : Bool) : Writes cost (query params)
    (fun q => code (Rows.mk (schedule K q.1 b))) := by
  have h := fast_id (α:=ℕ × Entry)
  have hc := RowCircuitGenerator.address_fast h.fst h.snd.snd
  have f := hc.fst.pair (h.snd.fst.pair (RowEncoding.pack_fast.comp hc))
  exact (fast_map f).apply (u:=fun q : Instance × ℕ => (clock K q.1,streamOut K q.1 b))
    (EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => clock K q.1)
      (g:=fun q => streamOut K q.1 b) (RowCircuitGenerator.binary (f:=clock K)
        (clock_small K).binary) (binary K b))

theorem names_binary (K : ℕ) (b : Bool) : Writes cost (query params)
    (fun q => code (Rows.mk (RowEncoding.names K q.1 b))) := by
  have h := fast_id (α:=RowCircuitGenerator.Address)
  have he := (TMWord.fast_map_each h.snd.snd).apply
    (u:=fun q : Instance × ℕ => Rows.mk (schedule K q.1 b)) (schedule_binary K b)
  simpa only [labels] using he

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
    SmallCycleControl.registers 0 ≤ width T K x b := le_max_left ..

def calls (T : Machine) (K : ℕ) (b : Bool) (x : Instance) : Circuit (width T K x b) :=
  padding (fits_pad T K x b) (natural x) ++ block (data T) (width T K x b) (schedule K x b)

def volume (T : Machine) (K : ℕ) (b : Bool) (x : Instance) :=
  ((schedule K x b).map (fun z => (T z.1).2.length)).sum

theorem calls_length (T : Machine) (K : ℕ) (b : Bool) (x : Instance) :
    (calls T K b x).length = 2*natural x + volume T K b x := by
  rw [calls,List.length_append,padding_size,block_length (N:=width T K x b) (data T)
    (schedule K x b) (fun _ h => fits _ h)]
  rfl

theorem calls_empty (T : Machine) (K : ℕ) (b : Bool) (h : valid x = false) :
    calls T K b x = [] := by
  rw [← List.length_eq_zero_iff,calls_length]
  simp [volume,schedule,invalid K h,natural,h]

def fee (T : Machine) (K : ℕ) (b : Bool) (q : Instance × ℕ) :=
  cost q + volume T K b q.1

theorem printed (K : ℕ) (b : Bool) (hu : InteractionLayerNext.Printed T) :
    ∃ S : ∀ a : Address, List (Slot ((T a.1).1)),
      (∀ a, (S a).map Slot.g = gates (data T) a) ∧
      Writes (fee T K b) (query params) (fun q =>
        code (Rows.mk ((schedule K q.1 b).map fun a => description (S a) q.2))) := by
  have h := fast_id (α:=Address)
  have hf (q : Instance × ℕ) : cost q ≤ X.eval (fee T K b q) := by
    rw [eval_X]
    exact Nat.le_add_right _ _
  exact RowCircuitGenerator.describe_list (p:=Prod.snd)
    (jobs:=fun q : Instance × ℕ => schedule K q.1 b)
    hu.2.1 h.fst h.snd.fst (RowCircuitGenerator.public_bits.reindex id X hf)
    ((schedule_binary K b).reindex id X hf)
    (fun _ _ hh => (RowCircuitGenerator.single_length (data T) hh).trans (Nat.le_add_left _ _))

theorem uniform_calls (K : ℕ) (b : Bool) (hu : InteractionLayerNext.Printed T) :
    Uniform params (fun x => width T K x b) (calls T K b) := by
  obtain ⟨S,hS,hw⟩ := printed K b hu
  obtain ⟨y,hy,hs⟩ := output_padding
  let d (q : Instance × ℕ) := Rows.mk ((schedule K q.1 b).map fun a => description (S a) q.2)
  have hh := (TMPlaceCore.fast_unsigned.comp header_fast).apply (u:=d) hw
  have hb := RowCircuitGenerator.body_fast.apply (u:=d) hw
  have hp : Writes (fee T K b) (query params) y :=
    hy.reindex id X (fun q => by rw [eval_X]; exact Nat.le_add_right _ _)
  have he : Writes (charge params (calls T K b)) (query params)
      (fun q => unsigned (header (d q)) ++ (y q ++ RowCircuitGenerator.body (d q))) := by
    refine (hh.append (hp.append hb)).reindex id X ?_
    intro q
    simp only [id,eval_X,fee,cost,charge,calls_length]
    omega
  apply (uniform_iff _ _).mpr
  refine ⟨_,he,?_⟩
  intro q
  have ht : Stream q.2 (calls T K b q.1) (y q ++ RowCircuitGenerator.body (d q)) :=
    (hs q (width T K q.1 b) (fits_pad T K q.1 b)).append
      (block_stream (data T) S hS _ (fun _ h => fits _ h) q.2)
  obtain ⟨ts,hd,ht⟩ := ht
  have h : header (d q) = width T K q.1 b := by
    simp only [header,d,width,register,List.map_map,Function.comp_def,description,
      TMParse.number_unsigned,widths]
  exact ⟨ts,hd,congrArg₂ List.append (congrArg unsigned h) ht⟩

open QueryPhysical
open RowEncoding (Lock)

theorem lock_block (T : Machine) {N : ℕ} (as : List Address)
    (fit : ∀ z ∈ as, (T z.1).1 ≤ N)
    (keys : ∀ z ∈ as, z.2.2.unpair.1 = z.1) :
    Billed (Extended (Lock T)) (block (data T) N as) 0 (as.map (fun a => a.2.2)) := by
  induction as with
  | nil => exact .gates []
  | cons a as ih =>
    have hw := fit _ List.mem_cons_self
    have hk := keys _ List.mem_cons_self
    have hlo : Lock T (T a.1).1 a.2.2 (T a.1).2 := by
      rw [← hk]
      exact .print _
    have h : Billed (Extended (Lock T)) (gates (data T) a) 0 [a.2.2] := by
      unfold gates
      split
      · exact .call (.inverse (.seed hlo))
      · exact .call (.seed hlo)
    rw [block,List.flatMap_cons,lineGate,dif_pos hw]
    exact (h.place (SmallUniform.widenLayout hw)).seq
      (ih (fun z hz => fit z (List.mem_cons_of_mem _ hz))
        (fun z hz => keys z (List.mem_cons_of_mem _ hz)))

theorem billed (T : Machine) (K : ℕ) (b : Bool) (x : Instance) :
    Billed (Extended (Lock T)) (calls T K b x) (2*natural x) (RowEncoding.names K x b) := by
  have h := lock_block T (N:=width T K x b) (schedule K x b)
    (fun _ hz => fits (widths T) hz) (synchronized K x b)
  rw [labels] at h
  have hh := (Billed.gates (lib:=Extended (Lock T))
    (padding (fits_pad T K x b) (natural x))).seq h
  rw [padding_size,Nat.add_zero,List.nil_append] at hh
  exact hh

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
    ((streamOut K x b).vals.map Prod.snd).Perm (entries K x).vals := by
  rw [← names,markers] at hp
  have h : ∀ z, RowEncoding.unlabel (RowEncoding.label (clock K x) z) = z :=
    fun z => (RowEncoding.tag_read _ z).1
  simpa [List.map_map,Function.comp_def,h] using hp.map RowEncoding.unlabel

theorem billed_entries {N : ℕ} (xs : List Entry)
    (h : ∀ z ∈ xs, actual V T lib L e z.2 (ts z.2))
    (hs : ∀ z ∈ xs, (T (dispatched L z).1).1 ≤ N) :
    ∃ g ≤ RecursionNode.volume (xs.map (fun z => restore L z.2))*((L^2)^e),
      Billed (Extended lib) (block (data T) N (xs.map (dispatched L))) g
        (xs.flatMap (segment ts)) := by
  induction xs with
  | nil => exact ⟨0,Nat.zero_le _,.gates []⟩
  | cons z xs ih =>
    obtain ⟨k,hk,hb⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    obtain ⟨j,hj,hf,hr⟩ := (h z List.mem_cons_self).1.2.2.1
    have h₀ : Billed (Extended lib) (RowCircuitGenerator.gates (data T) (dispatched L z)) j
        (segment ts z) := by
      unfold RowCircuitGenerator.gates segment
      change Billed _ (if z.1 then _ else _) j _
      split
      · exact hr
      · exact hf
    have hw : widths T (dispatched L z).1 ≤ N := hs _ List.mem_cons_self
    refine ⟨j+k,?_,?_⟩
    · rw [List.map_cons,RecursionNode.volume,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add hj hk
    · rw [List.map_cons,block,List.flatMap_cons,List.flatMap_cons,lineGate,dif_pos hw]
      exact .seq (h₀.place (SmallUniform.widenLayout hw)) hb

theorem billed_script (hp : (RowEncoding.names K x b).Perm (markers K x))
    (ha : ∀ z ∈ (entries K x).vals, actual V T lib (clock K x) e z (ts z)) :
    ∃ g ≤ RecursionNode.volume ((entries K x).vals.map (restore (clock K x))) *
        (((clock K x)^2)^e),
      Billed (Extended lib) (calls T K b x) (2*natural x+g) (RowEncoding.script K x ts b) := by
  have hm := tickets hp
  have he := hm.map (restore (clock K x))
  rw [List.map_map] at he
  have hw := (he.map (fun r => r.1.change.cap)).sum_eq
  obtain ⟨g,hg,hb⟩ := billed_entries (N:=width T K x b) (streamOut K x b).vals
    (fun z hz => ha _ (hm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)))
    (fun z hz => fits (widths T) (as:=schedule K x b) (List.mem_map.mpr ⟨z,hz,rfl⟩))
  refine ⟨g,?_,?_⟩
  · unfold RecursionNode.volume
    rw [← hw]
    exact hg
  · rw [← expand_script,← RowCircuitGenerator.padding_size (fits_pad T K x b)]
    exact (Billed.gates _).seq hb

theorem equal_count {n k : ℕ} {u : Circuit n}
    (h : Billed (Extended (Lock T)) u (2*natural x+k) (RowEncoding.names K x b)) :
    u.length = k + (calls T K b x).length := by
  rw [RowEncoding.locked_length h,RowEncoding.locked_length (billed T K b x)]
  omega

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

theorem step_child : step F L (child m w a) = F L m w a := by
  have he : offset 0 = id := by funext x; simp [offset]
  simp [step,child,insert,order,he]

theorem run_succ : run F L (d+1) m w a = sweep (step F L) d (F L m w a) := by
  rw [run,RecursionNodePrint.first,step_child]

theorem step_shift (e : Entry) :
    step F L (offset p e) = (step F L e).map (offset p) := by
  rcases e with ⟨⟨c,t⟩,b,q⟩
  cases c
  · rfl
  · have he : offset p ∘ offset q = offset (p+q) := by
      funext z
      simp only [Function.comp_apply,offset,Nat.add_assoc]
    change List.map (offset (p+q)) _ = List.map (offset p) (List.map (offset q) _)
    rw [List.map_map,he]
    rfl

theorem turn_append (l r : List Entry) : turn (l++r) = turn r ++ turn l := by simp [turn]

theorem turn_turn (l : List Entry) : turn (turn l) = l := by
  simp [turn,List.map_reverse,Function.comp_def,flip]

theorem turn_shift (l : List Entry) :
    turn (l.map (offset p)) = (turn l).map (offset p) := by
  simp only [turn,List.map_reverse,List.map_map]
  rfl

theorem step_flip (e : Entry) : step F L (flip e) = turn (step F L e) := by
  rcases e with ⟨⟨c,t⟩,b,q⟩
  cases c
  · rfl
  · change insert q (!b) _ = turn (insert q b _)
    rw [insert,insert,turn_shift]
    cases b <;> simp [order,turn_turn,flip]

theorem shift_sweep (l : List Entry) :
    sweep (step F L) d (l.map (offset p)) = (sweep (step F L) d l).map (offset p) := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    have he : (l.map (offset p)).flatMap (step F L) =
        (l.flatMap (step F L)).map (offset p) := by
      simp only [List.flatMap_map,List.map_flatMap,step_shift]
    simp only [sweep,Function.iterate_succ_apply,he]
    exact ih _

theorem turn_sweep (l : List Entry) :
    sweep (step F L) d (turn l) = turn (sweep (step F L) d l) := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    have he : (turn l).flatMap (step F L) = turn (l.flatMap (step F L)) := by
      induction l with
      | nil => rfl
      | cons x l h =>
        rw [show x::l = [x]++l from rfl,turn_append,List.flatMap_append,
          List.flatMap_append,h,turn_append]
        simp only [show turn [x] = [flip x] from rfl,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,step_flip]
    simp only [sweep,Function.iterate_succ_apply,he]
    exact ih _

theorem insert_sweep (b : Bool) (l : List Entry) :
    sweep (step F L) d (insert p b l) = insert p b (sweep (step F L) d l) := by
  rw [insert,insert,shift_sweep]
  cases b
  · rfl
  · exact congrArg (List.map (offset p)) (turn_sweep F L d l)

theorem expand (e : Entry) (he : e.1.1 = true) :
    sweep (step F L) (d+1) [e] = insert e.2.2 e.2.1
      (run F L (d+1) e.1.2.1.val e.1.2.2.1.val e.1.2.2.2.1.val) := by
  rw [run_succ,RecursionNodePrint.first]
  have h : step F L e = insert e.2.2 e.2.1
      (F L e.1.2.1.val e.1.2.2.1.val e.1.2.2.2.1.val) := by
    rw [step,if_pos he]
  rw [h,insert_sweep]

theorem literal (e : Entry) (he : e.1.1 ≠ true) :
    sweep (step F L) d [e] = [e] :=
  freeze (g:=step F L) (x:=e) (by simp only [step,if_neg he]) d

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Loop Fast
section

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

theorem atom_fast {x : α → ℕ} (hx : Fast x) : Fast (fun i => atom (x i)) := by
  have z := fast_const (α:=α) (Ix.mk 0)
  exact ((fast_const false).pair (z.pair (z.pair (z.pair hx)))).pair (fast_const _)

theorem child_fast {m w a : α → ℕ} (hm : Small m) (hw : Small w) (ha : Small a) :
    Fast (fun i => child (m i) (w i) (a i)) :=
  ((fast_const true).pair (Fast.pair hm (Fast.pair hw (Fast.pair ha (fast_const 0))))).pair (fast_const _)

theorem order_fast {b : α → Bool} {l : α → List Entry} (hb : Fast b)
    (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk (order (b i) (l i))) := by
  have h := fast_id (α:=α × Entry)
  have u : Fast (fun z : α × Entry => flip z.2) :=
    h.snd.fst.pair (h.snd.snd.fst.not.pair h.snd.snd.snd)
  have k := (fast_map u).comp (fast_id.pair (TMWord.fast_reverse.comp hl))
  simp only [order,apply_ite Rows.mk]
  exact hb.branch k hl

theorem insert_fast {p : α → ℕ} {b : α → Bool} {l : α → List Entry}
    (hp : Fast p) (hb : Fast b) (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk (insert (p i) (b i) (l i))) := by
  have h := fast_id (α:=α × Entry)
  have u : Fast (fun z : α × Entry => offset (p z.1) z.2) :=
    h.snd.fst.pair (h.snd.snd.fst.pair (nplus (hp.comp h.fst) h.snd.snd.snd))
  exact (fast_map u).comp (fast_id.pair (order_fast hb hl))

theorem step_fast {F : Recipe} (h : Local F) {L : α → ℕ} {x : α → Entry}
    (hl : Small L) (hx : Fast x) : Fast (fun i => Rows.mk (step F (L i) (x i))) := by
  have p := hx.fst.snd
  have hh := h hl (Small.of_fast p.fst) (Small.of_fast p.snd.fst) (Small.of_fast p.snd.snd.fst)
  simp only [step,apply_ite Rows.mk]
  exact hx.fst.fst.branch (insert_fast hx.snd.snd hx.snd.fst hh) (fast_singleton.comp hx)

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Reverse
section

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
    place e (dagger c) = dagger (place e c) := by
  simp only [place,dagger,List.map_reverse,List.map_map]
  rfl

theorem inverted_gate (T : Machine) (n : ℕ) (a : Address) :
    lineGate (data T) n (invert a) = dagger (lineGate (data T) n a) := by
  rcases a with ⟨k,b,i⟩
  by_cases h : widths T k ≤ n
  · cases b <;> simp only [lineGate,invert,dif_pos h,widen,gates,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,dagger_place,TMAdjoint.involutive]
  · have g (z : Address) (hz : ¬ widths T z.1 ≤ n) :
        lineGate (data T) n z = [] := by rw [lineGate,dif_neg hz]
    rw [g (invert (k,b,i)) h,g (k,b,i) h]
    rfl

theorem backward_cells (A : Machine) (N q : ℕ) (l : List Address) :
    cells A N q (backward l) = dagger (cells A N q l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have he : backward (a::l) = backward l ++ [invert a] := by simp [backward]
    have he' : cells A N q (backward l ++ [invert a]) =
        cells A N q (backward l) ++ lineGate (data (positioned A)) N (invert (issue q a)) := by
      simp only [cells,RowCircuitGenerator.block,List.map_append,List.flatMap_append,List.map_cons,List.map_nil,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    have hc : cells A N q (a::l) =
        lineGate (data (positioned A)) N (issue q a) ++ cells A N q l := rfl
    rw [he,he',ih,inverted_gate,hc,dagger,dagger,dagger,List.reverse_append,List.map_append]

theorem Draws.inverse (h : Draws A l u) :
    Draws A (backward l) (directed u true) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact h.fits b (List.mem_reverse.mp hb)
  · obtain ⟨a,ha,e⟩ := h.full
    exact ⟨invert a,List.mem_map.mpr ⟨a,List.mem_reverse.mpr ha,rfl⟩,e⟩
  · simp only [directed,if_true,dagger_cost,h.length,backward,List.map_map,Function.comp_def,
      invert,List.map_reverse,List.sum_reverse]
  · simp only [directed,if_true]
    intro N b q e ht ho
    rw [backward_cells,dagger_place,run_dagger,run_dagger,h.run_eq q e ht ho]

def oriented (l : List Address) (b : Bool) := if b then backward l else l

theorem Draws.orient (h : Draws A l u) (b : Bool) :
    Draws A (oriented l b) (directed u b) := by
  cases b
  · exact h
  · exact h.inverse

theorem Draws.run_at (h : Draws A l u) (he : u.1 ≤ N) :
    run (cells A N 0 l) = run (widen he u.2) :=
  h.run_eq 0 (widenLayout he) (by simpa only [Nat.zero_add] using he) (fun i => (Nat.zero_add _).symm)

end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Loop List
section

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

theorem list_atom (i : ℕ) : list F L d [atom i] = [(i,false,0)] := by
  rw [list,literal F L d (atom i) (by simp [atom])]
  rfl

theorem list_child (m w a : ℕ) : list F L (d+1) [child m w a] = list F L d (F L m w a) := by
  unfold list
  rw [RecursionNodePrint.first,step_child]

theorem list_append (l r : List Entry) :
    list F L d (l++r) = list F L d l ++ list F L d r := by
  rw [list,spread,List.map_append]
  rfl

theorem list_insert (p : ℕ) (b : Bool) (l : List Entry) :
    list F L d (insert p b l) = (oriented (list F L d l) b).map (shift p) := by
  unfold list
  rw [insert_sweep]
  cases b <;> simp only [insert,order,oriented,if_true,Bool.false_eq_true,if_false,
    turn,backward,List.map_reverse,List.map_map] <;> rfl

theorem draws_insert {A : Machine} {u : Box} {l : List Entry}
    (p : ℕ) (b : Bool) (h : Draws A (list F L d l) u) :
    Draws A (list F L d (insert p b l)) (RecursiveCompiler.leave p (directed u b)) := by
  rw [list_insert]
  exact (h.orient b).carried p

theorem draws_append {A : Machine} {u v : Box} {l r : List Entry}
    (hl : Draws A (list F L d l) u) (hr : Draws A (list F L d r) v) :
    Draws A (list F L d (l++r)) (chain u v) := by
  rw [list_append]
  exact hl.thenDo hr

end FourierSchur.MainSpacePrint.Loop

end
end
