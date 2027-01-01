import FourierSchur.Recursion.RollStart
import FourierSchur.Recursion.RecursiveTransformIntervals

-- Recursive Compiler Roll Width
section

/-! The largest printed width is the exact root register size. Every print job fits its gate budget. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open SKInput (Slot description)
open RowCircuitGenerator (largest largest_spec largest_fast body body_fast)
open TMList (Rows)
open Polynomial (X eval_X)
variable {plan : ℕ → List ℕ}

theorem Feeds.largest_eq (h : Feeds T xs 0 E) :
    largest (xs.map (fun i => (T i).1)) = E.1 := by
  obtain ⟨⟨i,hi,he⟩,hw,_⟩ := h
  rw [zero_add] at he
  have g : E.1 ∈ xs.map (fun i => (T i).1) := List.mem_map.mpr ⟨i,hi,he⟩
  obtain ⟨q,v⟩ := largest_spec g
  obtain ⟨j,hj,e⟩ := List.mem_map.mp q
  apply le_antisymm _ (v _ g)
  exact e.ge.trans ((hw j hj).trans_eq (Nat.zero_add _))

theorem widths (hT : Printed T) (hp : Fast (fun q => Rows.mk (plan q)))
    (h : ∀ q, Feeds T (plan q) 0 (U q)) : Fast (fun q => (U q).1) := by
  have u := (largest_fast.comp (TMWord.fast_map_each hT.1)).comp hp
  have e : (fun q => (U q).1) = (fun q => largest ((plan q).map fun i => (T i).1)) :=
    funext (fun q => (h q).largest_eq.symm)
  rw [e]
  exact u

theorem limit (h : Feeds T xs 0 E) (hi : i ∈ xs) : (T i).2.length ≤ E.2.length := by
  rw [← h.2.2.1]
  exact RecursionNode.member_le _ _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem precision (U : Machine) :
    Writes (charge parameters (fun q => (U q).2)) (query parameters) (fun t => code (Ix.mk t.2)) := by
  have hp : Writes (charge parameters (fun q => (U q).2)) (query parameters)
      (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast)
      (query_bound parameters (fun q => (U q).2))
    simpa only [query_eq,TMParse.rest_unsigned] using h
  exact EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.2) hp X
    (fun t => by rw [eval_X,charge];omega)

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Emit
section

/-! Turn any certified list of physical jobs into a polynomial-time binary generator for the exact circuit and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open SKInput (Slot description)
open RowCircuitGenerator (largest largest_spec largest_fast body body_fast)
open TMList (Rows)
open Polynomial (X eval_X)
variable {plan : ℕ → List ℕ}

theorem slots (l : List (Slot n)) (p : ℕ) :
    Stream p (l.map Slot.g) (TMParse.rest (description l p)) := by
  rw [description,TMParse.rest_unsigned]
  induction l with
  | nil => exact Stream.empty p n
  | cons a t ih => exact Stream.cons ⟨a.read p,a.acc p,rfl⟩ ih

theorem stream (h : Feeds T xs 0 E) (p : ℕ) (S : ∀ i, List (Slot (T i).1))
    (hS : ∀ i, (S i).map Slot.g = (T i).2) :
    Stream p E.2 (body (Rows.mk (xs.map fun i => description (S i) p))) := by
  have g (i : ℕ) : Stream p (T i).2 (TMParse.rest (description (S i) p)) := by
    rw [← hS]
    exact slots _ _
  have a := first (h.2.2.2 p _ g)
  simpa only [body,List.flatMap_map,Function.comp_def] using a

theorem generate (hT : Printed T) (hp : Fast (fun q => Rows.mk (plan q)))
    (h : ∀ q, Feeds T (plan q) 0 (U q)) : Printed U := by
  have W := widths hT hp h
  have i := binary_k (fun q => (U q).2)
  have x := hp.apply (u:=Prod.fst) i
  have u := (TMPlaceCore.fast_unsigned.comp W).apply (u:=Prod.fst) i
  obtain ⟨S,hS,y⟩ := RowCircuitGenerator.describe_list (p:=Prod.snd)
    (jobs:=fun q : ℕ × ℕ => plan q.1) (k:=fun i => i) (inv:=fun _ => false)
    hT.2.1 fast_id (fast_const false) (precision U) x
    (fun q j hj => (limit (h q.1) hj).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  let d := fun q : ℕ × ℕ => Rows.mk ((plan q.1).map fun j => description (S j) q.2)
  have z := body_fast.apply (u:=d) y
  have v : Uniform parameters (fun q => (U q).1) (fun q => (U q).2) := by
    apply (uniform_iff _ _).mpr
    refine ⟨_,u.append z,?_⟩
    intro q
    obtain ⟨ts,b,e⟩ := stream (h q.1) q.2 S hS
    exact ⟨ts,b,congrArg (unsigned (U q.1).1 ++ ·) e⟩
  exact ⟨W,v,TMAdjoint.uniform_dagger v⟩

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Slot
section

/-! One printed dispatcher selects a physical fragment by number and puts it at its absolute wire offset. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open EffectiveLibraryBinary (nat_sub nat_eq)

def lookup (U : Machine) (l : List Machine) : Machine :=
  fun q => (l.getD q.unpair.1 U) q.unpair.2

def key (a i z : ℕ) := Nat.pair a (Nat.pair i z)

def dispatch (U : Machine) (l : List Machine) : Machine :=
  fun q => leave q.unpair.1 (lookup U l q.unpair.2)

theorem lookup_print (hu : Printed U) {l : List Machine} (h : ∀ F ∈ l, Printed F) :
    Printed (lookup U l) := by
  induction l with
  | nil =>
    have e : lookup U [] = fun q => U q.unpair.2 := by
      funext q
      simp [lookup,List.getD]
    rw [e]
    exact hu.reindex TMPair.unpair.snd
  | cons F l ih =>
    let t := fun q : ℕ => Nat.pair (q.unpair.1-1) q.unpair.2
    have ft : Fast t := RowHalvingPrint.binaryPair_fast (nat_sub.comp (TMPair.unpair.fst.pair (fast_const 1)))
      TMPair.unpair.snd
    have eq : lookup U (F::l) = RecursiveTransform.select (fun q => F q.unpair.2)
        (fun q => lookup U l (t q)) (fun q => decide (q.unpair.1=0)) := by
      funext q
      simp only [lookup,RecursiveTransform.select,t,Nat.unpair_pair]
      have step (i : ℕ) : (F::l).getD i U q.unpair.2 =
          if decide (i=0) then F q.unpair.2 else l.getD (i-1) U q.unpair.2 := by
        cases i <;> simp [List.getD]
      exact step _
    rw [eq]
    exact RecursiveTransform.selector ((h F List.mem_cons_self).reindex TMPair.unpair.snd)
      ((ih (fun G a => h G (List.mem_cons_of_mem _ a))).reindex ft)
      (nat_eq.comp (TMPair.unpair.fst.pair (fast_const 0)))

theorem dispatch_print (hu : Printed U) {l : List Machine} (h : ∀ F ∈ l, Printed F) :
    Printed (dispatch U l) :=
  leave_printed TMPair.unpair.fst ((lookup_print hu h).reindex TMPair.unpair.snd)

theorem at_key {l : List Machine} (h : l.getD i U = T) (o z : ℕ) :
    Feeds (dispatch U l) [key o i z] o (T z) := by
  apply Feeds.single
  simp only [dispatch,lookup,key,Nat.unpair_pair,h]

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Row
section

/-! Decode the shared row address into the exact clipped sizes of the two children. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open Insertion (timestamp timestamp_fast inverse_print pathBody openFrame merge)
open Direct (guard_pos)
open InteractionLayerNext.Rows (pack)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open RowRecursionChild (cap)

def parent (q : ℕ) := (fields (timestamp q)).1
def cut (q : ℕ) := (timestamp q).unpair.2.unpair.1.unpair.2
def span (q : ℕ) := (timestamp q).unpair.2.unpair.2.unpair.2
def leftSize (q : ℕ) := RowRecursionChild.cap (parent q) (cut q) (span q)
def headRows (q : ℕ) := (fields (timestamp q)).2.1
def border (q : ℕ) := max 1 (fields (timestamp q)).2.2
def suffix (q : ℕ) := q.unpair.2.unpair.2.unpair.1 - q.unpair.2.unpair.1.unpair.2
def rest (q : ℕ) := suffix (timestamp q)
def letters (q : ℕ) := max 1 (Direct.requested (timestamp q))
def child (q : ℕ) := border q + rest q
def rightSize (q : ℕ) := RowRecursionChild.cap (max 1 (parent q)) (child q) (letters q)

theorem right_pos (q : ℕ) : 1≤rightSize q :=
  le_min (guard_pos _) (Nat.mul_pos (lt_of_lt_of_le (guard_pos _) (Nat.le_add_right _ _)) (guard_pos _))

theorem parent_fast : Fast parent := fields_fast.fst.comp timestamp_fast
theorem cut_fast : Fast cut :=
  (TMPair.unpair.comp (TMPair.unpair.comp (TMPair.unpair.comp timestamp_fast).snd).fst).snd
theorem span_fast : Fast span :=
  (TMPair.unpair.comp (TMPair.unpair.comp (TMPair.unpair.comp timestamp_fast).snd).snd).snd
theorem left_fast : Fast leftSize :=
  RowExtensionPrinter.Stage.clip parent_fast (nprod cut_fast span_fast)
theorem head_fast : Fast headRows := fields_fast.snd.fst.comp timestamp_fast
theorem border_fast : Fast border := max_fast (fast_const 1) (fields_fast.snd.snd.comp timestamp_fast)
theorem minus (U V : ℕ → ℕ) (hu : Fast U) (hv : Fast V) :
    Fast (fun q => U q - V q) :=
  EffectiveLibraryBinary.nat_sub.comp (hu.pair hv)
theorem suffix_fast : Fast suffix := by
  unfold suffix
  exact minus (fun q => q.unpair.2.unpair.2.unpair.1) (fun q => q.unpair.2.unpair.1.unpair.2)
    (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.snd).snd).fst
    (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.snd).fst).snd
theorem rest_fast : Fast rest := suffix_fast.comp timestamp_fast
theorem letters_fast : Fast letters :=
  max_fast (fast_const 1) (Direct.Explicit.Binary.requested_fast.comp timestamp_fast)
theorem child_fast : Fast child := nplus border_fast rest_fast
theorem right_fast : Fast rightSize :=
  RowExtensionPrinter.Stage.clip (max_fast (fast_const 1) parent_fast) (nprod child_fast letters_fast)

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Cut
section

/-! Local machines for the upper and lower conversion fragments, with no recursion hidden in a fragment. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Roll
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open Control (place placeGate flat)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i j a b o : ℕ}
variable {E F : Cell} {U V T : Machine} {f g : ℕ → ℕ} {xs ys : List ℕ}
variable {c : Circuit n} {x y : Tape}

open Insertion (timestamp timestamp_fast inverse_print pathBody openFrame merge)
open Direct (guard_pos)
open InteractionLayerNext.Rows (pack)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open RowRecursionChild (cap)

def enter (q : ℕ) := Branch.pairPath (guard_pos (parent q)) (cut q)
def upperPath (q : ℕ) := undo (pathBody (guard_pos (parent q)) (guard_pos (leftSize q)))
def upperOut (q : ℕ) := undo (Branch.adjust (guard_pos (parent q)) (max 1 (leftSize q)) (cut q))
def decode (q : ℕ) := openFrame (guard_pos (parent q))
  (show 1≤border q * letters q from Nat.mul_pos (guard_pos _) (guard_pos _))
  (Direct.Explicit.Lane.dispatch (timestamp q))
def insert (q : ℕ) := merge (guard_pos (parent q)) (headRows q) (border q) (rest q)
def lowerPath (q : ℕ) := undo (pathBody (guard_pos (parent q)) (right_pos q))
def lowerOut (q : ℕ) := undo (Direct.shrink (guard_pos (parent q)) (child q) (letters q))

theorem path_print (m : Fast f) (n : Fast g) (a : ∀ q, 1≤f q) (b : ∀ q, 1≤g q) :
    Printed (fun q => undo (pathBody (a q) (b q))) := by
  have h := Frames.print n m b a
  have t : Printed (fun q => Direct.frames (b q) (a q)) :=
    ⟨Frames.room_fast n m,h,TMAdjoint.uniform_dagger h⟩
  exact inverse_print (chain_printed t (Visits.route_printed m a))

theorem left_part : Printed enter ∧ Printed upperPath ∧ Printed upperOut := by
  have m := max_fast (fast_const 1) parent_fast
  have n := max_fast (fast_const 1) left_fast
  exact ⟨Branch.pair_print m cut_fast (fun _ => guard_pos _),
    path_print m n (fun _ => guard_pos _) (fun _ => guard_pos _),
    inverse_print (Branch.adjust_print m n cut_fast (fun _ => guard_pos _))⟩

theorem right_part : Printed decode ∧ Printed insert ∧ Printed lowerPath ∧ Printed lowerOut := by
  have m := max_fast (fast_const 1) parent_fast
  have p := header_fast m
  have g := Resize.print p m right_fast child_fast
    (fun q => RowExtensionPrinter.Stage.tagPos (guard_pos (parent q)))
  have j : Printed (fun q => Direct.shrink (guard_pos (parent q)) (child q) (letters q)) :=
    ⟨Resize.bank_fast p m right_fast child_fast,g,TMAdjoint.uniform_dagger g⟩
  exact ⟨Insertion.open_print m (nprod border_fast letters_fast) (fun _ => guard_pos _)
    (fun _ => Nat.mul_pos (guard_pos _) (guard_pos _))
    (Direct.Explicit.Lane.dispatch_print timestamp_fast Insertion.timestamp_small),
    Insertion.merge_printed m head_fast border_fast rest_fast (fun _ => guard_pos _),
    path_print m right_fast (fun _ => guard_pos _) right_pos,inverse_print j⟩

end FourierSchur.RecursiveCompiler.Roll

end
end
