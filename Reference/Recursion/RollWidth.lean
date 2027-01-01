import Reference.Recursion.RollStart
import Reference.Recursion.RecursiveTransformIntervals

-- Recursive Compiler Roll Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    largest (xs.map (fun i => (T i).1)) = E.1 := by sorry

theorem widths (hT : Printed T) (hp : Fast (fun q => Rows.mk (plan q)))
    (h : ∀ q, Feeds T (plan q) 0 (U q)) : Fast (fun q => (U q).1) := by sorry

theorem limit (h : Feeds T xs 0 E) (hi : i ∈ xs) : (T i).2.length ≤ E.2.length := by sorry

theorem precision (U : Machine) :
    Writes (charge parameters (fun q => (U q).2)) (query parameters) (fun t => code (Ix.mk t.2)) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Stream p (l.map Slot.g) (TMParse.rest (description l p)) := by sorry

theorem stream (h : Feeds T xs 0 E) (p : ℕ) (S : ∀ i, List (Slot (T i).1))
    (hS : ∀ i, (S i).map Slot.g = (T i).2) :
    Stream p E.2 (body (Rows.mk (xs.map fun i => description (S i) p))) := by sorry

theorem generate (hT : Printed T) (hp : Fast (fun q => Rows.mk (plan q)))
    (h : ∀ q, Feeds T (plan q) 0 (U q)) : Printed U := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Printed (lookup U l) := by sorry

theorem dispatch_print (hu : Printed U) {l : List Machine} (h : ∀ F ∈ l, Printed F) :
    Printed (dispatch U l) := by sorry

theorem at_key {l : List Machine} (h : l.getD i U = T) (o z : ℕ) :
    Feeds (dispatch U l) [key o i z] o (T z) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem right_pos (q : ℕ) : 1≤rightSize q := by sorry

theorem parent_fast : Fast parent := by sorry

theorem cut_fast : Fast cut := by sorry

theorem span_fast : Fast span := by sorry

theorem left_fast : Fast leftSize := by sorry

theorem head_fast : Fast headRows := by sorry

theorem border_fast : Fast border := by sorry

theorem minus (U V : ℕ → ℕ) (hu : Fast U) (hv : Fast V) :
    Fast (fun q => U q - V q) := by sorry

theorem suffix_fast : Fast suffix := by sorry

theorem rest_fast : Fast rest := by sorry

theorem letters_fast : Fast letters := by sorry

theorem child_fast : Fast child := by sorry

theorem right_fast : Fast rightSize := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Printed (fun q => undo (pathBody (a q) (b q))) := by sorry

theorem left_part : Printed enter ∧ Printed upperPath ∧ Printed upperOut := by sorry

theorem right_part : Printed decode ∧ Printed insert ∧ Printed lowerPath ∧ Printed lowerOut := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
