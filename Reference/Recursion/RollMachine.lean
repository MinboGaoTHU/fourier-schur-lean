import Reference.Recursion.RollStart
import Reference.Recursion.RollWidth

-- Recursive Compiler Roll Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dispatch the sixteen non-recursive fragments of the rectangle syntax. -/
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
open SignedTransposition (tableaux images exchanged)
open Permutation (device)

def table (T : Machine) : List Machine :=
  [fun q => undo (Splice.small q), Splice.leaf, fun q => undo (Permutation.device T q),
   tableaux, fun q => undo (Permutation.device T (exchanged q)), images, Permutation.device T,
   enter, upperPath, upperOut, fun q => binaryPass T (timestamp q),
   decode, insert, lowerPath, lowerOut, fun q => Tail.printer T (timestamp q)]

def machine (T : Machine) := dispatch Splice.small (table T)

theorem table_print (ht : Printed T) : ∀ F ∈ table T, Printed F := by sorry

theorem machine_print (ht : Printed T) : Printed (machine T) := by sorry

theorem fragment {f : Machine} (e : (table T).getD i Splice.small = f) (o z : ℕ) :
    Feeds (machine T) [key o i z] o (f z) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The optional turn has one signed prefix and three suffix operations, in the exact circuit order. -/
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
open PermutationNetwork (job)

def turned (o q : ℕ) (xs : List ℕ) :=
  ((([key o 3 q] ++ xs) ++ [key o 4 q]) ++ [key o 5 q]) ++ [key o 6 q]

theorem turn_at (h : Feeds (machine T) xs o E) (q : ℕ) :
    Feeds (machine T) (turned o q xs) o (Splice.orient T q E) := by sorry

def visitTurn (L m A s w o : ℕ) (xs : List ℕ) :=
  if s<w then turned o (job L (min m (s*w)) s w A 0) xs else xs

theorem at_turn (h : Feeds (machine T) xs o E) (L m A s w : ℕ) :
    Feeds (machine T) (visitTurn L m A s w o xs) o (Tree.turn T L m A s w E) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Upper
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Place the upper encoder after the row record and recover its original capacity. -/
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

def upOffset (o q : ℕ) := o + pairSize (max 1 (parent q))
def downOffset (o q : ℕ) := o + header (max 1 (parent q))
def upJobs (o q : ℕ) (xs : List ℕ) :=
  [key o 7 q] ++ (([key (upOffset o q) 8 q] ++ xs) ++ [key o 9 q])

theorem enter_one (T : Machine) (o q : ℕ) :
    Feeds (machine T) [key o 7 q] o (enter q) := by sorry

theorem path_one (T : Machine) (o q : ℕ) :
    Feeds (machine T) [key o 8 q] o (upperPath q) := by sorry

theorem upper_one (T : Machine) (o q : ℕ) :
    Feeds (machine T) [key o 9 q] o (upperOut q) := by sorry

theorem up_description (q : ℕ) (E : Cell) :
    Branch.prepare (guard_pos (parent q)) (guard_pos (leftSize q)) (cut q) E =
      chain (enter q) (chain (leave (pairSize (max 1 (parent q))) (chain (upperPath q) E)) (upperOut q)) := by sorry

theorem up_jobs (q : ℕ) (h : Feeds (machine T) xs (upOffset o q) E) :
    Feeds (machine T) (upJobs o q xs) o
      (Branch.prepare (guard_pos (parent q)) (guard_pos (leftSize q)) (cut q) E) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Lower
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The lower encoder occurs exactly once after both adjoints cancel. The two other adjoint paths keep their actual order. -/
set_option autoImplicit false
set_option maxHeartbeats 310000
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

def downJobs (o q : ℕ) (ys : List ℕ) :=
  [key o 10 q] ++ (([key o 11 q] ++ ([key o 12 q] ++
    (([key (downOffset o q) 13 q] ++ ys) ++ [key o 14 q]))) ++ [key o 15 q])

theorem child_jobs (q : ℕ) (h : Feeds (machine T) ys (downOffset o q) F) :
    Feeds (machine T) (([key (downOffset o q) 13 q] ++ ys) ++ [key o 14 q]) o
      (undo (Insertion.openChild (guard_pos (parent q)) (child q) (letters q) (right_pos q) F)) := by sorry

theorem down_jobs (q : ℕ) (h : Feeds (machine T) ys (downOffset o q) F) :
    Feeds (machine T) (downJobs o q ys) o (Branch.lower T (timestamp q) F) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both branch invocations use the same row address and disjoint prefixes of the enclosing register. -/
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

def rowJobs (o q : ℕ) (xs ys : List ℕ) := upJobs o q xs ++ downJobs o q ys

theorem combined (q : ℕ) (h : Feeds (machine T) xs (upOffset o q) E)
    (g : Feeds (machine T) ys (downOffset o q) F) :
    Feeds (machine T) (rowJobs o q xs ys) o
      (Branch.fork T (parent q) (cut q) (span q) (timestamp q) E F) := by sorry

def row (L m s w : ℕ) := pack (2^(L^2)) L (min m (s*w)) (Encoding.up s 2) s w

theorem split_feed {L m s w : ℕ}
    (h : Feeds (machine T) xs (upOffset o (row L m s w)) E)
    (g : Feeds (machine T) ys (downOffset o (row L m s w)) F) :
    Feeds (machine T) (rowJobs o (row L m s w) xs ys) o
      (Tree.split T L m s w (Encoding.up s 2) E F) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
