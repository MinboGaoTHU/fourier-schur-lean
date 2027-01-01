import Reference.Recursion.RollMachine

-- Recursive Compiler Roll Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A pending rectangle is expanded once. Already scheduled fragments stay in their exact positions. -/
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

open RecursionNodePrint (sweep mass)
open RecursionNode (sites)
open Encoding (Plan up)
open PermutationNetwork (job)
open RowRecursionPrice (width)
open TMList (Rows)

abbrev Mark := ℕ × ℕ × ℕ × ℕ
def emit (L m A : ℕ) (t : Mark) :=
  let i := t.1
  let o := t.2.1
  let s := t.2.2.1
  let w := t.2.2.2
  key o i (if i<7 then job L (min m (s*w)) s w A 0 else row L m s w)

def pending (o s w : ℕ) : Mark := (16,o,s,w)

def spin (o s w : ℕ) : List Mark :=
  if s<w then
    [(3,o,s,w),pending o w s,(4,o,s,w),(5,o,s,w),(6,o,s,w)]
  else [pending o s w]

def group (o s w u v r a b : ℕ) : List Mark :=
  [(7,o,s,w),(8,a,s,w)] ++ spin a u w ++
    [(9,o,s,w),(10,o,s,w),(11,o,s,w),(12,o,s,w),(13,b,s,w)] ++ spin b r v ++
    [(14,o,s,w),(15,o,s,w)]

def expand (L m o s w : ℕ) : List Mark :=
  if s≤(L^5)^2 then [(1,o,s,w)] else
    let u := up s 2
    let v := width (min m (s*w)) u w
    let r := s-u+2*up u (L^5)
    let q := row L m s w
    group o s w u v r (upOffset o q) (downOffset o q)

def step (L m : ℕ) (t : Mark) :=
  if t.1=16 then expand L m t.2.1 t.2.2.1 t.2.2.2 else [t]

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The schedule of an oriented child puts the initial tableau permutation before the recursive subtree. -/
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

open RecursionNodePrint (sweep mass)
open RecursionNode (sites)
open Encoding (Plan up)
open PermutationNetwork (job)
open RowRecursionPrice (width)
open TMList (Rows)
variable {ts us : List Mark}
open RecursionNodePrint (spread freeze)

def order (L m A j : ℕ) (ts : List Mark) :=
  (sweep (step L m) j ts).map (emit L m A)

theorem append (L m A j : ℕ) (ts us : List Mark) :
    order L m A j (ts++us) = order L m A j ts ++ order L m A j us := by sorry

theorem stays {i : ℕ} (hi : i≠16) (L m A j o s w : ℕ) :
    order L m A j [(i,o,s,w)] = [emit L m A (i,o,s,w)] := by sorry

theorem rotation (L m A j o s w : ℕ) :
    order L m A j (spin o s w) = visitTurn L m A s w o
      (order L m A j [pending o (max s w) (min s w)]) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One expansion recovers the split before the upper subtree, the boundary decode before the lower subtree, then the final restoration. -/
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

open RecursionNodePrint (sweep mass)
open RecursionNode (sites)
open Encoding (Plan up)
open PermutationNetwork (job)
open RowRecursionPrice (width)
open TMList (Rows)
variable {ts us : List Mark}
open RecursionNodePrint (spread freeze)

theorem constant_row (hi : i≠16) (hj : 7 ≤ i) (L m A j o s w : ℕ) :
    order L m A j [(i,o,s,w)] = [key o i (row L m s w)] := by sorry

theorem splice (L m A j o s w u v r : ℕ) :
    let q := row L m s w
    let a := upOffset o q
    let b := downOffset o q
    order L m A j (group o s w u v r a b) =
      rowJobs o q (order L m A j (spin a u w)) (order L m A j (spin b r v)) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For every oriented subtree the schedule produces the exact active wire records of the recursively defined gate list. -/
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

open RecursionNodePrint (sweep mass)
open RecursionNode (sites)
open Encoding (Plan up)
open PermutationNetwork (job)
open RowRecursionPrice (width)
open TMList (Rows)
variable {ts us : List Mark}
open RecursionNodePrint (spread freeze)

theorem next (L m A j o s w : ℕ) :
    order L m A (j+1) [pending o s w] = order L m A j (expand L m o s w) := by sorry

theorem tree (T : Machine) (A : ℕ) (pl : Plan (L^5) m d j s w a) (o : ℕ) :
    Feeds (machine T) (order L m A j [pending o s w]) o (Tree.compile T L m A j s w) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At the root, the generated program contains exactly the inverse Fourier circuit, including its last permutation conversion. -/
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

open RecursionNodePrint (sweep mass)
open RecursionNode (sites)
open Encoding (Plan up)
open PermutationNetwork (job)
open RowRecursionPrice (width)
open TMList (Rows)
variable {ts us : List Mark}
open RecursionNodePrint (spread freeze)
open RecursionNodePrint (usable usable_iff)

def seed (L m d : ℕ) : List Mark :=
  if usable L m d then
    if m≤(L^5)^4 then [(0,0,m,d)] else [pending 0 m d] ++ [(2,0,m,d)]
  else [(0,0,m,d)]

def listing (L m d A : ℕ) := order L m A (12*L) (seed L m d)

def chosen (T : Machine) (L m d A : ℕ) :=
  if usable L m d then Tree.circuit T L m d A
  else undo (Splice.small (job L (min m (m*d)) m d A 0))

theorem root (T : Machine) (L m d A : ℕ) :
    Feeds (machine T) (listing L m d A) 0 (chosen T L m d A) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
