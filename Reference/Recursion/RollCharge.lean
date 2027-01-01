import Reference.Recursion.RollLabels

-- Recursive Compiler Roll Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounds on the register offset along a path and the size of one scheduled fragment. -/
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
open RecursionNodePrint (mass_append mass_single)
variable {B O : ℕ}

def stride (m : ℕ) := 6*(m*(m+1)^3)
def slot (m O : ℕ) := 128*(m+1+O)
def block (m O : ℕ) := 18*slot m O

theorem offsets (hm : 1≤m) (L o s w : ℕ) :
    upOffset o (row L m s w) ≤ o+stride m ∧ downOffset o (row L m s w) ≤ o+stride m := by sorry

theorem one_mark (hi : i≤16) (ho : o≤O) (hs : s≤m) (hw : w≤m) :
    mass [((i,o,s,w) : Mark)] ≤ slot m O := by sorry

theorem fixed_mark (hi : i<16) (ho : o≤O) (hs : s≤m) (hw : w≤m) (L k : ℕ) :
    mass (sweep (step L m) k [(i,o,s,w)]) ≤ slot m O := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Pay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound a partial sweep even when the two descendants are at different stages of compilation. -/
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
open RecursionNodePrint (mass_append mass_single)
variable {B O : ℕ}

def cost (L m k : ℕ) (ts : List Mark) := mass (sweep (step L m) k ts)

theorem cost_cat (L m k : ℕ) (ts us : List Mark) :
    cost L m k (ts++us) = cost L m k ts + cost L m k us := by sorry

theorem spin_cost (ho : o≤O) (hs : s≤m) (hw : w≤m) (L k : ℕ) :
    cost L m k (spin o s w) ≤
      cost L m k [pending o (max s w) (min s w)] + 4*slot m O := by sorry

theorem group_cost (ho : o≤O) (ha : a≤O) (hb : b≤O)
    (hs : s≤m) (hw : w≤m) (hu : u≤m) (hr : r≤m) (hv : v≤m) (L k : ℕ) :
    cost L m k (group o s w u v r a b) ≤
      cost L m k [pending a (max u w) (min u w)] +
      cost L m k [pending b (max r v) (min r v)] + block m O := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Level
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge every intermediate list to the final site count with one uniform bound for address sizes. -/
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
open RecursionNodePrint (mass_append mass_single)
variable {B O : ℕ}

theorem step_cost (L m k o s w : ℕ) :
    cost L m (k+1) [pending o s w] = cost L m k (expand L m o s w) := by sorry

theorem plan_bound (pl : Plan (L^5) m d j s w B)
    (ho : o+j*stride m ≤ O) (hk : k≤j) :
    cost L m k [pending o s w] ≤ (sites L m j s w).length * block m O := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The entire live work tape stays polynomial for every prefix of the loop. -/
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
open RecursionNodePrint (mass_append mass_single)
variable {B O : ℕ}
open RecursionNodePrint (usable usable_iff)
open RecursionNode (factor program count_sites)

theorem seed_bound (m d : ℕ) (hk : k≤12*L) :
    cost L m k (seed L m d) ≤ (factor L*m+1)*block (m+d) (12*L*stride m) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
