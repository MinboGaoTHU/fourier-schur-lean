import Reference.Recursion.RollCharge

-- Recursive Compiler Roll Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation of the in-order orientation and split records. -/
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
open RecursionNodePrint (single_fast append_fast up_fast least_fast)
open EffectiveLibraryBinary (nat_le nat_lt nat_sub nat_eq)
open TMList
variable {α : Type} [Data α] {l q x' y' z' u' v' r' a' b' : α → ℕ}

theorem stamp (i : ℕ) (ho : Fast x') (hs : Fast y') (hw : Fast z') :
    Fast (fun x => Rows.mk [(i,x' x,y' x,z' x)]) := by sorry

theorem spin_fast (ho : Fast x') (hs : Fast y') (hw : Fast z') :
    Fast (fun x => Rows.mk (spin (x' x) (y' x) (z' x))) := by sorry

theorem group_fast (ho : Fast x') (hs : Fast y') (hw : Fast z')
    (hu : Fast u') (hv : Fast v') (hr : Fast r') (ha : Fast a') (hb : Fast b') :
    Fast (fun x => Rows.mk (group (x' x) (y' x) (z' x) (u' x) (v' x) (r' x) (a' x) (b' x))) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All child offsets are computed from the record. No expansion of a child printer occurs in this loop. -/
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
open RecursionNodePrint (single_fast append_fast up_fast least_fast)
open EffectiveLibraryBinary (nat_le nat_lt nat_sub nat_eq)
open TMList
variable {α : Type} [Data α] {l q x' y' z' u' v' r' a' b' : α → ℕ}
open RowExtensionPrinter.Stage (pairSize_fast header_fast)

theorem expand_fast (hl : Fast l) (hm : Fast q) (ho : Fast x') (hs : Fast y') (hw : Fast z') :
    Fast (fun x => Rows.mk (expand (l x) (q x) (x' x) (y' x) (z' x))) := by sorry

theorem step_fast (hl : Fast l) (hm : Fast q) {f : α → Mark} (hf : Fast f) :
    Fast (fun x => Rows.mk (step (l x) (q x) (f x))) := by sorry

theorem seed_fast (hl : Small l) (hm : Fast q) (hw : Fast z') :
    Fast (fun x => Rows.mk (seed (l x) (q x) (z' x))) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Emit the packed instruction on the binary tape only after the last traversal. -/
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
open RecursionNodePrint (single_fast append_fast up_fast least_fast)
open EffectiveLibraryBinary (nat_le nat_lt nat_sub nat_eq)
open TMList
variable {α : Type} [Data α] {l q x' y' z' u' v' r' a' b' : α → ℕ}
open RowHalvingPrint (binaryPair_fast)

theorem emit_fast (hl : Small l) (hm : Fast q) (ha : Small a') {f : α → Mark} (hf : Fast f) :
    Fast (fun x => emit (l x) (q x) (a' x) (f x)) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Tree Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial time including intermediate lists, uniformly over all input tapes. -/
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
open RecursionNodePrint (single_fast append_fast up_fast least_fast)
open EffectiveLibraryBinary (nat_le nat_lt nat_sub nat_eq)
open TMList
variable {α : Type} [Data α] {l q x' y' z' u' v' r' a' b' : α → ℕ}
open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat eval_pow)
open RecursionNodePrint (Header sweep_fast)

theorem header_fast :
    Fast (fun x : Header => Rows.mk (sweep (step x.1.val x.2.1.val)
      (12*x.1.val) (seed x.1.val x.2.1.val x.2.2.val))) := by sorry

theorem substitute {f : ℕ → ℕ → ℕ → List Mark}
    (h : Fast (fun x : Header => Rows.mk (f x.1.val x.2.1.val x.2.2.val)))
    (hl : Small l) (hm : Small q) (hw : Small z') :
    Fast (fun x => Rows.mk (f (l x) (q x) (z' x))) := by sorry

theorem map_list {p : α → List Mark} {e : α → Mark → ℕ}
    (hp : Fast (fun x => Rows.mk (p x)))
    (he : Fast (fun x : α × Mark => e x.1 x.2)) :
    Fast (fun x => Rows.mk ((p x).map (e x))) := by sorry

theorem listing_fast (hl : Small l) (hm : Small q) (hw : Small z') (ha : Small a') :
    Fast (fun x => Rows.mk (listing (l x) (q x) (z' x) (a' x))) := by sorry

theorem print {L m d A : ℕ → ℕ} (ht : Printed T)
    (hl : Small L) (hm : Small m) (hd : Small d) (ha : Small A) :
    Printed (fun x => chosen T (L x) (m x) (d x) (A x)) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
