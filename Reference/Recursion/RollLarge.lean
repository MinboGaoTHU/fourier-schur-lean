import Reference.Recursion.RollWord

-- Recursive Compiler Roll Large
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The first row conversion in a large instance already moves two full packets. -/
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

open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)

theorem convert_floor (hm : 1≤m) : m ≤ (Visits.convert hm).length := by sorry

theorem left_length (E F : Cell) : E.2.length ≤ (chain E F).2.length := by sorry

theorem split_floor (T : Machine) (L u : ℕ) (hd : 1≤d) (E F : Cell) :
    m ≤ (Tree.split T L m m d u E F).2.length := by sorry

theorem successor (T : Machine) (L m A j s w : ℕ) :
    Tree.compile T L m A (j+1) s w =
    if s ≤ (L^5)^2 then Splice.leaf (job L (min m (s*w)) s w A 0)
    else
      let u := Encoding.up s 2
      let p := s-u+2*Encoding.up u (L^5)
      let v := RowRecursionPrice.width (min m (s*w)) u w
      let E := Tree.compile T L m A j (max u w) (min u w)
      let F := Tree.compile T L m A j (max p v) (min p v)
      Tree.split T L m s w u (Tree.turn T L m A u w E) (Tree.turn T L m A p v F) := by sorry

theorem compile_floor (T : Machine) (A j : ℕ) (hd : 1≤d) (hs : ¬ m≤(L^5)^2) :
    m ≤ (Tree.compile T L m A (j+1) m d).2.length := by sorry

theorem output_floor (T : Machine) (A : ℕ) (h : usable L m d) :
    m ≤ (L^5)^4 + (chosen T L m d A).2.length := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary input. Decode a bounded internal counter only when its value is polynomial in the output charge. -/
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

open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open RowHalvingPrint (small_clog binaryPair_fast)
open Polynomial (X eval_X eval_add)
open TMPlaceCore (fast_unsigned)
variable {l z b : ℕ → ℕ}

def code4 (L A m d : ℕ) := Nat.pair (Nat.pair (2^L) (2^A)) (Nat.pair (2^m) (2^d))
def inner (T : Machine) : Machine := fun q =>
  chosen T (Nat.clog 2 q.unpair.1.unpair.1) (Nat.clog 2 q.unpair.2.unpair.1)
    (Nat.clog 2 q.unpair.2.unpair.2) (Nat.clog 2 q.unpair.1.unpair.2)

theorem inner_at (T : Machine) (L A m d : ℕ) :
    inner T (code4 L A m d) = chosen T L m d A := by sorry

theorem inner_print (ht : Printed T) : Printed (inner T) := by sorry

theorem decode_size {w : ℕ → ℕ} (C : ∀ x, Circuit (w x)) (hl : Small l) (hf : Fast f)
    (hb : ∀ x, f x ≤ l x + (C x).length) :
    Writes (charge parameters C) (query parameters) (fun x => code (Ix.mk (f x.1))) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pull back the uniform printer along a parameter conversion paid from its actual gate count. -/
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

open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open RowHalvingPrint (small_clog binaryPair_fast)
open Polynomial (X eval_X eval_add)
open TMPlaceCore (fast_unsigned)
variable {l z b : ℕ → ℕ}

theorem pull {w : ℕ → ℕ} {C : ∀ i, Circuit (w i)}
    (hu : Uniform parameters w C) (r : ℕ → ℕ)
    (hs : Writes (charge parameters (fun x => C (r x))) (query parameters)
      (fun x => code (r x.1))) :
    Uniform parameters (fun x => w (r x)) (fun x => C (r x)) := by sorry

theorem code4_fast :
    Fast (fun x : Ix × Ix × Ix × Ix => code4 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val) := by sorry

end FourierSchur.RecursiveCompiler.Roll

end
end
