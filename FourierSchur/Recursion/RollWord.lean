import FourierSchur.Recursion.RollCharge

-- Recursive Compiler Roll Word
section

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
    Fast (fun x => Rows.mk [(i,x' x,y' x,z' x)]) :=
  single_fast ((fast_const i).pair (ho.pair (hs.pair hw)))

theorem spin_fast (ho : Fast x') (hs : Fast y') (hw : Fast z') :
    Fast (fun x => Rows.mk (spin (x' x) (y' x) (z' x))) := by
  simp only [spin,apply_ite Rows.mk]
  exact A2TM.choose (nat_lt.comp (hs.pair hw))
    (append_fast (stamp 3 ho hs hw) (append_fast (stamp 16 ho hw hs)
      (append_fast (stamp 4 ho hs hw) (append_fast (stamp 5 ho hs hw) (stamp 6 ho hs hw)))))
    (stamp 16 ho hs hw)

theorem group_fast (ho : Fast x') (hs : Fast y') (hw : Fast z')
    (hu : Fast u') (hv : Fast v') (hr : Fast r') (ha : Fast a') (hb : Fast b') :
    Fast (fun x => Rows.mk (group (x' x) (y' x) (z' x) (u' x) (v' x) (r' x) (a' x) (b' x))) :=
  append_fast (append_fast (append_fast (append_fast
    (append_fast (stamp 7 ho hs hw) (stamp 8 ha hs hw)) (spin_fast ha hu hw))
    (append_fast (stamp 9 ho hs hw) (append_fast (stamp 10 ho hs hw)
      (append_fast (stamp 11 ho hs hw) (append_fast (stamp 12 ho hs hw) (stamp 13 hb hs hw))))))
    (spin_fast hb hr hv)) (append_fast (stamp 14 ho hs hw) (stamp 15 ho hs hw))

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Step
section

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
    Fast (fun x => Rows.mk (expand (l x) (q x) (x' x) (y' x) (z' x))) := by
  have hB := npow hl 5
  have hu := up_fast hs (fast_const 2)
  have hr := nplus (nat_sub.comp (hs.pair hu)) (nprod (fast_const 2) (up_fast hu hB))
  have hM := least_fast hm (nprod hs hw)
  have hv := least_fast hw (up_fast (nprod (fast_const 2) hM) hu)
  have hz := max_fast (fast_const 1) hM
  have ha := nplus ho ((pairSize_fast (fast_id (α:=ℕ))).comp hz)
  have hb := nplus ho ((header_fast (fast_id (α:=ℕ))).comp hz)
  have e (L m s w : ℕ) : parent (row L m s w) = min m (s*w) := by
    simp only [parent,RowExtension.Integrated.fields,row,Insertion.timestamp,
      InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  simp only [expand,upOffset,downOffset,e,apply_ite Rows.mk]
  exact A2TM.choose (nat_le.comp (hs.pair (npow hB 2))) (stamp 1 ho hs hw)
    (group_fast ho hs hw hu hv hr ha hb)

theorem step_fast (hl : Fast l) (hm : Fast q) {f : α → Mark} (hf : Fast f) :
    Fast (fun x => Rows.mk (step (l x) (q x) (f x))) := by
  simp only [step,apply_ite Rows.mk]
  exact A2TM.choose (nat_eq.comp (hf.fst.pair (fast_const 16)))
    (expand_fast hl hm hf.snd.fst hf.snd.snd.fst hf.snd.snd.snd) (single_fast hf)

theorem seed_fast (hl : Small l) (hm : Fast q) (hw : Fast z') :
    Fast (fun x => Rows.mk (seed (l x) (q x) (z' x))) := by
  have ha := stamp 0 (fast_const 0) hm hw
  have hb := append_fast (stamp 16 (fast_const 0) hm hw) (stamp 2 (fast_const 0) hm hw)
  simp only [seed,apply_ite Rows.mk]
  exact (RecursionNodePrint.usable_fast hl hm hw).branch
    (A2TM.choose (nat_le.comp (hm.pair (npow (npow hl.binary 5) 4))) ha hb) ha

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Map
section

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
    Fast (fun x => emit (l x) (q x) (a' x) (f x)) := by
  have ho := hf.snd.fst
  have hs := hf.snd.snd.fst
  have hw := hf.snd.snd.snd
  have hM := least_fast hm (nprod hs hw)
  have hh : Fast (fun x => 2^(l x^2) : α → ℕ) := by
    simpa only [pow_two] using A2TMSqrt.power (hl.mul hl)
  have hu := up_fast hs (fast_const 2)
  exact binaryPair_fast ho (binaryPair_fast hf.fst
    (A2TM.choose (nat_lt.comp (hf.fst.pair (fast_const 7)))
      (PermutationNetwork.job_fast hl hM hs hw ha (fast_const 0))
      (InteractionLayerNext.Rows.pack_fast hh hl.binary hM hu hs hw)))

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Tree Fast
section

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
      (12*x.1.val) (seed x.1.val x.2.1.val x.2.2.val))) := by
  have hf := fast_id (α:=Header)
  have hl := Small.of_fast hf.fst
  have hm := Small.of_fast hf.snd.fst
  have hw := Small.of_fast hf.snd.snd
  have hg := fast_id (α:=Header × Mark)
  have hv := step_fast (hl.binary.comp hg.fst) (hm.binary.comp hg.fst) hg.snd
  let P : Polynomial ℕ := (5185*X^2*X+1)*(18*(128*(X+X+1+12*X*(6*(X*(X+1)^3)))))
  refine sweep_fast (d:=fun x : Header => 12*x.1.val)
    (start:=fun x => seed x.1.val x.2.1.val x.2.2.val)
    (g:=fun x => step x.1.val x.2.1.val)
    ((Small.const 12).mul hl) (seed_fast hl hm.binary hw.binary) hv P ?_
  intro x k hk
  refine (seed_bound x.2.1.val x.2.2.val hk).trans ?_
  have hs : size x = 2*x.1.val+1+(2*x.2.1.val+1+x.2.2.val) := by
    obtain ⟨a,b,c⟩ := x
    simp only [size_pair,size_ix]
  have hy : x.1.val ≤ size x := by omega
  have hz : x.2.1.val ≤ size x := by omega
  have hd : x.2.2.val ≤ size x := by omega
  simp only [P,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one,RecursionNode.factor,
    block,slot,stride]
  gcongr

theorem substitute {f : ℕ → ℕ → ℕ → List Mark}
    (h : Fast (fun x : Header => Rows.mk (f x.1.val x.2.1.val x.2.2.val)))
    (hl : Small l) (hm : Small q) (hw : Small z') :
    Fast (fun x => Rows.mk (f (l x) (q x) (z' x))) :=
  h.comp (Fast.pair hl (Fast.pair hm hw))

theorem map_list {p : α → List Mark} {e : α → Mark → ℕ}
    (hp : Fast (fun x => Rows.mk (p x)))
    (he : Fast (fun x : α × Mark => e x.1 x.2)) :
    Fast (fun x => Rows.mk ((p x).map (e x))) :=
  (fast_map he).comp ((fast_id (α:=α)).pair hp)

theorem listing_fast (hl : Small l) (hm : Small q) (hw : Small z') (ha : Small a') :
    Fast (fun x => Rows.mk (listing (l x) (q x) (z' x) (a' x))) := by
  have hf := fast_id (α:=α × Mark)
  exact map_list (p:=fun x => sweep (step (l x) (q x)) (12*l x) (seed (l x) (q x) (z' x)))
    (e:=fun x => emit (l x) (q x) (a' x))
    (substitute (f:=fun t n w => sweep (step t n) (12*t) (seed t n w)) header_fast hl hm hw)
    (emit_fast (hl.comp hf.fst) (hm.binary.comp hf.fst) (ha.comp hf.fst) hf.snd)

theorem print {L m d A : ℕ → ℕ} (ht : Printed T)
    (hl : Small L) (hm : Small m) (hd : Small d) (ha : Small A) :
    Printed (fun x => chosen T (L x) (m x) (d x) (A x)) :=
  generate (machine_print ht) (listing_fast hl hm hd ha) (fun _ => root T _ _ _ _)

end FourierSchur.RecursiveCompiler.Roll

end
end
