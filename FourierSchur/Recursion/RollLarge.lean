import FourierSchur.Recursion.RollWord

-- Recursive Compiler Roll Large
section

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

theorem convert_floor (hm : 1≤m) : m ≤ (Visits.convert hm).length := by
  have hn : 0<RowExtensionPrinter.dim (m+1) := Nat.clog_pos (by decide) (by omega)
  have hh : m ≤ Visits.block m :=
    (Nat.le_mul_of_pos_right m hn).trans (Nat.le_add_left _ _)
  have he : m ≤ Visits.pairSize m := hh.trans (Nat.le_add_right _ _)
  unfold Visits.convert wireBridge
  rw [bridge_length _ (Frames.pos hm)]
  exact he.trans (Nat.le_add_left _ _)

theorem left_length (E F : Cell) : E.2.length ≤ (chain E F).2.length := by
  rw [chain_length]
  exact Nat.le_add_right _ _

theorem split_floor (T : Machine) (L u : ℕ) (hd : 1≤d) (E F : Cell) :
    m ≤ (Tree.split T L m m d u E F).2.length := by
  have h : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m hd)
  rw [Tree.split]
  rw [h,Branch.fork,Branch.branch,Branch.prepare,Branch.pairPath,Visits.route]
  apply le_trans _ (left_length ..)
  apply le_trans _ (left_length ..)
  apply le_trans _ (left_length ..)
  apply le_trans _ (left_length ..)
  exact (Nat.le_max_right 1 m).trans (convert_floor (Direct.guard_pos m))

theorem successor (T : Machine) (L m A j s w : ℕ) :
    Tree.compile T L m A (j+1) s w =
    if s ≤ (L^5)^2 then Splice.leaf (job L (min m (s*w)) s w A 0)
    else
      let u := Encoding.up s 2
      let p := s-u+2*Encoding.up u (L^5)
      let v := RowRecursionPrice.width (min m (s*w)) u w
      let E := Tree.compile T L m A j (max u w) (min u w)
      let F := Tree.compile T L m A j (max p v) (min p v)
      Tree.split T L m s w u (Tree.turn T L m A u w E) (Tree.turn T L m A p v F) := rfl

theorem compile_floor (T : Machine) (A j : ℕ) (hd : 1≤d) (hs : ¬ m≤(L^5)^2) :
    m ≤ (Tree.compile T L m A (j+1) m d).2.length := by
  rw [successor,if_neg hs]
  exact split_floor T L _ hd _ _

theorem output_floor (T : Machine) (A : ℕ) (h : usable L m d) :
    m ≤ (L^5)^4 + (chosen T L m d A).2.length := by
  by_cases hs : m≤(L^5)^4
  · exact hs.trans (Nat.le_add_right _ _)
  obtain ⟨hl,hd,hw,_⟩ := (usable_iff ..).mp h
  have hu : (L^5)^2 ≤ (L^5)^4 :=
    Nat.pow_le_pow_right (by positivity) (by decide)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 12*L≠0 by omega)
  refine le_trans (b:=(chosen T L m d A).2.length) ?_ (Nat.le_add_left _ _)
  rw [chosen,if_pos h,Tree.circuit]
  rw [if_neg hs,Splice.close,Splice.terminal]
  apply le_trans _ (left_length ..)
  rw [hj]
  exact compile_floor T A j hd (by omega)

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Read
section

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
    inner T (code4 L A m d) = chosen T L m d A := by
  simp only [inner,code4,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem inner_print (ht : Printed T) : Printed (inner T) := by
  have a := TMPair.unpair.comp TMPair.unpair.fst
  have b := TMPair.unpair.comp TMPair.unpair.snd
  exact print ht (small_clog.comp a.fst) (small_clog.comp b.fst) (small_clog.comp b.snd)
    (small_clog.comp a.snd)

theorem decode_size {w : ℕ → ℕ} (C : ∀ x, Circuit (w x)) (hl : Small l) (hf : Fast f)
    (hb : ∀ x, f x ≤ l x + (C x).length) :
    Writes (charge parameters C) (query parameters) (fun x => code (Ix.mk (f x.1))) := by
  have hi := binary_k C
  have hs : Writes (charge parameters C) (query parameters) (fun x => code (Ix.mk (l x.1))) :=
    Fast.apply hl (u:=Prod.fst) hi
  obtain ⟨P,hP⟩ := hs.output_bound
  apply EffectiveLibraryArithmetic.decode (n:=fun x : ℕ × ℕ => f x.1)
    ((fast_unsigned.comp hf).apply (u:=Prod.fst) hi) (P+X)
  intro x
  have h : l x.1 ≤ P.eval (charge parameters C x) := by
    rw [← show size (Ix.mk (l x.1)) = l x.1 from size_ix _]
    exact hP x
  rw [eval_add,eval_X]
  exact (hb x.1).trans (Nat.add_le_add h (by unfold charge;omega))

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Packed
section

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
    Uniform parameters (fun x => w (r x)) (fun x => C (r x)) := by
  let D := fun x => C (r x)
  let g : ℕ × ℕ → ℕ × ℕ := fun x => (r x.1,x.2)
  have hp : Writes (charge parameters D) (query parameters) (fun x => unsigned x.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters D)
    simpa only [query_eq,TMParse.rest_unsigned] using h
  have hq : Writes (charge parameters D) (query parameters)
      (fun x => query parameters (g x)) := by
    simp only [query_eq,g]
    exact (fast_unsigned.apply (u:=fun x : ℕ × ℕ => r x.1) hs).append hp
  obtain ⟨P,hP⟩ := hq.output_bound
  obtain ⟨y,hw,hy⟩ := (uniform_iff _ _).mp hu
  apply (uniform_iff _ D).mpr
  refine ⟨fun x => y (g x),hq.trans (hw.reindex g (X+P) ?_), fun x => hy (g x)⟩
  intro x
  have hi := hP x
  simp only [query,List.length_append,List.length_map,g] at hi
  simp only [charge,g,D,eval_add,eval_X] at hi ⊢
  omega

theorem code4_fast :
    Fast (fun x : Ix × Ix × Ix × Ix => code4 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val) := by
  have h := fast_id (α:=Ix × Ix × Ix × Ix)
  exact binaryPair_fast (binaryPair_fast (A2TMSqrt.power (Small.of_fast h.fst))
    (A2TMSqrt.power (Small.of_fast h.snd.fst)))
    (binaryPair_fast (A2TMSqrt.power (Small.of_fast h.snd.snd.fst))
      (A2TMSqrt.power (Small.of_fast h.snd.snd.snd)))

end FourierSchur.RecursiveCompiler.Roll

end
end
