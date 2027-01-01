import FourierSchur.Recursion.RollMachine

-- Recursive Compiler Roll Labels
section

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
    order L m A j (ts++us) = order L m A j ts ++ order L m A j us := by
  rw [order,spread,List.map_append]
  rfl

theorem stays {i : ℕ} (hi : i≠16) (L m A j o s w : ℕ) :
    order L m A j [(i,o,s,w)] = [emit L m A (i,o,s,w)] := by
  have h : step L m (i,o,s,w) = [(i,o,s,w)] := by simp only [step,if_neg hi]
  rw [order,freeze h]
  rfl

theorem rotation (L m A j o s w : ℕ) :
    order L m A j (spin o s w) = visitTurn L m A s w o
      (order L m A j [pending o (max s w) (min s w)]) := by
  by_cases h : s<w
  · have e : spin o s w = [((3:ℕ),o,s,w)] ++ [pending o w s] ++ [(4,o,s,w)] ++
        [(5,o,s,w)] ++ [(6,o,s,w)] := by rw [spin,if_pos h];rfl
    rw [e,append,append,append,append,stays (i:=3) (by decide),stays (i:=4) (by decide),
      stays (i:=5) (by decide),stays (i:=6) (by decide),max_eq_right h.le,min_eq_left h.le,
      visitTurn,if_pos h]
    rfl
  · simp only [spin,visitTurn,if_neg h,max_eq_left (le_of_not_gt h),min_eq_right (le_of_not_gt h)]

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Route
section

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
    order L m A j [(i,o,s,w)] = [key o i (row L m s w)] := by
  rw [stays hi]
  simp only [emit,if_neg (not_lt.mpr hj)]

theorem splice (L m A j o s w u v r : ℕ) :
    let q := row L m s w
    let a := upOffset o q
    let b := downOffset o q
    order L m A j (group o s w u v r a b) =
      rowJobs o q (order L m A j (spin a u w)) (order L m A j (spin b r v)) := by
  intro q a b
  have z : group o s w u v r a b =
      ([(7,o,s,w)] ++ (([(8,a,s,w)] ++ spin a u w) ++ [(9,o,s,w)])) ++
      ([(10,o,s,w)] ++ (([(11,o,s,w)] ++ ([(12,o,s,w)] ++
        (([(13,b,s,w)] ++ spin b r v) ++ [(14,o,s,w)]))) ++ [(15,o,s,w)])) := by
    simp only [group,List.append_assoc,List.cons_append,List.nil_append]
  rw [z]
  simp only [append,constant_row (i:=7) (by decide) (by decide),
    constant_row (i:=8) (by decide) (by decide),
    constant_row (i:=9) (by decide) (by decide),
    constant_row (i:=10) (by decide) (by decide),
    constant_row (i:=11) (by decide) (by decide),
    constant_row (i:=12) (by decide) (by decide),
    constant_row (i:=13) (by decide) (by decide),
    constant_row (i:=14) (by decide) (by decide),
    constant_row (i:=15) (by decide) (by decide)]
  rfl

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Tree
section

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
    order L m A (j+1) [pending o s w] = order L m A j (expand L m o s w) := by
  rw [order,RecursionNodePrint.first]
  simp only [step,pending,if_true,order]

theorem tree (T : Machine) (A : ℕ) (pl : Plan (L^5) m d j s w a) (o : ℕ) :
    Feeds (machine T) (order L m A j [pending o s w]) o (Tree.compile T L m A j s w) := by
  induction pl generalizing o with
  | @leaf j s w hv ho hm hw hs =>
    rw [next,expand,if_pos hs,stays (by decide)]
    simp only [Tree.compile,if_pos hs]
    exact fragment (T:=T) (i:=1) (f:=Splice.leaf) rfl o (job L (min m (s*w)) s w A 0)
  | @node j s w u r v a b hv ho hm hw hs hu hr hv' hc upper lower iha ihb =>
    subst u r v
    rw [next,expand,if_neg (not_le.mpr hs)]
    dsimp only
    rw [splice]
    simp only [rotation,Tree.compile,if_neg (not_le.mpr hs)]
    apply split_feed
    · exact at_turn (iha _) _ _ _ _ _
    · exact at_turn (ihb _) _ _ _ _ _

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Root
section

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
    Feeds (machine T) (listing L m d A) 0 (chosen T L m d A) := by
  unfold listing seed chosen
  by_cases hu : usable L m d
  · rw [if_pos hu,if_pos hu]
    obtain ⟨hl,hd,hm,hf⟩ := (usable_iff ..).mp hu
    have k : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m hd)
    by_cases h : m≤(L^5)^4
    · rw [if_pos h,stays (by decide),Tree.circuit]
      simp only [emit,if_pos h,if_pos (by decide : 0<7),k]
      exact fragment (T:=T) (i:=0) (f:=(fun q => undo (Splice.small q))) rfl 0 (job L m m d A 0)
    · have hb : 16≤L^5 := (by decide : 16≤4^5).trans (Nat.pow_le_pow_left (by omega : 4≤L) _)
      obtain ⟨a,pl⟩ := Encoding.plan_exists hb hd hm le_rfl le_rfl
        (Encoding.logarithmic_depth (by omega) hm hf)
      rw [if_neg h,append,stays (i:=2) (by decide),Tree.circuit]
      simp only [emit,if_neg h,if_pos (by decide : 2<7),k]
      exact (tree T A pl 0).seq (fragment (T:=T) (i:=2) (f:=(fun q => undo (Permutation.device T q))) rfl 0 (job L m m d A 0))
  · rw [if_neg hu,if_neg hu,stays (by decide)]
    exact fragment (T:=T) (i:=0) (f:=(fun q => undo (Splice.small q))) rfl 0 (job L (min m (m*d)) m d A 0)

end FourierSchur.RecursiveCompiler.Roll

end
end
