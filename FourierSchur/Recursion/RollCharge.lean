import FourierSchur.Recursion.RollLabels

-- Recursive Compiler Roll Charge
section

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
    upOffset o (row L m s w) ≤ o+stride m ∧ downOffset o (row L m s w) ≤ o+stride m := by
  let z := max 1 (parent (row L m s w))
  have e : parent (row L m s w) = min m (s*w) := by
    simp only [parent,RowExtension.Integrated.fields,row,Insertion.timestamp,
      InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  have a : z≤m := max_le hm (e.trans_le (min_le_left ..))
  have b : RowRecursionPrint.bits z ≤ m := Nat.clog_le_of_le_pow
    ((Nat.succ_le_succ a).trans Nat.lt_two_pow_self)
  have h : RowExtensionPrinter.Stage.header z ≤ stride m :=
    (Direct.header_cost (Direct.guard_pos _) 0 0).1.trans
      (Nat.mul_le_mul_left 6 (Nat.mul_le_mul a (Nat.pow_le_pow_left (Nat.succ_le_succ b) 3)))
  refine ⟨Nat.add_le_add_left (le_trans ?_ h) o,Nat.add_le_add_left h o⟩
  exact Nat.le_add_left _ _

theorem one_mark (hi : i≤16) (ho : o≤O) (hs : s≤m) (hw : w≤m) :
    mass [((i,o,s,w) : Mark)] ≤ slot m O := by
  have f (z : ℕ) : size z ≤ z := TMRequest.size_bound _ _ Nat.lt_two_pow_self
  rw [mass_single,size_pair,size_pair,size_pair]
  unfold slot
  have := f i
  have := f o
  have := f s
  have := f w
  omega

theorem fixed_mark (hi : i<16) (ho : o≤O) (hs : s≤m) (hw : w≤m) (L k : ℕ) :
    mass (sweep (step L m) k [(i,o,s,w)]) ≤ slot m O := by
  rw [freeze (g:=step L m) (x:=(i,o,s,w)) (by simp only [step,if_neg hi.ne])]
  exact one_mark hi.le ho hs hw

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Pay
section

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
    cost L m k (ts++us) = cost L m k ts + cost L m k us := by
  rw [cost,spread,mass_append]
  rfl

theorem spin_cost (ho : o≤O) (hs : s≤m) (hw : w≤m) (L k : ℕ) :
    cost L m k (spin o s w) ≤
      cost L m k [pending o (max s w) (min s w)] + 4*slot m O := by
  by_cases h : s<w
  · have e : spin o s w = [(3,o,s,w)] ++ [pending o w s] ++ [(4,o,s,w)] ++
        [(5,o,s,w)] ++ [(6,o,s,w)] := by rw [spin,if_pos h];rfl
    have f (i : ℕ) (hi : i<16) : cost L m k [(i,o,s,w)] ≤ slot m O :=
      fixed_mark hi ho hs hw L k
    rw [e,cost_cat,cost_cat,cost_cat,cost_cat,max_eq_right h.le,min_eq_left h.le]
    have := f 3 (by decide)
    have := f 4 (by decide)
    have := f 5 (by decide)
    have := f 6 (by decide)
    omega
  · rw [spin,if_neg h,max_eq_left (le_of_not_gt h),min_eq_right (le_of_not_gt h)]
    exact Nat.le_add_right ..

theorem group_cost (ho : o≤O) (ha : a≤O) (hb : b≤O)
    (hs : s≤m) (hw : w≤m) (hu : u≤m) (hr : r≤m) (hv : v≤m) (L k : ℕ) :
    cost L m k (group o s w u v r a b) ≤
      cost L m k [pending a (max u w) (min u w)] +
      cost L m k [pending b (max r v) (min r v)] + block m O := by
  have q (j i : ℕ) (hi : i<16) (hj : j≤O) : cost L m k [(i,j,s,w)] ≤ slot m O :=
    fixed_mark hi hj hs hw L k
  have z : group o s w u v r a b =
      ([(7,o,s,w)] ++ [(8,a,s,w)]) ++ spin a u w ++
      ([(9,o,s,w)] ++ [(10,o,s,w)] ++ [(11,o,s,w)] ++ [(12,o,s,w)] ++ [(13,b,s,w)]) ++
      spin b r v ++ ([(14,o,s,w)] ++ [(15,o,s,w)]) := rfl
  simp only [z,cost_cat]
  have := spin_cost ha hu hw L k
  have := spin_cost hb hr hv L k
  have := q _ 7 (by decide) ho
  have := q _ 8 (by decide) ha
  have := q _ 9 (by decide) ho
  have := q _ 10 (by decide) ho
  have := q _ 11 (by decide) ho
  have := q _ 12 (by decide) ho
  have := q _ 13 (by decide) hb
  have := q _ 14 (by decide) ho
  have := q _ 15 (by decide) ho
  unfold block
  omega

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Level
section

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
    cost L m (k+1) [pending o s w] = cost L m k (expand L m o s w) := by
  rw [cost,RecursionNodePrint.first]
  simp only [step,pending,if_true,cost]

theorem plan_bound (pl : Plan (L^5) m d j s w B)
    (ho : o+j*stride m ≤ O) (hk : k≤j) :
    cost L m k [pending o s w] ≤ (sites L m j s w).length * block m O := by
  induction pl generalizing k o with
  | @leaf j s w hv hw hm hd hs =>
    have a : o≤O := by omega
    rw [sites,if_pos hs,List.length_singleton,one_mul]
    have f : slot m O ≤ block m O := Nat.le_mul_of_pos_left _ (by decide)
    refine le_trans ?_ f
    cases k with
    | zero => exact one_mark (le_refl _) a hm (hw.trans hm)
    | succ k =>
      rw [step_cost,expand,if_pos hs]
      exact fixed_mark (by decide) a hm (hw.trans hm) L k
  | @node j s w u r v a b hw hor hm hd hs hu hr hv hc upper lower iha ihb =>
    have f : o≤O := by omega
    have h₁ := hc.upper
    have h₂ := hc.lower
    have h₃ := hc.width
    rw [sites,if_neg (not_le.mpr hs)]
    dsimp only
    rw [← hu,← hr,← hv]
    simp only [List.length_append,List.length_singleton,Nat.add_mul,one_mul]
    cases k with
    | zero =>
      have q : cost L m 0 [pending o s w] ≤ slot m O :=
        one_mark (le_refl _) f hm (hor.trans hm)
      unfold block
      omega
    | succ k =>
      rw [step_cost,expand,if_neg (not_le.mpr hs)]
      dsimp only [width]
      rw [← hu,← hr,← hv]
      let q := row L m s w
      have hM : 1≤m := hw.trans_le (hor.trans hm)
      obtain ⟨l,g⟩ := offsets hM L o s w
      rw [Nat.succ_mul] at ho
      have ha : upOffset o q + j*stride m ≤ O := by unfold q;omega
      have hb : downOffset o q + j*stride m ≤ O := by unfold q;omega
      have u₁ := iha ha (Nat.le_of_succ_le_succ hk)
      have u₂ := ihb hb (Nat.le_of_succ_le_succ hk)
      refine (group_cost f (by unfold q at ha;omega) (by unfold q at hb;omega)
        hm (hor.trans hm) (by omega) (by omega) (by omega) L k).trans ?_
      unfold q at u₁ u₂
      omega

end FourierSchur.RecursiveCompiler.Roll

end
end

-- Recursive Compiler Roll Length
section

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
    cost L m k (seed L m d) ≤ (factor L*m+1)*block (m+d) (12*L*stride m) := by
  let O := 12*L*stride m
  have a : slot m O ≤ block (m+d) O := by unfold block slot; omega
  have b : block m O ≤ block (m+d) O := by unfold block slot; omega
  have c : block (m+d) O ≤ (factor L*m+1)*block (m+d) O :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold seed
  by_cases hu : usable L m d
  · rw [if_pos hu]
    obtain ⟨hl,hd,hm,hf⟩ := (usable_iff ..).mp hu
    by_cases h : m≤(L^5)^4
    · rw [if_pos h]
      exact (fixed_mark (by decide) (Nat.zero_le O) le_rfl hm L k).trans (a.trans c)
    · have hb : 16≤L^5 := (by decide : 16≤4^5).trans (Nat.pow_le_pow_left (by omega : 4≤L) _)
      obtain ⟨z,pl⟩ := Encoding.plan_exists hb hd hm le_rfl le_rfl
        (Encoding.logarithmic_depth (by omega) hm hf)
      have hc := count_sites (by omega : 4≤L) hd hm hf
      rw [program,if_neg h,List.length_append,List.length_singleton] at hc
      rw [if_neg h,cost_cat]
      have f := plan_bound pl (by rw [Nat.zero_add] : 0+12*L*stride m ≤ O) hk
      have g := fixed_mark (i:=2) (by decide) (Nat.zero_le O) le_rfl hm L k
      refine (Nat.add_le_add (f.trans (Nat.mul_le_mul_left _ b)) (g.trans a)).trans ?_
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (hc.trans (Nat.le_succ _))
  · rw [if_neg hu,cost,freeze (g:=step L m) (x:=(0,0,m,d)) (by simp [step])]
    exact (one_mark (by decide) (Nat.zero_le O) (Nat.le_add_right m d)
      (Nat.le_add_left d m)).trans (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<18)) c)

end FourierSchur.RecursiveCompiler.Roll

end
end
