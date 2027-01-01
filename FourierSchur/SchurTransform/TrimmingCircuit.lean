import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.RepresentationTheory.TableauTransposition
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import Mathlib.Algebra.BigOperators.Fin
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.Interactions.CollectiveOperators
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Interactions.PhaseLogCalls
import Mathlib.Analysis.SpecialFunctions.Log.Base
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import FourierSchur.RepresentationTheory.UnitaryBranching
import FourierSchur.HarmonicAnalysis.HaarDesign
import Mathlib.Analysis.Real.Pi.Bounds
import FourierSchur.Arithmetic.FisherSampling

-- Schur Trim Route
section

/-! # Lemma 3.1. Forward and backward Boolean label circuits -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SchurTrim
open BitCircuit RoutingCircuit
open LabelConversion (Record Packed pack_cost_zero unpack_cost_zero)
open GateBounds (bits)

variable {n d s : ℕ} {X A B : Type} [Encoding A] [Encoding B]

theorem expressed {a : X → A} {f g : X → B} (h : From a f s) (e : ∀ x, f x = g x) :
    From a g s := by
  rw [← funext e]
  exact h

variable [NeZero n] [NeZero d]

omit [NeZero n] [NeZero d] in
theorem padded_raw : From (@padded n d) high 0 :=
  (From.self (@padded n d)).snd.fst.map (unpack_cost_zero _ _)

omit [NeZero n] [NeZero d] in
theorem padded_tab : From (@padded n d) tab 0 :=
  (From.self (@padded n d)).snd.snd.map (unpack_cost_zero _ _)

omit [NeZero d] in
theorem unpack (hn : 2 ≤ n) :
    From (@padded n d) flat (3100*factor n d) := by
  have hf : From (@padded n d) flag (n*(100*size n d)) := by
    apply From.tab
    intro i
    exact (((padded_raw.get i).snd).map (fresh d n)).weaken (by unfold size; omega)
  have h := RefineSort.pass (show 0 < n by omega)
    (show Compare Bool 1 from HasCost.binary (fun a b => decide (b < a))) flag (@high n d)
  simp only [restore] at h
  have ht := sort_le (d:=d) (b:=width (Record n (d+n))) (a:=width Bool) (p:=1)
    hn (by unfold size; omega) (by change 1 ≤ _; unfold size; omega)
    (by change bits n+bits n+bits (d+n) ≤ _; unfold size; omega)
  exact ((padded_raw.pair hf).trans h).weaken (by linarith [local_le n d])

theorem trim_record (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then ((flat x i).1,clip d n (flat x i).2) else ((0,0),0)) =
      records x i := by
  by_cases hi : i.val < x.1.val
  · rw [if_pos hi,records,dif_pos hi,read_old x i hi]
    simp [clip]
  · rw [if_neg hi,records,dif_neg hi]

omit [NeZero d] in
theorem trim_position (x : Label n d) (i : Fin n) :
    (if i.val < x.1.val then tab x i else (0,0)) = positions x i := by
  by_cases hi : i.val < x.1.val
  · rw [if_pos hi,positions,dif_pos hi,tab_old x i hi]
  · rw [if_neg hi,positions,dif_neg hi]

theorem shrink :
    From (fun x : Label n d => (x.1,flat x)) records (n*(100*size n d)) := by
  let a := fun x : Label n d => (x.1,flat x)
  have h := From.self a
  apply From.tab
  intro i
  have z := choose (before i h.fst) ((h.snd.get i).fst.pair
    ((h.snd.get i).snd.map (clip_cost (n:=n) (d:=d)))) (constant a (((0,0),0) : Record n d))
  simp only [decide_eq_true_eq] at z
  refine (expressed z (fun x => trim_record x i)).weaken ?_
  change _ + (bits n+bits n+bits d)*3 ≤ _
  unfold size
  omega

omit [NeZero d] in
theorem shrink_tab :
    From (@padded n d) positions (n*(100*size n d)) := by
  apply From.tab
  intro i
  have z := choose (before i (From.self (@padded n d)).fst) (padded_tab.get i)
    (constant _ ((0,0) : Fin n × Fin n))
  change From _ (fun x => if decide (i.val < (padded x).1.val) then tab x i else (0,0)) _ at z
  simp only [decide_eq_true_eq] at z
  refine (expressed z (fun x => trim_position x i)).weaken ?_
  change _ + (bits n+bits n)*3 ≤ _
  unfold size
  omega

theorem forward (hn : 2 ≤ n) :
    From (@padded n d) out (3300*factor n d) := by
  have a := (From.self (@padded n d)).fst
  have f := ((a.pair (unpack hn)).trans shrink).map (pack_cost_zero _ _)
  have g := (shrink_tab (n:=n) (d:=d)).map (pack_cost_zero _ _)
  exact (a.pair (f.pair g)).weaken (by linarith [local_le n d])

theorem out_records : From (@out n d _ _) records 0 :=
  (From.self (@out n d _ _)).snd.fst.map (unpack_cost_zero _ _)

theorem out_positions : From (@out n d _ _) positions 0 :=
  (From.self (@out n d _ _)).snd.snd.map (unpack_cost_zero _ _)

theorem out_rows : From (@out n d _ _) rows 0 :=
  From.wires (fun i => (out_records.get i).fst.fst)

theorem get_addr (hn : 2 ≤ n) :
    From (@out n d _ _) (fun x i => addr x i) (6100*factor n d) := by
  let u : Label n d → Fin n → Fin n := fun _ i => i
  have h := RefineSort.undo (show 0 < n by omega) (fin_compare n) (@rows n d _ _) u
  simp only [insert,Equiv.symm_symm] at h
  have h₁ := sort_le (d:=d) (b:=width (Fin n)) (a:=width (Fin n)) (p:=4*bits n+5)
    hn (by unfold size; omega) (by change bits n ≤ _; unfold size; omega)
    (by change bits n ≤ _; unfold size; omega)
  have h₂ := sort_le (d:=d) (b:=width (Fin n)) (a:=bits (n+1)) (p:=4*bits (n+1)+5)
    hn (by unfold size; omega) (by unfold size; omega) (by change bits n ≤ _; unfold size; omega)
  have h₃ : 1 ≤ factor n d :=
    (Nat.mul_pos (by omega : 0 < n) (by unfold size; omega : 0 < size n d)).trans_le
      (linear_le n d)
  have hv : From (@out n d _ _) u 2 := constant _ (fun i => i)
  refine ((hv.pair out_rows).trans h).weaken ?_
  unfold bits at *
  linarith

def bundle (x : Label n d) := (out x, fun i => addr x i)

theorem bundle_records : From (@bundle n d _ _) records 0 :=
  (From.self (@bundle n d _ _)).fst.trans out_records

theorem bundle_positions : From (@bundle n d _ _) positions 0 :=
  (From.self (@bundle n d _ _)).fst.trans out_positions

theorem grow :
    From (@bundle n d _ _) flat (n*(100*size n d)) := by
  have h := From.self (@bundle n d _ _)
  apply From.tab
  intro i
  have q := bundle_records (n:=n) (d:=d) |>.get i
  have u := q.fst.pair (q.snd.map (widen (Nat.le_add_right d n)))
  have z := choose (before i h.fst.fst) u
    (((constant _ (0:Fin n)).pair (h.snd.get i)).pair (constant _ (Fin.natAdd d i)))
  simp only [decide_eq_true_eq] at z
  refine (expressed z (fun x => restore_record x i)).weaken ?_
  change _ + (bits n+bits n+bits (d+n))*3 ≤ _
  unfold size
  omega

theorem grow_tab :
    From (@bundle n d _ _) tab (n*(100*size n d)) := by
  have h := From.self (@bundle n d _ _)
  apply From.tab
  intro i
  have z := choose (before i h.fst.fst) (bundle_positions.get i)
    ((constant _ (0:Fin n)).pair (h.snd.get i))
  simp only [decide_eq_true_eq] at z
  refine (expressed z (fun x => restore_position x i)).weaken ?_
  change _ + (bits n+bits n)*3 ≤ _
  unfold size
  omega

theorem recover (hn : 2 ≤ n) : From (@bundle n d _ _) high (3100*factor n d) := by
  have hf := RefineSort.pass (show 0 < n by omega) (fin_compare n) (@rows n d _ _) flat
  simp only [route] at hf
  have ht := sort_le (d:=d) (b:=width (Record n (d+n))) (a:=width (Fin n)) (p:=4*bits n+5)
    hn (by unfold size; omega) (by change bits n ≤ _; unfold size; omega)
    (by change bits n+bits n+bits (d+n) ≤ _; unfold size; omega)
  have r := (From.self (@bundle n d _ _)).fst.trans out_rows
  refine ((grow.pair r).trans hf).weaken ?_
  unfold bits at ht
  linarith [local_le n d]

theorem backward (hn : 2 ≤ n) : From (@out n d _ _) padded (9300*factor n d) := by
  have u : From (@out n d _ _) bundle (0+6100*factor n d) :=
    (From.self _).pair (get_addr hn)
  have f := (recover (n:=n) (d:=d) hn).map (pack_cost_zero _ _)
  have g := (grow_tab (n:=n) (d:=d)).map (pack_cost_zero _ _)
  have h := (From.self (@bundle n d _ _)).fst.fst
  exact (u.trans (h.pair (f.pair g))).weaken (by linarith [local_le n d])

end FourierSchur.SchurTrim

end
end

-- Fisher Lists
section

/-!
# Lemma 4.3. Independent distances and uniform image lists

This file identifies the product of independent distance alphabets
with the product of the list permutation groups. List images are stored
at absolute addresses. In each list, increasing address order agrees
with the list's own numbering.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher
open scoped Classical

variable {w : ℕ} (s : Word w → Word w)

abbrev Distances := ∀ i : Word w, {y : Word w // y ≤ gap i (s i)}

def distanceEquiv (hs : Boundaries s) : Distances s ≃ Choices s where
  toFun y := ⟨fun i => gap i (y i).val, by
    intro i
    have hy := (y i).property
    have hi := hs.1 i
    simp only [Fin.le_def,gap_val] at hy hi ⊢
    omega⟩
  invFun t i := ⟨gap i (t.val i),by
    have h := (t.property i).1
    simp only [Fin.le_def,gap_val] at h ⊢
    omega⟩
  left_inv := by
    intro y
    funext i
    exact Subtype.ext (gap_inverse ((y i).property.trans (gap_le i (s i))))
  right_inv := by
    intro t
    exact Subtype.ext (funext (fun i => gap_inverse (t.property i).2))

def permute (hs : Boundaries s) : Distances s ≃ Orders s :=
  (distanceEquiv s hs).trans (orderEquiv s hs)

theorem permute_apply (hs : Boundaries s) (y : Distances s) :
    (permute s hs y).val = block (reflect (fun i => (y i).val)) 0 (2^w) := by
  rfl

abbrev Fiber (r : Word w) := {i : Word w // s i = r}

def listSize (r : Word w) := Fintype.card (Fiber s r)

def numbering (r : Word w) : Fin (listSize s r) ≃o Fiber s r :=
  Fintype.orderIsoFinOfCardEq _ rfl

def restrictLists (p : Orders s) (r : Word w) : Equiv.Perm (Fiber s r) :=
  Equiv.subtypeEquiv p.val (fun i => by rw [p.property i])

def combineLists (p : ∀ r, Equiv.Perm (Fiber s r)) : Orders s :=
  ⟨(Equiv.sigmaFiberEquiv s).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv s)),
    fun i => (p (s i) ⟨i,rfl⟩).property⟩

def splitLists : Orders s ≃ (∀ r, Equiv.Perm (Fiber s r)) where
  toFun := restrictLists s
  invFun := combineLists s
  left_inv _ := Subtype.ext (Equiv.ext (fun _ => rfl))
  right_inv := by
    intro p
    funext r
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

abbrev ListOrders := ∀ r, Equiv.Perm (Fin (listSize s r))

def listEquiv : Orders s ≃ ListOrders s :=
  (splitLists s).trans (Equiv.piCongrRight (fun r => (numbering s r).toEquiv.symm.permCongr))

theorem image_address (p : Orders s) (r : Word w) (i : Fin (listSize s r)) :
    (numbering s r (listEquiv s p r i)).val = p.val (numbering s r i).val := by
  change (numbering s r ((numbering s r).symm (restrictLists s p r (numbering s r i)))).val = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem boundary_mono (hs : Boundaries s) : Monotone s := by
  intro i j hij
  rcases lt_or_ge i (s j) with h|h
  · exact (hs.1 i).trans h.le
  · exact (hs.2 j i h hij).le

theorem list_interval (hs : Boundaries s) (r : Word w)
    (i : Fiber s r) {j : Word w} (h₁ : r ≤ j) (h₂ : j ≤ i.val) : s j = r := by
  exact (hs.2 i.val j (i.property.symm ▸ h₁) h₂).trans i.property

theorem singleton_fixed (p : Orders s) (r : Word w) (hr : listSize s r ≤ 1)
    (i : Word w) (hi : s i = r) : p.val i = i := by
  have h := Fintype.card_le_one_iff_subsingleton.mp hr
  exact congrArg Subtype.val (h.elim
    (⟨p.val i,(p.property _).trans hi⟩ : Fiber s r) ⟨i,hi⟩)

theorem order_count : Fintype.card (Orders s) = ∏ r, (listSize s r).factorial := by
  rw [Fintype.card_congr (listEquiv s)]
  simp only [ListOrders,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin]

theorem distance_count (hs : Boundaries s) :
    Fintype.card (Distances s) = ∏ r, (listSize s r).factorial := by
  exact (Fintype.card_congr (permute s hs)).trans (order_count s)

theorem amplitude (hs : Boundaries s) :
    ((Real.sqrt (Fintype.card (Distances s)) : ℂ))⁻¹ =
      ∏ r, ((Real.sqrt (listSize s r).factorial : ℂ))⁻¹ := by
  rw [distance_count s hs,Nat.cast_prod,Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),
    Complex.ofReal_prod,Finset.prod_inv_distrib]

theorem uniform_lists (hs : Boundaries s) {V : Type} [AddCommMonoid V] [Module ℂ V]
    (v : Orders s → V) :
    ((Real.sqrt (Fintype.card (Distances s)) : ℂ))⁻¹ •
      (∑ y : Distances s, v (permute s hs y)) =
        (∏ r, ((Real.sqrt (listSize s r).factorial : ℂ))⁻¹) •
          (∑ p : ListOrders s, v ((listEquiv s).symm p)) := by
  rw [amplitude s hs,Equiv.sum_comp (permute s hs),Equiv.sum_comp (listEquiv s).symm]

end FourierSchur.Fisher

end
end

-- Fisher Registers
section

/-!
# Lemma 4.3. Wire formats for a simultaneous array of digit preparations
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.FisherParallel FourierSchur.NandCompiler FourierSchur.Model
open FourierSchur.UniformDigitPhase
namespace FourierSchur.Fisher

variable {w m n : ℕ}

abbrev Vec (w : ℕ) := Word w → Word w
abbrev Bundle (w m : ℕ) := Word w → Raw (w+w+w+m)

def row (m : ℕ) (x y : Word w) : Raw (w+w+w+m) := ⟨key x (widthFlag x) y (zeros m)⟩

def pack (m : ℕ) (xs ys : Vec w) : Bundle w m := fun i => row m (xs i) (ys i)

theorem raw_bits (w : ℕ) : HasCost (fun x : Word w => Raw.mk (bits x)) 0 := by
  refine HasCost.rewire (fun i : Fin w => ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word w).symm⟩) ?_
  intro x
  funext i
  exact SortedJoin.code_word _ _

theorem raw_flags (w : ℕ) : HasCost (fun x : Bits w => Raw.mk x) 0 := by
  refine HasCost.rewire (fun i : Fin w => loc (Fin w) 1 (i,0)) ?_
  intro x
  funext i
  exact code_loc x i (0 : Fin 1)

theorem raw_join (n m : ℕ) :
    HasCost (fun x : Raw n × Raw m => Raw.mk (join x.1.val x.2.val)) 0 := by
  refine HasCost.rewire (fun i => i) ?_
  intro x
  change Fin.append x.1.val x.2.val = join x.1.val x.2.val
  apply bits_ext
  · intro i
    rw [join_left]
    exact Fin.append_left _ _ _
  · intro i
    rw [join_right]
    exact Fin.append_right _ _ _

theorem row_cost (w m : ℕ) :
    HasCost (fun z : Word w × Word w => row m z.1 z.2) (w*(4*w+8)+2) := by
  have hx := HasCost.fst (Word w) (Word w)
  have hy := HasCost.snd (Word w) (Word w)
  have h := (raw_join w w).comp (((raw_bits w).comp hx).pair
    ((raw_flags w).comp ((widthFlag_cost w).comp hx)))
  have h' := (raw_join _ _).comp (h.pair ((raw_bits w).comp hy))
  exact ((raw_join _ _).comp (h'.pair (HasCost.const _ (Raw.mk (zeros m))))).mono (by omega)

theorem pack_cost (w m : ℕ) :
    HasCost (fun z : Vec w × Vec w => pack m z.1 z.2) (2^w*(w*(4*w+8)+2)) := by
  have h := HasCost.tabulate (fun i : Word w => (row_cost w m).comp
    (((HasCost.fst (Vec w) (Vec w)).get i).pair ((HasCost.snd (Vec w) (Vec w)).get i)))
  rw [Fintype.card_fin] at h
  exact h.mono (by simp)

def unroll (z : Raw (w+w+w+m)) : Word w × Word w :=
  let word := (Equiv.ofBijective bits (bits_bijective w)).symm
  (word (fun i => z.val (left _ m (left _ w (left w w i)))),
    word (fun i => z.val (left _ m (right (w+w) w i))))

theorem unroll_row (m : ℕ) (x y : Word w) : unroll (row m x y) = (x,y) := by
  let e := Equiv.ofBijective bits (bits_bijective w)
  have he (z : Word w) : e.symm (bits z) = z := e.symm_apply_apply z
  simp only [unroll,row,key,join_left,join_right]
  exact Prod.ext (he x) (he y)

theorem unroll_cost (w m : ℕ) :
    HasCost (fun z : Raw (w+w+w+m) => unroll (w := w) (m := m) z) 0 := by
  let e := Equiv.ofBijective bits (bits_bijective w)
  have get (a : Fin w → Fin (w+w+w+m)) :
      HasCost (fun z : Raw (w+w+w+m) => e.symm (z.val ∘ a)) 0 := by
    refine HasCost.rewire (fun i => a ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word w)⟩) ?_
    intro x
    funext i
    rw [SortedJoin.code_word]
    exact (congrFun (e.apply_symm_apply (x.val ∘ a))
      ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word w)⟩).symm
  exact (get (fun i => left _ m (left _ w (left w w i)))).pair
    (get (fun i => left _ m (right (w+w) w i)))

theorem unpacked (m : ℕ) {X : Type} (x y : X → Vec w) :
    From (fun z => pack m (x z) (y z)) (fun z => (x z,y z)) 0 := by
  have h := From.self (fun z => pack m (x z) (y z))
  have h' (i : Word w) : From (fun z => pack m (x z) (y z)) (fun z => (x z i,y z i)) 0 := by
    have hp := (h.get i).map (unroll_cost w m)
    simpa only [pack,unroll_row] using hp
  exact (From.wires (fun i => (h' i).fst)).pair (From.wires (fun i => (h' i).snd))

end FourierSchur.Fisher

end
end

-- Label Conversion
section

/-!
# Lemma 4.5. Binary fields and stable predecessor lookups

An update and a query are stored in disjoint index ranges. Equal updates
are resolved by greatest original index. This handles both repetitions
in one row and the empty intervals of padded rows and levels.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord SortedJoin

variable {a b m n s : ℕ} {X A : Type} [Encoding A] {x : X → A}

/-- An address width that can also hold the final endpoint n. -/
abbrev digits (n : ℕ) := Nat.clog 2 (n+1)
abbrev Index (n : ℕ) := Word (digits n)

theorem fits (n : ℕ) : n < 2^digits n := Nat.le_pow_clog (by decide) (n+1)

def idx (n i : ℕ) : Index n := ⟨i % 2^digits n, Nat.mod_lt _ (by positivity)⟩

theorem idx_val {i : ℕ} (hi : i ≤ n) : (idx n i).val = i :=
  Nat.mod_eq_of_lt (hi.trans_lt (fits n))

theorem idx_le {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : idx n i ≤ idx n j ↔ i ≤ j := by
  rw [Fin.le_def, idx_val hi, idx_val hj]

theorem fixed {B : Type} [Encoding B] (x : X → A) (v : B) :
    From x (fun _ => v) 2 := by
  exact ⟨_,HasCost.const _ v,fun _ => rfl⟩

def plus (z : Word a × Word a) : Word a :=
  (BitVec.ofFin z.1 + BitVec.ofFin z.2).toFin

theorem plus_cost (a : ℕ) : HasCost (plus (a := a)) (6*a+2) := by
  have h := Fisher.bits_cost a
  exact ((Fisher.word_cost a).comp ((PrefixCircuit.ripple a).comp
    ((h.comp (HasCost.fst _ _)).pair (h.comp (HasCost.snd _ _))))).mono (by omega)

theorem plus_idx {i j : ℕ} (h : i+j ≤ n) : plus (idx n i, idx n j) = idx n (i+j) := by
  apply Fin.ext
  change (BitVec.ofFin (idx n i) + BitVec.ofFin (idx n j)).toNat = _
  rw [BitVec.toNat_add]
  change ((idx n i).val + (idx n j).val) % _ = _
  rw [idx_val (show i ≤ n by omega),idx_val (show j ≤ n by omega)]
  rfl

def combine (z : Word a × Word b) : Word (a+b) :=
  ⟨2^b*z.1.val + z.2.val, by
    rw [Nat.add_comm a b, pow_add]
    have h := Nat.mul_le_mul_left (2^b) z.1.isLt
    rw [Nat.mul_succ] at h
    omega⟩

theorem combine_cost (a b : ℕ) : HasCost (combine (a := a) (b := b)) 0 := by
  have h : ∀ j, HasCost (fun z : Word a × Word b => code (combine z) j) 0 := by
    intro j
    have hj := j.isLt.trans_eq (width_word (a+b))
    simp only [code_word, combine, Nat.testBit_two_pow_mul_add _ (Fin.isLt _)]
    by_cases h : j.val < b
    · simp only [if_pos h]
      have u := ((From.self (fun x : Word a × Word b => x)).snd).bit
        (⟨j.val,h.trans_eq (width_word b).symm⟩ : Fin (width (Word b)))
      obtain ⟨f,hf,e⟩ := u
      simp only [code_word] at e
      rwa [← funext e]
    · simp only [if_neg h]
      have u := ((From.self (fun x : Word a × Word b => x)).fst).bit
        (⟨j.val-b,by rw [width_word]; omega⟩ : Fin (width (Word a)))
      obtain ⟨f,hf,e⟩ := u
      simp only [code_word] at e
      rwa [← funext e]
  simpa using ofCode (f := combine (a := a) (b := b)) h

theorem place_lt {u v p q base : ℕ} (hp : p < base) (hu : u < v) :
    base*u+p < base*v+q := by
  have h := Nat.mul_le_mul_left base hu
  rw [Nat.mul_succ] at h
  omega

theorem place_le {u v p q base : ℕ} (hp : p < base) (hq : q < base) :
    base*u+p ≤ base*v+q ↔ u < v ∨ u = v ∧ p ≤ q := by
  rcases lt_trichotomy u v with h|h|h
  · exact iff_of_true (place_lt hp h).le (Or.inl h)
  · subst v
    simp
  · exact iff_of_false (place_lt hq h).not_ge (by omega)

theorem combine_le (u v : Word a) (p q : Word b) :
    combine (u,p) ≤ combine (v,q) ↔ u < v ∨ u = v ∧ p ≤ q := by
  rw [Fin.le_def, Fin.lt_def, Fin.ext_iff, Fin.le_def]
  exact place_le p.isLt q.isLt

theorem pack_cost (a : ℕ) (flag : Bool) :
    HasCost (fun k : Word a => SortedJoin.pack k flag) 2 := by
  let b : Word 1 := ⟨flag.toNat, by cases flag <;> decide⟩
  have he : (fun k : Word a => SortedJoin.pack k flag) =
      (fun k : Word a => combine (k,b)) := by
    funext k
    apply Fin.ext
    simp [SortedJoin.pack,combine,b]
  rw [he]
  exact (combine_cost a 1).comp ((HasCost.id _).pair (HasCost.const _ b))

abbrev Updates (a b m : ℕ) := Fin m → Word a × Word b
abbrev Queries (a n : ℕ) := Fin n → Word a

def tagged (u : Updates a b m) (q : Queries a n) : Input a b (m+n) :=
  Fin.append (fun i => (SortedJoin.pack (u i).1 false, (u i).2))
    (fun j => (SortedJoin.pack (q j) true, (0 : Word b)))

def lookup (u : Updates a b m) (q : Queries a n) (i : Fin n) : Word b :=
  (predecessor (tagged u q) (Fin.natAdd m i)).2.2

theorem eligible_update (u : Updates a b m) (q : Queries a n) (i : Fin n) (j : Fin m) :
    Eligible (tagged u q) (Fin.natAdd m i) (Fin.castAdd n j) ↔ (u j).1 ≤ q i := by
  simp [Eligible, tagged, Fin.append_left, Fin.append_right, update_pack, key_pack]

theorem eligible_cases (u : Updates a b m) (q : Queries a n) (i : Fin n) (k : Fin (m+n))
    (h : Eligible (tagged u q) (Fin.natAdd m i) k) :
    ∃ j : Fin m, k = Fin.castAdd n j ∧ (u j).1 ≤ q i := by
  cases k using Fin.addCases with
  | left j => exact ⟨j,rfl,(eligible_update _ _ _ _).mp h⟩
  | right j => simp [Eligible,tagged,Fin.append_right,update_pack] at h

/-- A lookup with at least one eligible record returns the greatest key,
with ties settled by the last input position. -/
theorem lookup_spec (u : Updates a b m) (q : Queries a n) (i : Fin n)
    (hex : ∃ j, (u j).1 ≤ q i) :
    ∃ j : Fin m, (u j).1 ≤ q i ∧ lookup u q i = (u j).2 ∧
      ∀ k, (u k).1 ≤ q i → (u k).1 < (u j).1 ∨ (u k).1 = (u j).1 ∧ k ≤ j := by
  have hq : updateBit (tagged u q (Fin.natAdd m i)).1 = false := by
    simp [tagged,Fin.append_right,update_pack]
  rcases predecessor_spec _ _ hq with ⟨_,hempty⟩|⟨j,hj,hout,hmax⟩
  · obtain ⟨k,hk⟩ := hex
    exact (hempty _ ((eligible_update _ _ _ _).mpr hk)).elim
  obtain ⟨j,rfl,hj'⟩ := eligible_cases u q i j hj
  refine ⟨j,hj',?_,?_⟩
  · rw [lookup, hout]
    simp [row,tagged,Fin.append_left]
  · intro k hk
    have h := hmax _ ((eligible_update _ _ _ _).mpr hk)
    simpa only [tagged, Fin.append_left, key_pack, Fin.le_def, Fin.val_castAdd] using h

def joinNodes (a b m n : ℕ) := (m+n)*4 + nodes a b (m+n)

theorem tagged_cost (u : X → Updates a b m) (q : X → Queries a n) :
    From (fun x => (u x,q x)) (fun x => tagged (u x) (q x)) ((m+n)*4) := by
  apply From.tab
  intro i
  let h := From.self (fun x => (u x,q x))
  cases i using Fin.addCases with
  | left i =>
    simp only [tagged,Fin.append_left]
    have hi := h.fst.get i
    exact ((hi.fst.map (pack_cost a false)).pair hi.snd).weaken (by decide)
  | right i =>
    simp only [tagged,Fin.append_right]
    exact ((h.snd.get i).map (pack_cost a true)).pair (fixed _ _)

theorem lookup_cost (u : X → Updates a b m) (q : X → Queries a n) :
    From (fun x => (u x,q x)) (fun x => lookup (u x) (q x)) (joinNodes a b m n) := by
  let r := fun x => tagged (u x) (q x)
  have h := (answer_cost a b (m+n)).restrict r
  refine (tagged_cost u q).trans ?_
  refine (h.trans (t := 0) ?_).weaken (by omega)
  apply From.wires
  intro i
  exact ((From.self (fun x => answer (r x))).get (Fin.natAdd m i)).snd.snd.snd

end FourierSchur.LabelConversion

end
end

-- Rect Wire Rev
section

/-! # D.3. Computing the length of the complementary diagram -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RectWire
open RoutingCircuit BitCircuit PrefixCircuit

theorem rev_cost (N : ℕ) :
    HasCost (fun i : Fin (N+1) => i.rev) (13*Nat.clog 2 (N+1)+8) := by
  let w := Nat.clog 2 (N+1)
  have hb : HasCost (fun i : Fin (N+1) => toBits i) 0 :=
    HasCost.rewire (fun j => j) (fun _ => rfl)
  have h := (ripple w).comp (((Fisher.complement_cost w).comp hb).pair
    (HasCost.const (Fin (N+1)) (1 : BitVec w)))
  have hs := (ripple w).comp ((HasCost.const _ (toBits (Fin.last N))).pair h)
  obtain ⟨s,hs,p,hp⟩ := hs
  refine ⟨s,by dsimp [w] at *; omega,p,?_⟩
  intro i
  rw [hp]
  have he : toBits (Fin.last N) - toBits i = toBits i.rev := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le, toBits_val,toBits_val,toBits_val]
    · simp [Fin.val_rev]
    · rw [BitVec.le_def,toBits_val,toBits_val]
      exact Nat.le_of_lt_succ i.isLt
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add] at he
  exact congrArg (fun b : BitVec w => code b) he

end FourierSchur.RectWire

end
end

-- Sign Sort
section

/-! # Sign of the exact comparator trace
A network acts on any injectively addressed subset of an ambient array.
The induced permutation fixes all other addresses. Its sign is the product
of the signs of the individual exchanges, including the odd-even layer. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignSortTrace
open Primitives Transpose
variable {n m k : ℕ} {A : Type} [LinearOrder A]

def negbit (b : Bool) : ℝ := if b then -1 else 1

def value (l : LogBits n) : ℝ := ∏ i, negbit (l i)

theorem value_join (l : LogBits n) (r : LogBits m) :
    value (joinBits l r) = value l * value r := by
  rw [value,Fin.prod_univ_add]
  change value (leftBits (joinBits l r)) * value (rightBits (joinBits l r)) = _
  rw [left_join,right_join]

/-- The sign of a comparator multiplies the sign accumulated so far. -/
theorem comparator (x : Fin k → A) (i j : Fin k) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin k),
      sign p = negbit (decide (x j < x i)) ∧
      x (p i) = min (x i) (x j) ∧ x (p j) = max (x i) (x j) ∧
      ∀ z, i ≠ z → j ≠ z → p z = z := by
  by_cases h : x j < x i
  · refine ⟨Equiv.swap i j,?_,?_,?_,fun z hi hj => Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm⟩
    · simp [negbit,h,sign_swap hij]
    · simp [min_eq_right h.le]
    · simp [max_eq_left h.le]
  · exact ⟨1,by simp [negbit,h,sign_one],(min_eq_left (le_of_not_gt h)).symm,
      (max_eq_right (le_of_not_gt h)).symm,fun _ _ _ => rfl⟩

theorem parallel (x : Fin k → A) (a b : Fin n → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (s : Finset (Fin n)) :
    ∃ p : Equiv.Perm (Fin k),
      sign p = ∏ i ∈ s, negbit (decide (x (b i) < x (a i))) ∧
      (∀ i ∈ s, x (p (a i)) = min (x (a i)) (x (b i)) ∧
                 x (p (b i)) = max (x (a i)) (x (b i))) ∧
      ∀ z, (∀ i ∈ s, a i ≠ z ∧ b i ≠ z) → p z = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [sign_one],by simp,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp,hx,hf⟩ := ih
    have ea : p (a i) = a i :=
      hf _ (fun j hj => ⟨ha.ne (by rintro rfl; contradiction),(hab i j).symm⟩)
    have eb : p (b i) = b i :=
      hf _ (fun j hj => ⟨hab j i,hb.ne (by rintro rfl; contradiction)⟩)
    obtain ⟨q,hq,eq₁,eq₂,g⟩ := comparator (x ∘ p) (a i) (b i) (hab i i)
    simp only [Function.comp_apply,ea,eb] at hq eq₁ eq₂
    refine ⟨p*q,?_,?_,?_⟩
    · rw [Transpose.sign_mul,hp,hq,Finset.prod_insert hi,mul_comm]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨eq₁,eq₂⟩
      have hne : i ≠ j := by rintro rfl; contradiction
      rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        g _ (ha.ne hne) (hab j i).symm,g _ (hab i j) (hb.ne hne)]
      exact hx _ hj
    · intro z hz
      obtain ⟨h₁,h₂⟩ := hz i (Finset.mem_insert_self _ _)
      rw [Equiv.Perm.mul_apply,g _ h₁ h₂]
      exact hf z fun j hj => hz j (Finset.mem_insert_of_mem hj)

def Addresses (n : ℕ) (p : ℕ → Fin k) : Prop :=
  ∀ ⦃i j⦄, i < n → j < n → p i = p j → i = j

theorem Addresses.ne {p : ℕ → Fin k} (hp : Addresses n p) {i j : ℕ}
    (hi : i < n) (hj : j < n) (h : i ≠ j) : p i ≠ p j :=
  fun e => h (hp hi hj e)

def Tracks (net : Net n) (p : ℕ → Fin k) (z : Fin k → A) (x : ℕ → A) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), sign σ = value (net.trace x) ∧
    (∀ i, i < n → z (σ (p i)) = net.run x i) ∧
    (∀ t, (∀ i, i < n → p i ≠ t) → σ t = t)

theorem last_tracks (n : ℕ) (p : ℕ → Fin k) (hp : Addresses (2*n) p)
    (z : Fin k → A) (x : ℕ → A) (hx : ∀ i, i < 2*n → z (p i) = x i) :
    Tracks (.last n) p z x := by
  let a (j : Fin (n-1)) := p (2*j.val+1)
  let b (j : Fin (n-1)) := p (2*j.val+2)
  have ha : Function.Injective a := fun i j h =>
    by have e := hp (by omega) (by omega) (show p (2*i.val+1) = p (2*j.val+1) from h); omega
  have hb : Function.Injective b := fun i j h =>
    by have e := hp (by omega) (by omega) (show p (2*i.val+2) = p (2*j.val+2) from h); omega
  have hd : ∀ i j, a i ≠ b j := by
    intro i j
    exact hp.ne (by omega) (by omega) (by omega)
  obtain ⟨σ,hσ,hs,hf⟩ := parallel z a b ha hb hd Finset.univ
  have ee (j : Fin (n-1)) : z (a j) = x (2*j.val+1) := hx _ (by omega)
  have eo (j : Fin (n-1)) : z (b j) = x (2*j.val+2) := hx _ (by omega)
  simp only [ee,eo] at hσ hs
  refine ⟨σ,hσ,?_,?_⟩
  · intro i hi
    rw [Net.run,lastLayer]
    split
    · rename_i he
      rw [hf _ (fun j _ => ⟨hp.ne (by omega) hi (by omega),hp.ne (by omega) hi (by omega)⟩)]
      exact hx i hi
    · let j : Fin (n-1) := ⟨(i-1)/2,by omega⟩
      obtain ⟨he,ho⟩ := hs j (Finset.mem_univ _)
      dsimp only [a,b,j] at he ho
      split
      · rw [show 2*((i-1)/2)+1 = i by omega,show 2*((i-1)/2)+2 = i+1 by omega] at he
        exact he
      · rw [show 2*((i-1)/2)+1 = i-1 by omega,show 2*((i-1)/2)+2 = i by omega] at ho
        exact ho
  · intro t ht
    exact hf _ fun j _ => ⟨ht _ (by omega),ht _ (by omega)⟩

theorem tracks (net : Net n) (p : ℕ → Fin k) (hp : Addresses n p)
    (z : Fin k → A) (x : ℕ → A) (hx : ∀ i, i < n → z (p i) = x i) :
    Tracks net p z x := by
  induction net generalizing p z x with
  | one =>
    exact ⟨1,by simp [sign_one,value,Net.trace,negbit],hx,fun _ _ => rfl⟩
  | cmp =>
    obtain ⟨σ,hσ,h₁,h₂,hf⟩ := comparator z (p 0) (p 1)
      (hp.ne (by decide) (by decide) (by decide))
    simp only [hx 0 (by decide),hx 1 (by decide)] at hσ h₁ h₂
    refine ⟨σ,?_,?_,fun t ht => hf t (ht 0 (by decide)) (ht 1 (by decide))⟩
    · change sign σ = ∏ _ : Fin 1, negbit (decide (x 1 < x 0))
      simpa using hσ
    · intro i hi
      by_cases he : i = 0
      · simpa [he,Net.run] using h₁
      · simpa [show i = 1 by omega,Net.run] using h₂
  | last n => exact last_tracks n p hp z x hx
  | @seq n u v iu iv =>
    obtain ⟨σ,hσ,es,fs⟩ := iu p hp z x hx
    obtain ⟨τ,hτ,et,ft⟩ := iv p hp (z ∘ σ) (u.run x) es
    refine ⟨σ*τ,by rw [Transpose.sign_mul,hσ,hτ]; exact (value_join _ _).symm,et,?_⟩
    intro t ht
    rw [Equiv.Perm.mul_apply,ft _ ht,fs _ ht]
  | @halves n u v iu iv =>
    have h₁ : Addresses n p := fun _ _ _ _ => hp (by omega) (by omega)
    let q (j : ℕ) := p (n+j)
    have h₂ : Addresses n q := by
      intro i j hi hj h
      exact Nat.add_left_cancel (hp (i:=n+i) (j:=n+j) (by omega) (by omega) h)
    have hd (i j : ℕ) (hi : i < n) (hj : j < n) : p i ≠ q j :=
      hp.ne (by omega) (by omega) (by omega)
    obtain ⟨σ,hσ,es,fs⟩ := iu p h₁ z x (fun i hi => hx i (by omega))
    have hy (j : ℕ) (hj : j < n) : (z ∘ σ) (q j) = x (n+j) := by
      rw [Function.comp_apply,fs (q j) (fun i hi => hd i j hi hj)]
      exact hx _ (by omega)
    obtain ⟨τ,hτ,et,ft⟩ := iv q h₂ (z ∘ σ) (fun j => x (n+j)) hy
    refine ⟨σ*τ,by rw [Transpose.sign_mul,hσ,hτ]; exact (value_join _ _).symm,?_,?_⟩
    · intro i hi
      rw [Net.run,Equiv.Perm.mul_apply]
      split
      · rename_i he
        rw [ft (p i) (fun j hj => (hd i j he hj).symm),es i he]
      · have he : p i = q (i-n) := congrArg p (by omega : i = n+(i-n))
        rw [he]
        exact et _ (by omega)
    · intro t ht
      rw [Equiv.Perm.mul_apply,ft _ (fun i hi => ht (n+i) (by omega)),fs _ (fun i hi => ht i (by omega))]
  | @lanes n u v iu iv =>
    let a (j : ℕ) := p (2*j)
    let b (j : ℕ) := p (2*j+1)
    have h₁ : Addresses n a := by
      intro i j hi hj h
      have e := hp (i:=2*i) (j:=2*j) (by omega) (by omega) h
      omega
    have h₂ : Addresses n b := by
      intro i j hi hj h
      have e := hp (i:=2*i+1) (j:=2*j+1) (by omega) (by omega) h
      omega
    have hd (i j : ℕ) (hi : i < n) (hj : j < n) : a i ≠ b j :=
      hp.ne (by omega) (by omega) (by omega)
    obtain ⟨σ,hσ,es,fs⟩ := iu a h₁ z (fun i => x (2*i)) (fun i hi => hx (2*i) (by omega))
    have hy (j : ℕ) (hj : j < n) : (z ∘ σ) (b j) = x (2*j+1) := by
      rw [Function.comp_apply,fs (b j) (fun i hi => hd i j hi hj)]
      exact hx _ (by omega)
    obtain ⟨τ,hτ,et,ft⟩ := iv b h₂ (z ∘ σ) (fun j => x (2*j+1)) hy
    refine ⟨σ*τ,by rw [Transpose.sign_mul,hσ,hτ]; exact (value_join _ _).symm,?_,?_⟩
    · intro i hi
      rw [Net.run,Equiv.Perm.mul_apply]
      split
      · have he : p i = a (i/2) := congrArg p (by omega : i = 2*(i/2))
        rw [he,ft _ (fun j hj => (hd (i/2) j (by omega) hj).symm)]
        exact es _ (by omega)
      · have he : p i = b (i/2) := congrArg p (by omega : i = 2*(i/2)+1)
        rw [he]
        exact et _ (by omega)
    · intro t ht
      rw [Equiv.Perm.mul_apply,ft _ (fun i hi => ht (2*i+1) (by omega)),fs _ (fun i hi => ht (2*i) (by omega))]

end FourierSchur.SignSortTrace

namespace FourierSchur.SignSort
open Transpose RoutingRecord RoutingCircuit Primitives
open BitCircuit (HasCost)
variable {n k w m : ℕ}

def firstPositions (h : k ≤ n) : Fin k ≃ {i : Fin n // i.val < k} where
  toFun i := ⟨Fin.castLE h i,i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def extend (h : k ≤ n) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  σ.extendDomain (firstPositions h)

theorem extend_live (h : k ≤ n) (σ : Equiv.Perm (Fin k)) (i : Fin n) (hi : i.val < k) :
    (extend h σ i).val = (σ ⟨i.val,hi⟩).val := by
  exact congrArg Fin.val (Equiv.Perm.extendDomain_apply_subtype σ (firstPositions h) (b:=i) hi)

theorem extend_other (h : k ≤ n) (σ : Equiv.Perm (Fin k)) (i : Fin n) (hi : ¬ i.val < k) :
    extend h σ i = i := Equiv.Perm.extendDomain_apply_not_subtype _ _ hi

theorem extend_sign (h : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    sign (extend h σ) = sign σ := by
  rw [extend,sign,Equiv.Perm.sign_extendDomain,sign]

abbrev d (n : ℕ) := Nat.clog 2 n
abbrev Row (n w : ℕ) := Bool ×ₗ (Word w ×ₗ Word (d n))

def row (keys : Fin n → BitVec w) (j : ℕ) : Row n w :=
  if h : j < n then toLex (false,toLex ((keys ⟨j,h⟩).toFin,Fin.ofNat _ j))
  else toLex (true,toLex (0,Fin.ofNat _ j))

def reduce : {m : ℕ} → LogBits m → Bool
  | 0, _ => false
  | _+1, f => f 0 ^^ reduce (fun i => f i.succ)

def parity (keys : Fin n → BitVec w) : Bool :=
  reduce ((sorter (d n)).trace (row keys))

def cost (n w : ℕ) := 1000*n*(w+Nat.clog 2 n+1)^3 + 2

theorem reduce_cost (m : ℕ) : HasCost (fun f : LogBits m => reduce f) (m+2) := by
  induction m with
  | zero => exact HasCost.const _ false
  | succ m ih =>
    have h := HasCost.id (LogBits (m+1))
    have ht : HasCost (fun f : LogBits (m+1) => fun i : Fin m => f i.succ) 0 :=
      (HasCost.tabulate (fun i : Fin m => h.get i.succ)).mono (by simp)
    exact (BitArithmetic.gate (· ^^ ·) (h.get 0) (ih.comp ht)).mono (by omega)

theorem row_cost (n w : ℕ) (j : ℕ) :
    HasCost (fun keys : Fin n → BitVec w => row keys j) 4 := by
  by_cases hj : j < n
  · simp only [row,dif_pos hj]
    have c := HasCost.const (Fin n → BitVec w) (Fin.ofNat (2^d n) j)
    have b := HasCost.const (Fin n → BitVec w) false
    have u := (Fisher.word_cost w).comp ((HasCost.id (Fin n → BitVec w)).get (⟨j,hj⟩ : Fin n))
    exact (asLex _ _).comp (b.pair ((asLex _ _).comp (u.pair c)))
  · simp only [row,dif_neg hj]
    exact (HasCost.const _ _).mono (by decide)

theorem row_compare (n w : ℕ) :
    Compare (Row n w) (2*1+(2*(4*w+5)+(4*d n+5)+2)+2) := by
  have b : Compare Bool 1 := HasCost.binary (fun p q => decide (q < p))
  have h := lex_compare b (lex_compare (fin_compare (2^w)) (fin_compare (2^d n)))
  simpa only [Nat.clog_pow 2 _ (by decide)] using h

theorem row_width (n w : ℕ) :
    BitCircuit.width (Row n w) = 1+(w+d n) := by
  change 1+(Nat.clog 2 (2^w)+Nat.clog 2 (2^d n)) = _
  rw [Nat.clog_pow 2 w (by decide),Nat.clog_pow 2 (d n) (by decide)]

theorem bill (n w : ℕ) (hn : 0 < n) :
    width (d n)*4 + (sorter (d n)).cost *
      (5*((2*1+(2*(4*w+5)+(4*d n+5)+2)+2)+BitCircuit.width (Row n w)*3))
      + ((sorter (d n)).cost+2) ≤ cost n w := by
  rw [row_width]
  let L := w + d n + 1
  let a := 5*((2*1+(2*(4*w+5)+(4*d n+5)+2)+2)+(1+(w+d n))*3)
  have hw : width (d n) ≤ 2*n := by
    by_cases h : n = 1
    · subst n; decide
    exact (width_clog_lt n (by omega)).le
  have hq : (sorter (d n)).cost ≤ L^2 * (2*n) :=
    (sorter_cost _).trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by unfold L; omega) _) hw)
  have hl : 1 ≤ L := by unfold L; omega
  have hc : a+1 ≤ 200*L := by unfold a L; omega
  have he := Nat.mul_le_mul hq hc
  have hb := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hl 3)
  change width (d n)*4 + (sorter (d n)).cost*a+_ ≤ 1000*n*L^3+2
  nlinarith only [he,hb,hw,show 0 ≤ n from Nat.zero_le _]

theorem parity_cost (n w : ℕ) :
    HasCost (parity (n:=n) (w:=w)) (cost n w) := by
  by_cases h : n = 0
  · subst n
    have he : parity (n:=0) (w:=w) = fun _ => false := by
      funext x
      rfl
    rw [he]
    exact (HasCost.const _ _).mono (by unfold cost; omega)
  have hp : From (fun x : Fin n → BitVec w => x)
      (fun x => RoutingNetwork.take (width (d n)) (row x)) (width (d n)*4) :=
    From.tab (fun i => ⟨_,row_cost n w i.val,fun _ => rfl⟩)
  have hq := (RoutingNetwork.both (sorter (d n)) (row_compare n w)).1
  have ht := (hp.trans ((hq.restrict row).snd)).map (reduce_cost _)
  obtain ⟨f,hf,ef⟩ := ht.weaken (bill n w (Nat.pos_of_ne_zero h))
  rw [show parity (n:=n) (w:=w) = f from (funext ef).symm]
  exact hf

end FourierSchur.SignSort

namespace FourierSchur.SignSort
open Transpose SignSortTrace Primitives RoutingRecord
variable {n k w m : ℕ}

theorem reduce_value (l : LogBits m) : negbit (reduce l) = value l := by
  induction m with
  | zero => simp [negbit,reduce,value]
  | succ m ih =>
    have h (x y : Bool) : negbit (x ^^ y) = negbit x * negbit y := by
      cases x <;> cases y <;> simp [negbit]
    rw [reduce,h,ih]
    simp only [value,Fin.prod_univ_succ]

theorem bound (n : ℕ) : n ≤ width (d n) := width_clog n

theorem ordered_row (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    StrictMono (fun i : Fin (width (d n)) => row keys (extend (bound n) π i).val) := by
  intro i j hij
  dsimp only
  by_cases hj : j.val < n
  · have hi : i.val < n := Nat.lt_trans hij hj
    rw [extend_live _ _ _ hi,extend_live _ _ _ hj]
    simp only [row,dif_pos (π ⟨i.val,hi⟩).isLt,dif_pos (π ⟨j.val,hj⟩).isLt]
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.mpr
      (Or.inl (hs (show (⟨i.val,hi⟩:Fin n) < ⟨j.val,hj⟩ from hij)))⟩
  rw [extend_other _ _ _ hj]
  by_cases hi : i.val < n
  · rw [extend_live _ _ _ hi]
    simp only [row,dif_pos (π ⟨i.val,hi⟩).isLt,dif_neg hj]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (show false < true by decide))
  · rw [extend_other _ _ _ hi]
    simp only [row,dif_neg hi,dif_neg hj]
    apply Prod.Lex.toLex_lt_toLex.mpr
    refine Or.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,?_⟩)⟩
    have hj' : j.val < 2^d n := j.isLt.trans_eq (width_pow _)
    have hi' : i.val < 2^d n := i.isLt.trans_eq (width_pow _)
    change i.val % 2^d n < j.val % 2^d n
    rw [Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj']
    exact hij

theorem parity_eq (keys : Fin n → BitVec w) (π : Equiv.Perm (Fin n))
    (hs : StrictMono (fun i => (keys (π i)).toNat)) :
    (if parity keys then (-1:ℝ) else 1) = sign π := by
  let M := width (d n)
  have hm : 0 < M := by unfold M; rw [width_pow]; positivity
  let p (j : ℕ) : Fin M := ⟨j%M,Nat.mod_lt _ hm⟩
  let z (i : Fin M) := row keys i.val
  have hp (i : ℕ) (hi : i < M) : (p i).val = i := Nat.mod_eq_of_lt hi
  have hin : Addresses M p := by
    intro i j hi hj e
    exact (hp i hi).symm.trans ((congrArg Fin.val e).trans (hp j hj))
  have hx (i : ℕ) (hi : i < M) : z (p i) = row keys i := congrArg (row keys) (hp i hi)
  obtain ⟨σ,hσ,he,_⟩ := tracks (sorter (d n)) p hin z (row keys) hx
  have ha (i : Fin M) : (z ∘ σ) i = (sorter (d n)).run (row keys) i.val := by
    have h := he i.val i.isLt
    rw [show p i.val = i from Fin.ext (hp _ i.isLt)] at h
    exact h
  have hmono : Monotone (z ∘ σ) := by
    intro i j hij
    rw [ha,ha]
    exact sorter_ordered _ _ _ _ hij j.isLt
  let τ := extend (bound n) π
  have hs' : StrictMono (z ∘ τ) := ordered_row keys π hs
  have hστ := Tuple.unique_monotone hmono hs'.monotone
  have hz : Function.Injective z := by
    intro i j h
    apply τ.symm.injective
    apply hs'.injective
    simp [h]
  have heq : σ = τ := Equiv.ext (fun i => hz (congrFun hστ i))
  change negbit (reduce _) = _
  rw [reduce_value,← hσ,heq,extend_sign]

end FourierSchur.SignSort

end
end

-- Small Valid Key
section

/-! # Lemma A.7. Boolean primitives for the coordinate checks -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit RoutingCircuit RoutingRecord
open BitArithmetic (gate)

inductive Rule where
  | unique
  | prev (b : Bool)
  | cover

abbrev Pos (w : ℕ) := Point (2^w)
abbrev depth (w : ℕ) := width (Pos w)
abbrev Tag (w : ℕ) := Word (depth w)
variable {w : ℕ}

theorem depth_eq (w : ℕ) : depth w = w+w := by
  exact congrArg₂ Nat.add (SortedJoin.width_word w) (SortedJoin.width_word w)

def key (p : Pos w) : Tag w := (RefineSort.payload p).toFin

theorem key_eq {p q : Pos w} : key p = key q ↔ p = q := by
  refine ⟨fun h => ?_,congrArg _⟩
  exact Encoding.inj ((RefineSort.packed _).symm.injective (congrArg BitVec.ofFin h))

theorem key_cost (w : ℕ) : HasCost (key (w:=w)) 0 := by
  have h : HasCost (RefineSort.payload (P:=Pos w)) 0 := by
    refine HasCost.rewire (f := RefineSort.payload (P:=Pos w)) (fun i => i) ?_
    intro x
    exact ((RefineSort.packed _).apply_symm_apply (code x)).symm
  exact (Fisher.word_cost _).comp h

def incr (x : Word w) : Word w :=
  ⟨(x.val+1) % 2^w,Nat.mod_lt _ (by positivity)⟩

theorem incr_eq {x y : Word w} (hy : y.val ≠ 0) : incr x = y ↔ x.val+1 = y.val := by
  rw [Fin.ext_iff]
  change (x.val+1) % 2^w = y.val ↔ _
  rcases lt_or_eq_of_le (show x.val+1 ≤ 2^w from x.isLt) with hl|he
  · rw [Nat.mod_eq_of_lt hl]
  · change x.val+1 = 2^w at he
    rw [he,Nat.mod_self]
    omega

theorem incr_cost (w : ℕ) : HasCost (incr (w:=w)) (6*w+4) := by
  have h := (Fisher.word_cost w).comp ((PrefixCircuit.ripple w).comp
    ((Fisher.bits_cost w).pair (HasCost.const _ (BitVec.ofNat w 1))))
  have e : (fun x : Word w => (BitVec.ofFin x + BitVec.ofNat w 1).toFin) = incr := by
    funext x
    apply Fin.ext
    change (BitVec.ofFin x + BitVec.ofNat w 1).toNat = (x.val+1) % 2^w
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.add_mod_mod]
    rfl
  rw [e] at h
  exact h.mono (by omega)

def shifted (b : Bool) (p : Pos w) : Pos w :=
  if b then (p.1,incr p.2) else (incr p.1,p.2)

theorem shifted_eq {p q : Pos w} {b : Bool} (h : edge b q ≠ 0) :
    shifted b p = q ↔ Prev b p q := by
  cases b
  · change q.1.val ≠ 0 at h
    exact Prod.ext_iff.trans (and_congr (incr_eq h) Iff.rfl)
  · change q.2.val ≠ 0 at h
    exact Prod.ext_iff.trans (and_congr Iff.rfl (incr_eq h))

def updateKey (r : Rule) (p : Pos w) : Tag w :=
  match r with
  | .prev b => key (shifted b p)
  | _ => key p

theorem update_cost (w : ℕ) (r : Rule) : HasCost (updateKey (w:=w) r) (6*w+4) := by
  cases r with
  | prev b =>
    cases b
    · exact ((key_cost w).comp (((incr_cost w).comp (HasCost.fst _ _)).pair
        (HasCost.snd _ _))).mono (by omega)
    · exact ((key_cost w).comp ((HasCost.fst _ _).pair
        ((incr_cost w).comp (HasCost.snd _ _)))).mono (by omega)
  | _ => exact (key_cost w).mono (Nat.zero_le _)

def accept (r : Rule) (i : Tag w) (p : Pos w) (z : Bool × Tag w) : Bool :=
  match r with
  | .unique => (!z.1) || decide (z.2 = i)
  | .prev b => decide (edge b p = 0) || (z.1 && decide (z.2 < i))
  | .cover => z.1

theorem eq_cost (i : Word w) : HasCost (fun x : Word w => decide (x=i)) (8*w+15) := by
  have h := Fisher.word_lt w
  unfold Compare at h
  have e : (fun x : Word w => decide (x=i)) =
      fun x => !(decide (x < i) || decide (i < x)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rcases lt_trichotomy x i with he|he|he
    · simp [he,he.ne]
    · simp [he]
    · simp [he,he.ne']
  rw [e]
  exact (gate (fun a b => !(a || b))
    (h.comp ((HasCost.const _ i).pair (HasCost.id _)))
    (h.comp ((HasCost.id _).pair (HasCost.const _ i)))).mono (by omega)

theorem edge_cost (w : ℕ) (b : Bool) :
    HasCost (fun p : Pos w => decide (edge b p = 0)) (8*w+15) := by
  have h (x : Word w) : decide (x.val = 0) = decide (x = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Fin.ext_iff]
    rfl
  cases b
  · simp only [edge,Bool.false_eq_true,if_false,h]
    exact ((eq_cost (0 : Word w)).comp (HasCost.fst _ _)).mono (by omega)
  · simp only [edge,if_true,h]
    exact ((eq_cost (0 : Word w)).comp (HasCost.snd _ _)).mono (by omega)

theorem accept_cost (r : Rule) (i : Tag w) :
    HasCost (fun z : Pos w × Bool × Tag w => accept r i z.1 z.2) (24*(w+1)) := by
  let A := Pos w × Bool × Tag w
  have h := HasCost.snd (Pos w) (Bool × Tag w)
  have f := (HasCost.fst _ _).comp h
  have p := (HasCost.snd _ _).comp h
  cases r with
  | cover => exact f.mono (by omega)
  | unique =>
    exact (gate (fun a b => (!a) || b) f ((eq_cost i).comp p)).mono
      (by rw [depth_eq]; omega)
  | prev b =>
    have c := Fisher.word_lt (depth w)
    unfold Compare at c
    exact (gate (· || ·) ((edge_cost w b).comp (HasCost.fst _ _))
      (gate (· && ·) f (c.comp ((HasCost.const A i).pair p)))).mono (by rw [depth_eq]; omega)

end FourierSchur.SmallValid

end
end

-- Small Valid Raw
section

/-! # Lemma A.7. All binary strings, including out-of-range coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux BitCircuit RoutingCircuit LabelConversion

abbrev bits (k : ℕ) := Nat.clog 2 k
abbrev size (k : ℕ) := 2^(bits k)
abbrev RawPath (k : ℕ) := Packed k (BitVec (bits k) × BitVec (bits k))
abbrev Raw (k : ℕ) := RawPath k × RawPath k
variable {k : ℕ}

def decode (a : RawPath k) : Array k (size k) :=
  fun i => ((a.data i).1.toFin,(a.data i).2.toFin)

def embed (u : Path k) : RawPath k :=
  ⟨fun i => (toBits (u.data i).1,toBits (u.data i).2)⟩

theorem embedded_code (x : Label k) : code (embed x.1,embed x.2) = code x := rfl

theorem raw_surjective (k : ℕ) :
    Function.Surjective (code (A:=Raw k) : Raw k → Model.Bits (width (Label k))) := by
  let e : RawPath k ≃ Array k (size k) := {
    toFun := decode
    invFun u := ⟨fun i => (BitVec.ofFin (u i).1,BitVec.ofFin (u i).2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let _ : Fintype (RawPath k) := Fintype.ofEquiv _ e.symm
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj,?_⟩).surjective
  have hc : Fintype.card (RawPath k) = 2^(k*(bits k+bits k)) := by
    rw [Fintype.card_congr e]
    simp only [Array,Point,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,size]
    rw [← pow_add,← pow_mul,Nat.mul_comm (bits k+bits k)]
  rw [Fintype.card_prod,hc]
  change _ = Fintype.card (Fin (k*(bits k+bits k)+k*(bits k+bits k)) → Bool)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_add]

theorem decode_injective : Function.Injective (@decode k) := by
  rintro ⟨x⟩ ⟨y⟩ h
  congr 1
  funext i
  exact congrArg (fun p : Point (size k) => (BitVec.ofFin p.1,BitVec.ofFin p.2)) (congrFun h i)

theorem decode_cost (i : Fin k) :
    HasCost (fun u : RawPath k => decode u i) 0 := by
  have d := (unpack_cost_zero k (BitVec (bits k) × BitVec (bits k))).get i
  exact ((Fisher.word_cost _).comp ((HasCost.fst _ _).comp d)).pair
    ((Fisher.word_cost _).comp ((HasCost.snd _ _).comp d))

def widen (p : Point k) : Point (size k) :=
  let h : k ≤ size k := Nat.le_pow_clog (by decide : 1 < 2) k
  (Fin.castLE h p.1,Fin.castLE h p.2)

theorem widen_injective : Function.Injective (@widen k) := by
  intro p q h
  exact Prod.ext (Fin.ext (congrArg (fun z => z.1.val) h))
    (Fin.ext (congrArg (fun z => z.2.val) h))

theorem decode_embed (u : Path k) : decode (embed u) = widen ∘ u.data := by
  funext i
  exact Prod.ext (Fin.ext (toBits_val _)) (Fin.ext (toBits_val _))

theorem valid_widen (u : Array k k) : Valid (widen ∘ u) ↔ Valid u := by
  have hi : Function.Injective (widen ∘ u) ↔ Function.Injective u :=
    ⟨fun h _ _ e => h (congrArg widen e),fun h => widen_injective.comp h⟩
  have hp (p q : Point k) (b : Bool) : Prev b (widen p) (widen q) ↔ Prev b p q := by
    cases b <;> simp [Prev,widen,Fin.ext_iff]
  have he (p : Point k) (b : Bool) : edge b (widen p) = edge b p := rfl
  simp only [Valid,hi,Function.comp_apply,hp,he]

theorem pair_widen (u v : Array k k) :
    PairValid (widen ∘ u) (widen ∘ v) ↔ PairValid u v := by
  simp only [PairValid,valid_widen,Function.comp_apply,widen_injective.eq_iff]

theorem shrink {x : Array k (size k)} (h : Valid x) : ∃ u : Array k k, widen ∘ u = x := by
  let d (i : Fin k) (b : Bool) : Fin k := ⟨edge b (x i),(h.bound i b).trans_lt i.isLt⟩
  exact ⟨fun i => (d i false,d i true),funext fun i => rfl⟩

theorem raw_valid (x : Raw k) :
    PairValid (decode x.1) (decode x.2) ↔ ∃ z : FourierLabel k, code x = code (label z) := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := shrink h.1
    obtain ⟨v,hv⟩ := shrink h.2.1
    rw [← hu,← hv,pair_widen,valid_pair_iff] at h
    obtain ⟨z,rfl,rfl⟩ := h
    refine ⟨z,?_⟩
    rw [← embedded_code (label z)]
    apply congrArg (code (A:=Raw k))
    exact Prod.ext (decode_injective (hu.symm.trans (decode_embed _).symm))
      (decode_injective (hv.symm.trans (decode_embed _).symm))
  rintro ⟨z,h⟩
  rw [← embedded_code (label z)] at h
  have he : x = (embed (label z).1,embed (label z).2) := Encoding.inj h
  rw [he,decode_embed,decode_embed,pair_widen,valid_pair_iff]
  exact ⟨z,rfl,rfl⟩

end FourierSchur.SmallValid

end
end

-- Label Rank Join
section

/-! # Exact sorted joins with padding of unmatched queries -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRankJoin
open BitCircuit RoutingCircuit RoutingRecord SortedJoin LabelRankBits
variable {m n a b : ℕ}

abbrev Source (a b m n : ℕ) := (Fin m → Word a × Word b) × (Fin n → Word a)

def input (z : Source a b m n) : Input a b (m+n) :=
  Fin.append (fun i => (pack (z.1 i).1 false, (z.1 i).2))
    (fun j => (pack (z.2 j) true,0))

def lookup (z : Source a b m n) (i : Fin n) : Bool × Word b :=
  let p := answer (input z) (Fin.natAdd m i)
  (p.1, if p.1 then p.2.2.2 else 0)

theorem input_left (z : Source a b m n) (i : Fin m) :
    input z (Fin.castAdd n i) = (pack (z.1 i).1 false, (z.1 i).2) :=
  Fin.append_left _ _ i

theorem input_right (z : Source a b m n) (i : Fin n) :
    input z (Fin.natAdd m i) = (pack (z.2 i) true, 0) :=
  Fin.append_right _ _ i

theorem left_match (z : Source a b m n) (i : Fin n) (j : Fin m) :
    Match (input z) (Fin.natAdd m i) (Fin.castAdd n j) ↔ (z.1 j).1 = z.2 i := by
  simp [Match,input_left,input_right,update_pack,key_pack]

theorem right_miss (z : Source a b m n) (i j : Fin n) :
    ¬ Match (input z) (Fin.natAdd m i) (Fin.natAdd m j) := by
  simp [Match,input_right,update_pack]

theorem spec (z : Source a b m n) (i : Fin n) :
    (lookup z i = (false,0) ∧ ∀ j, (z.1 j).1 ≠ z.2 i) ∨
    ∃ j, (z.1 j).1 = z.2 i ∧ lookup z i = (true,(z.1 j).2) := by
  have h := exact_spec (input z) (Fin.natAdd m i) (by simp [input_right,update_pack])
  rcases h with ⟨h,hn⟩|⟨k,hk,_,he⟩
  · exact Or.inl ⟨by simp [lookup,h],fun j e => hn _ ((left_match z i j).mpr e)⟩
  obtain ⟨j|j,hj⟩ := finSumFinEquiv.surjective k
  · change Fin.castAdd n j = k at hj
    subst k
    refine Or.inr ⟨j,(left_match z i j).mp hk,?_⟩
    simp [lookup,he,input_left]
  · change Fin.natAdd m j = k at hj
    subst k
    exact (right_miss z i j hk).elim

theorem input_cost (a b m n : ℕ) :
    From (fun z : Source a b m n => z) input ((m+n)*((a+1)*2+2)) := by
  apply From.tab
  intro i
  obtain ⟨j|j,hj⟩ := finSumFinEquiv.surjective i
  · change Fin.castAdd n j = i at hj
    subst i
    simp_rw [input_left]
    have h := (From.self (fun z : Source a b m n => z)).fst.get j
    exact ((h.fst.map (pack_cost a false)).pair h.snd).weaken (by omega)
  · change Fin.natAdd m j = i at hj
    subst i
    simp_rw [input_right]
    let init := fun z : Source a b m n => z
    have h := (From.self init).snd.get j
    exact ((h.map (pack_cost a true)).pair (const init (0 : Word b))).weaken (by omega)

def cost (a b m n : ℕ) :=
  (m+n)*((a+1)*2+2) + nodes a b (m+n) + n*(2+b*3)

theorem lookup_cost (a b m n : ℕ) :
    From (fun z : Source a b m n => z) lookup (cost a b m n) := by
  have h := (input_cost a b m n).trans ((answer_cost a b (m+n)).restrict input)
  refine h.trans (t:=n*(2+b*3)) ?_
  apply From.tab
  intro i
  let r := fun z : Source a b m n => answer (input z)
  have u := (From.self r).get (Fin.natAdd m i)
  have hm := (u.fst.pair (u.snd.snd.snd.pair (const r (0 : Word b)))).map
    (RoutingCircuit.select (Word b))
  exact (u.fst.pair hm).weaken (by rw [width_word]; omega)

end FourierSchur.LabelRankJoin

end
end

-- Label Rank Cost
section

/-! # Linear dependence on the alphabet bit length in all label routing -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelRankCost
open LabelRank
variable {n d u v m k x : ℕ}

def mass (n d : ℕ) :=
  n*(Nat.clog 2 (n+1)+Nat.clog 2 d)*(Nat.clog 2 (n+1))^3

theorem budget_eq (n d : ℕ) : budget n d = 100000000 * mass n d := by
  unfold budget mass
  ring

theorem logpos (hn : 2 ≤ n) : 1 ≤ Nat.clog 2 (n+1) :=
  Nat.clog_pos (by decide) (by omega)

theorem mass_ge (d : ℕ) (hn : 2 ≤ n) : n ≤ mass n d := by
  have h := logpos hn
  exact (Nat.le_mul_of_pos_right _ (show 0 < Nat.clog 2 (n+1) + Nat.clog 2 d by omega)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos h _))

theorem small (hn : 2 ≤ n) (hm : m ≤ 2*n)
    (hx : x ≤ k*(Nat.clog 2 (n+1)+Nat.clog 2 d)) : m*x ≤ 2*k * mass n d := by
  have h := logpos hn
  calc
    _ ≤ 2*n*(k*(Nat.clog 2 (n+1)+Nat.clog 2 d)) := Nat.mul_le_mul hm hx
    _ = 2*k*(n*(Nat.clog 2 (n+1)+Nat.clog 2 d)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos h _))

theorem node_bound (hn : 2 ≤ n) (hm : 0 < m) (hm' : m ≤ 2*n)
    (he : u+v = Nat.clog 2 (n+1)+Nat.clog 2 d) :
    SortedJoin.nodes u v m ≤ 10000000 * mass n d := by
  let a := Nat.clog 2 (n+1)
  let b := Nat.clog 2 d
  have ha : 1 ≤ a := logpos hn
  have hl : Nat.clog 2 (2*m) ≤ 3*a := by
    refine le_trans (b:=a+2) (Nat.clog_le_of_le_pow ?_) (by omega)
    rw [pow_add]
    have hs : n+1 ≤ 2^a := Nat.le_pow_clog (by decide) _
    omega
  have ht : u+v+Nat.clog 2 (2*m) ≤ 4*(a+b) := by
    change u+v = a+b at he
    omega
  have h₀ : SortedJoin.nodes u v m ≤ SortedJoin.budget u v m := by
    have h := SortedJoin.budget_bound u v m hm
    omega
  refine h₀.trans ?_
  unfold SortedJoin.budget
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 130000 hm') ht)
    (Nat.pow_le_pow_left hl 2)).trans ?_
  calc
    _ = 9360000 * (n*(a+b)*a^2) := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by decide)))

theorem scan_bound (hn : 2 ≤ n) (d : ℕ) :
    LabelRankScan.cost (Nat.clog 2 d) (Nat.clog 2 (n+1)) n ≤ 11000000 * mass n d := by
  have hm := mass_ge d hn
  have ha := logpos hn
  have h₁ := node_bound (n:=n) (d:=d) (m:=n) (u:=Nat.clog 2 d) (v:=Nat.clog 2 (n+1))
    hn (by omega) (by omega) (Nat.add_comm _ _)
  have h₂ := small (d:=d) (x:=LabelRankScan.step (Nat.clog 2 d) (Nat.clog 2 (n+1)))
    (k:=32) hn (Primitives.width_clog_lt n hn).le (by unfold LabelRankScan.step; omega)
  unfold LabelRankScan.cost StableRouting.count
  omega

theorem join_bound (hn : 2 ≤ n) (d : ℕ) (hu : u ≤ n) (hv : v ≤ n) (hm : 0 < u+v) :
    (u+v)*((Nat.clog 2 (n+1)+1)*2+2) +
      SortedJoin.nodes (Nat.clog 2 (n+1)) (Nat.clog 2 d) (u+v) +
      v*(2+Nat.clog 2 d*3) ≤ 11000000 * mass n d := by
  have ha := logpos hn
  have h₀ := node_bound (d:=d) (u:=Nat.clog 2 (n+1)) (v:=Nat.clog 2 d)
    hn hm (by omega) rfl
  have h₁ := small (d:=d) (x:=(Nat.clog 2 (n+1)+1)*2+2) (k:=6) (m:=u+v) hn
    (by omega) (by omega)
  have h₂ := small (d:=d) (x:=2+Nat.clog 2 d*3) (k:=5) (m:=v) hn
    (by omega) (by omega)
  omega

theorem cast_bound (hn : 2 ≤ n) (d : ℕ) :
    n*(7*Nat.clog 2 d+9) ≤ 32 * mass n d := by
  have ha := logpos hn
  exact small (d:=d) (k:=16) hn (by omega) (by omega)

end FourierSchur.LabelRankCost

end
end

-- Label Rank Sorted
section

/-! # The scan along a sorted word returns the exact zero-based ranks -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open BitCircuit RoutingCircuit RoutingRecord StableRouting RestoreRouting LabelRankBits
open LabelRankScan (tally read unsort)
variable {n d : ℕ}

def data (x : Fin n → Fin d) : Data (Nat.clog 2 d) 0 n :=
  fun i => (letter (x i),0)

theorem data_cost (n d : ℕ) :
    From (fun x : Fin n → Fin d => x) data (n*2) := by
  apply From.tab
  intro i
  let init := fun x : Fin n → Fin d => x
  exact (((From.self init).get i).map (widen_cost d)).pair (const init (0 : Word 0))

theorem rank_first (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i ≤ j → x (σ i) ≤ x (σ j)) (i : Fin n) (hi : i.val = 0) :
    (rank x (σ i)).val = 0 := by
  obtain ⟨j,hj⟩ := rank_surj x 0 (Nat.zero_lt_of_lt (position x (σ i)).isLt)
  obtain ⟨u,rfl⟩ := σ.surjective j
  exact Nat.eq_zero_of_le_zero ((show (rank x (σ i)).val ≤ (rank x (σ u)).val from
    rank_mono x _ _ (ho i u (by omega))).trans_eq hj)

theorem rank_next (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n))
    (ho : ∀ i j, i ≤ j → x (σ i) ≤ x (σ j)) (i j : Fin n) (hi : i.val+1 = j.val) :
    (rank x (σ j)).val = (rank x (σ i)).val + if x (σ i) < x (σ j) then 1 else 0 := by
  split
  · rename_i h
    have hl : (rank x (σ i)).val < (rank x (σ j)).val := (rank_lt_iff x _ _).mpr h
    by_contra! hh
    have hlt : (rank x (σ i)).val + 1 < (rank x (σ j)).val := by omega
    obtain ⟨u,hu⟩ := rank_surj x _ (hlt.trans (position x (σ j)).isLt)
    obtain ⟨v,rfl⟩ := σ.surjective u
    by_cases he : v ≤ i
    · have he' : (rank x (σ v)).val ≤ (rank x (σ i)).val := rank_mono x _ _ (ho _ _ he)
      omega
    · have he' : (rank x (σ j)).val ≤ (rank x (σ v)).val := rank_mono x _ _ (ho _ _ (by omega))
      omega
  · rename_i h
    have he := le_antisymm (le_of_not_gt h) (ho i j (by omega))
    rw [(rank_eq_iff x _ _).mpr he]
    omega

theorem tally_rank (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n))
    (hr : ∀ i : Fin n, read (data x) i.val = letter (x (σ i)))
    (ho : ∀ i j, i ≤ j → x (σ i) ≤ x (σ j)) (i : ℕ) (hi : i < n) :
    (tally (Nat.clog 2 (n+1)) (data x) i).toNat = (rank x (σ ⟨i,hi⟩)).val := by
  induction i with
  | zero =>
    rw [rank_first x σ ho _ rfl]
    simp [tally]
  | succ i ih =>
    let u : Fin n := ⟨i,by omega⟩
    let v : Fin n := ⟨i+1,hi⟩
    have hread : read (data x) i = letter (x (σ u)) := hr u
    have hread' : read (data x) (i+1) = letter (x (σ v)) := hr v
    have hinc : (letter (x (σ u)) < letter (x (σ v))) ↔ x (σ u) < x (σ v) := Iff.rfl
    have hstep := rank_next x σ ho u v rfl
    have hmod := (rank x (σ v)).isLt
    have hone : (1 : BitVec (Nat.clog 2 (n+1))).toNat = 1 := by
      have h : 1 < 2^Nat.clog 2 (n+1) :=
        lt_of_lt_of_le (by omega : 1 < n+1) (Nat.le_pow_clog (by decide) _)
      change 1 % _ = 1
      exact Nat.mod_eq_of_lt h
    rw [tally,BitVec.toNat_add,hread,hread',ih u.isLt]
    simp only [decide_eq_true_eq,hinc]
    change ((rank x (σ u)).val +
      (if x (σ u) < x (σ v) then 1 else 0 : BitVec (Nat.clog 2 (n+1))).toNat) % _ =
        (rank x (σ v)).val
    by_cases he : x (σ u) < x (σ v)
    · simp only [if_pos he,hone] at hstep ⊢
      rw [← hstep,Nat.mod_eq_of_lt hmod]
    · have hzero : (0 : BitVec (Nat.clog 2 (n+1))).toNat = 0 := by simp
      simp only [if_neg he,hzero] at hstep ⊢
      rw [← hstep,Nat.mod_eq_of_lt hmod]

theorem rank_value (x : Fin n → Fin d) (i : Fin n) :
    toWord (unsort (Nat.clog 2 (n+1)) (data x) i) = rank x i := by
  obtain ⟨σ,hσ,ho,_⟩ := SortedJoin.stable_all (data x)
  obtain ⟨j,rfl⟩ := σ.surjective i
  apply Fin.ext
  rw [unsort,restore_perm _ _ σ hσ]
  exact tally_rank x σ (LabelRankScan.read_pos (data x) σ hσ) ho j.val j.isLt

def rankCost (n d : ℕ) := n*2 + LabelRankScan.cost (Nat.clog 2 d) (Nat.clog 2 (n+1)) n

theorem rank_cost (n d : ℕ) :
    From (fun x : Fin n → Fin d => x) rank (rankCost n d) := by
  let w := Nat.clog 2 (n+1)
  have h := (data_cost n d).trans ((LabelRankScan.unsort_cost (Nat.clog 2 d) w n).restrict data)
  refine h.trans (t:=0) ?_
  apply From.wires
  intro i
  simp_rw [← rank_value]
  exact ((From.self _).get i).map (toWord_cost w)

end FourierSchur.LabelRank

end
end

-- Pulse Sparse
section

/-!
# Appendix H.1. Canonical sparse mode registers

A mode word may encode a whole tuple of auxiliary labels. Its all-zero value
denotes vacuum. Addresses have exactly p bits. The extra high bit in a stored
key distinguishes a vacant row from the genuine address zero.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.PulseSparse

abbrev Modes (p b : ℕ) := Word p → Word b
abbrev Requests (p K : ℕ) := Fin K → Option (Word p)
abbrev Row (p b : ℕ) := Word (p+1) × Word b
abbrev Table (p b m : ℕ) := Data (p+1) b m

variable {p b m K h : ℕ}

def key (a : Word p) : Word (p+1) := ⟨a.val,by
  rw [pow_succ]
  have := a.isLt
  omega⟩

def stop (p : ℕ) : Word (p+1) := ⟨2^p,by
  rw [pow_succ]
  have := Nat.two_pow_pos p
  omega⟩

def blank (p b : ℕ) : Row p b := (stop p,0)

theorem key_lt (a : Word p) : key a < stop p := a.isLt

theorem key_inj : Function.Injective (key (p := p)) :=
  fun _ _ h => Fin.ext (congrArg (fun v : Word (p+1) => v.val) h)

theorem key_mono : StrictMono (key (p := p)) := fun _ _ h => h

def support (x : Modes p b) : Finset (Word p) := Finset.univ.filter fun a => x a ≠ 0

theorem mem_support (x : Modes p b) (a : Word p) : a ∈ support x ↔ x a ≠ 0 := by
  simp [support]

def occupied (q : Requests p K) : Finset (Word p) :=
  Finset.univ.filter fun a => ∃ i, q i = some a

theorem mem_occupied (q : Requests p K) (a : Word p) :
    a ∈ occupied q ↔ ∃ i, q i = some a := by simp [occupied]

theorem occupied_le (q : Requests p K) : (occupied q).card ≤ K := by
  have h : (occupied q).image some ⊆ Finset.univ.image q := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,hi⟩ := (mem_occupied q a).mp ha
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hc := (Finset.card_le_card h).trans Finset.card_image_le
  simpa only [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fin] using hc

def domain (x : Modes p b) (q : Requests p K) := support x ∪ occupied q

theorem domain_le (x : Modes p b) (q : Requests p K) :
    (domain x q).card ≤ (support x).card + K :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left (occupied_le q) _)

theorem domain_same (x y : Modes p b) (q : Requests p K)
    (ha : ∀ a, a ∉ occupied q → x a = y a) : domain x q = domain y q := by
  ext a
  by_cases h : a ∈ occupied q
  · simp [domain,h]
  · simp [domain,h,mem_support,ha a h]

theorem acquired (x y : Modes p b) (q : Requests p K)
    (ha : ∀ a, a ∉ occupied q → x a = y a) : support y ⊆ domain x q := by
  rw [domain_same x y q ha]
  exact Finset.subset_union_left

/-- The canonical array is defined on the entire input type, including
truncation when the domain is too large. Only full arrays are used in Rep. -/
def rows (m : ℕ) (x : Modes p b) (S : Finset (Word p)) (i : Fin m) : Row p b :=
  if hi : i.val < S.card then
    let a := S.orderEmbOfFin rfl ⟨i.val,hi⟩
    (key a, x a)
  else blank p b

structure Rep (x : Modes p b) (S : Finset (Word p)) (t : Table p b m) : Prop where
  sorted : Monotone (fun i => (t i).1)
  sound : ∀ i, t i = blank p b ∨ ∃ a ∈ S, t i = (key a, x a)
  hit : ∀ a ∈ S, ∃ i, t i = (key a, x a)
  unique : ∀ i j a, (t i).1 = key a → (t j).1 = key a → i = j

theorem rows_rep (m : ℕ) (x : Modes p b) (S : Finset (Word p)) (hs : S.card ≤ m) :
    Rep x S (rows m x S) := by
  constructor
  · intro i j hij
    change (rows m x S i).1 ≤ (rows m x S j).1
    by_cases hj : j.val < S.card
    · have hi : i.val < S.card := (Fin.le_def.mp hij).trans_lt hj
      simp only [rows,dif_pos hi,dif_pos hj]
      exact key_mono.monotone ((S.orderEmbOfFin rfl).monotone hij)
    · rw [rows,rows,dif_neg hj]
      split
      · exact (key_lt _).le
      · exact le_rfl
  · intro i
    rw [rows]
    split
    · exact Or.inr ⟨_,S.orderEmbOfFin_mem rfl _,rfl⟩
    · exact Or.inl rfl
  · intro a ha
    have h : a ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact ha
    obtain ⟨j,rfl⟩ := h
    refine ⟨⟨j.val,j.isLt.trans_le hs⟩,?_⟩
    simp only [rows,dif_pos j.isLt]
  · intro i j a hi hj
    have aux (k : Fin m) (e : (rows m x S k).1 = key a) :
        ∃ h : k.val < S.card, S.orderEmbOfFin rfl ⟨k.val,h⟩ = a := by
      rw [rows] at e
      split at e
      · exact ⟨_,key_inj e⟩
      · exact ((key_lt a).ne e.symm).elim
    obtain ⟨u,hu⟩ := aux i hi
    obtain ⟨v,hv⟩ := aux j hj
    exact Fin.ext (congrArg (fun v : Fin S.card => v.val) ((S.orderEmbOfFin rfl).injective (hu.trans hv.symm)))

variable {x : Modes p b} {S : Finset (Word p)} {t u : Table p b m}

theorem Rep.key_le (ht : Rep x S t) (i : Fin m) : (t i).1 ≤ stop p := by
  rcases ht.sound i with h | ⟨a,_,h⟩
  · rw [h]; exact le_rfl
  · rw [h]; exact (key_lt a).le

theorem Rep.value (ht : Rep x S t) (i : Fin m) (a : Word p) (h : (t i).1 = key a) :
    a ∈ S ∧ (t i).2 = x a := by
  rcases ht.sound i with e | ⟨a',ha',e⟩
  · rw [e] at h
    exact ((key_lt a).ne h.symm).elim
  · rw [e] at h ⊢
    rw [← key_inj h]
    exact ⟨ha',rfl⟩

theorem Rep.key_order (ht : Rep x S t) (hu : Rep x S u) (i : Fin m)
    (he : ∀ j, j < i → t j = u j) : (u i).1 ≤ (t i).1 := by
  rcases ht.sound i with h | ⟨a,ha,h⟩
  · rw [h]; exact hu.key_le i
  obtain ⟨j,hj⟩ := hu.hit a ha
  have hij : i ≤ j := by
    by_contra! hji
    have h' := (he j hji).trans hj
    exact hji.ne (ht.unique j i a (congrArg Prod.fst h') (congrArg Prod.fst h))
  have hc : (u i).1 ≤ (u j).1 := hu.sorted hij
  rw [hj] at hc
  rw [h]
  exact hc

theorem Rep.ext (ht : Rep x S t) (hu : Rep x S u) : t = u := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := le_antisymm (hu.key_order ht i (fun j hj => (ih j hj).symm))
      (ht.key_order hu i ih)
    rcases ht.sound i with e | ⟨a,_,e⟩
    · rcases hu.sound i with e' | ⟨a,_,e'⟩
      · exact e.trans e'.symm
      · rw [e,e'] at h
        exact ((key_lt a).ne h.symm).elim
    · rw [e] at h ⊢
      exact Prod.ext h (hu.value i a h.symm).2.symm

end FourierSchur.PulseSparse

end
end

-- Rect Mark
section

/-! # Appendix D.3. Batched marking of a rectangular array

A key consists of a validity flag, a column and a row. Every request
has a true validity flag. The match bit of the sorted join therefore
ignores all addresses beyond the occupied prefix. Multiple occurrences
and repeated requests are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectMark
open BitCircuit RoutingCircuit RoutingRecord SparseLookup
variable {X A B : Type} [Encoding A] [Encoding B] {w N : ℕ}

/-- The same wires read as an integer key. -/
def digits (w : ℕ) : Word w ≃ Model.Bits w :=
  Equiv.ofBijective (fun v i => code v (Fin.cast (SortedJoin.width_word w).symm i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro v u h
      apply Encoding.inj
      funext i
      exact congrFun h (Fin.cast (SortedJoin.width_word w) i),
      by simp [Model.Bits,Word]⟩)

def addr (b : B) : Word (width B) := (digits (width B)).symm (code b)

theorem addr_inj : Function.Injective (addr (B:=B)) :=
  (digits (width B)).symm.injective.comp Encoding.inj

theorem addr_cost (B : Type) [Encoding B] : HasCost (addr (B:=B)) 0 := by
  refine HasCost.rewire (Fin.cast (SortedJoin.width_word (width B))) ?_
  intro b
  funext i
  exact (congrFun ((digits (width B)).apply_symm_apply (code b))
    (Fin.cast (SortedJoin.width_word (width B)) i)).symm

def found (d q : Arr w N) (i : Fin N) : Bool :=
  (SortedJoin.answer (merged (fun j => (d j,d j)) q) (Fin.natAdd N i)).1

theorem found_iff (d q : Arr w N) (i : Fin N) :
    found d q i = true ↔ ∃ j, d j = q i := by
  let t : Table w N := fun j => (d j,d j)
  have hi : SortedJoin.updateBit (merged t q (Fin.natAdd N i)).1 = false := by
    rw [right]
    exact SortedJoin.update_pack _ true
  change (SortedJoin.answer (merged t q) (Fin.natAdd N i)).1 = true ↔ _
  rcases SortedJoin.exact_spec (merged t q) (Fin.natAdd N i) hi with
    ⟨he,hn⟩ | ⟨j,hj,_,he⟩
  · rw [he]
    constructor
    · intro h
      contradiction
    · rintro ⟨j,hj⟩
      exfalso
      apply hn (Fin.castAdd N j)
      rw [SortedJoin.Match,left,right]
      simp [SortedJoin.update_pack,SortedJoin.key_pack,t,hj]
  · rw [he]
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    cases j using Fin.addCases with
    | left j =>
      refine ⟨j,?_⟩
      simpa only [left,right,SortedJoin.key_pack,t] using hj.2
    | right j =>
      have hv := hj.1
      rw [right] at hv
      simp [SortedJoin.update_pack] at hv

theorem found_cost {u : X → A} {d q : X → Arr w N} (hn : 0 < N)
    (hs : N+N ≤ 8*2^w) (hd : From u d 0) (hq : From u q 0) :
    From u (fun x => found (d x) (q x)) ((N+N)*rate w) := by
  have ht : From u (fun x j => (d x j,d x j)) 0 :=
    From.wires fun j => (hd.get j).pair (hd.get j)
  have m := merged_cost ht hq
  have h := m.trans ((SortedJoin.answer_cost _ _ _).restrict
    (fun x => merged (fun j => (d x j,d x j)) (q x)))
  have hb := lookup_bound w N N hn hs
  let y := fun x => SortedJoin.answer (merged (fun j => (d x j,d x j)) (q x))
  have hy : From y (fun x => found (d x) (q x)) 0 := by
    apply From.wires
    intro i
    exact ((From.self y).get (Fin.natAdd N i)).fst
  have hc : (N+N)*((w+1)*2) + SortedJoin.nodes w w (N+N) ≤ (N+N)*rate w :=
    (Nat.le_add_right _ (N*(w*3))).trans hb
  exact (h.trans hy).weaken hc

abbrev Key (N : ℕ) := Bool × Fin (N+1) × Fin (N+1)

def budget (N : ℕ) : ℕ :=
  N*(2+(4*Nat.clog 2 (N+1)+5)) + 2 + (N+N)*rate (width (Key N))

theorem mark_cost (hN : 2 ≤ N) {a : X → A} {k : X → Fin (N+1)}
    {c r : X → Fin N → Fin (N+1)} (hk : From a k 0) (hc : From a c 0) (hr : From a r 0)
    (q : Fin N → Fin (N+1) × Fin (N+1)) :
    From a (fun x i => decide (∃ j : Fin N, j.val < (k x).val ∧
      (c x j,r x j) = q i)) (budget N) := by
  let d := fun (x : X) (j : Fin N) =>
    addr (decide (j.val < (k x).val),c x j,r x j)
  let v := fun i : Fin N => addr (true,q i)
  have hd : From a d (N*(2+(4*Nat.clog 2 (N+1)+5))) := by
    apply From.tab
    intro j
    have hj : From a (fun _ => j.castSucc) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
    have h := (hk.pair hj).map (show HasCost _ _ from fin_compare (N+1))
    exact (h.pair ((hc.get j).pair (hr.get j))).map (addr_cost _)
  have hv : From a (fun _ => v) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hw : Nat.clog 2 (N+1) ≤ width (Key N) := by
    change Nat.clog 2 (N+1) ≤ 1+(Nat.clog 2 (N+1)+Nat.clog 2 (N+1))
    omega
  have hs : N+N ≤ 8*2^(width (Key N)) := by
    have := (Nat.le_pow_clog (by decide : 1 < 2) (N+1)).trans
      (Nat.pow_le_pow_right (by decide) hw)
    omega
  have p := From.self (fun x => (d x,v))
  refine from_eq ((hd.pair hv).trans (found_cost (by omega) hs p.fst p.snd)) ?_
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [found_iff,d,v,addr_inj.eq_iff,Prod.mk.injEq,decide_eq_true_eq]

theorem budget_bound : ∃ C : ℕ, ∀ N, 2 ≤ N →
    budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by
  refine ⟨160000010,fun N hN => ?_⟩
  let b := Nat.clog 2 (N+1)
  change N*(2+(4*b+5)) + 2 + (N+N)*(10000000*(1+(b+b)+1)^3) ≤ 160000010*N*(b+1)^3
  have h : b+1 ≤ (b+1)^3 := Nat.le_self_pow (by decide) _
  nlinarith only [Nat.mul_le_mul_left N h,Nat.zero_le (N*b),hN]

end FourierSchur.RectMark

end
end

-- Small Valid Lookup
section

/-! # Lemma A.7. Deterministic lookup with missing and repeated keys -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit RoutingCircuit RoutingRecord SparseLookup

variable {m n w : ℕ}

def fetch (d : Table w m) (q : Arr w n) (i : Fin n) : Bool × Word w :=
  let r := SortedJoin.answer (merged d q) (Fin.natAdd m i)
  (r.1,r.2.2.2)

theorem fetch_spec (d : Table w m) (q : Arr w n) (i : Fin n) :
    ((fetch d q i).1 = false ∧ ∀ j, (d j).1 ≠ q i) ∨
    ∃ j : Fin m, (d j).1 = q i ∧ (∀ r, (d r).1 = q i → r ≤ j) ∧
      fetch d q i = (true,(d j).2) := by
  have hi : SortedJoin.updateBit (merged d q (Fin.natAdd m i)).1 = false := by
    rw [right]
    exact SortedJoin.update_pack _ true
  have hm (r : Fin m) :
      SortedJoin.Match (merged d q) (Fin.natAdd m i) (Fin.castAdd n r) ↔ (d r).1 = q i := by
    simp [SortedJoin.Match,left,right,SortedJoin.update_pack,SortedJoin.key_pack]
  rcases SortedJoin.exact_spec (merged d q) (Fin.natAdd m i) hi with
    ⟨he,hn⟩ | ⟨j,hj,hmax,he⟩
  · exact Or.inl ⟨he,fun r hr => hn _ ((hm r).mpr hr)⟩
  cases j using Fin.addCases with
  | left j =>
    refine Or.inr ⟨j,(hm j).mp hj,fun r hr => ?_,?_⟩
    · exact hmax _ ((hm r).mpr hr)
    · simp only [fetch,he,left]
  | right j =>
    have h := hj.1
    simp [right,SortedJoin.update_pack] at h

theorem fetch_hit (d : Table w m) (q : Arr w n) (i : Fin n) :
    (fetch d q i).1 = true ↔ ∃ j, (d j).1 = q i := by
  rcases fetch_spec d q i with ⟨h,hn⟩|⟨j,hj,_,he⟩
  · exact ⟨fun hf => by simp [h] at hf,fun ⟨j,hj⟩ => (hn j hj).elim⟩
  exact ⟨fun _ => ⟨j,hj⟩,fun _ => by rw [he]⟩

theorem fetch_eq {d : Table w m} {q r : Arr w n} {i j : Fin n}
    (he : q i = r j) (hh : (fetch d q i).1 = true) :
    fetch d q i = fetch d r j := by
  rcases fetch_spec d q i with ⟨hf,_⟩|⟨p,hp,hpm,hpe⟩
  · simp [hf] at hh
  rcases fetch_spec d r j with ⟨_,hn⟩|⟨s,hs,hsm,hse⟩
  · exact (hn p (hp.trans he)).elim
  obtain rfl := le_antisymm (hsm p (hp.trans he)) (hpm s (hs.trans he.symm))
  exact hpe.trans hse.symm

theorem fetch_cost (w m n : ℕ) (hn : 0 < n) (hs : m+n ≤ 8*2^w) :
    HasCost (fun z : Table w m × Arr w n => fetch z.1 z.2) ((m+n)*rate w) := by
  let u := fun z : Table w m × Arr w n => z
  have h := (merged_cost (From.self u).fst (From.self u).snd).trans
    ((SortedJoin.answer_cost w w (m+n)).restrict (fun z : Table w m × Arr w n => merged z.1 z.2))
  let y := fun z : Table w m × Arr w n => SortedJoin.answer (merged z.1 z.2)
  have a : From y (fun z => fetch z.1 z.2) 0 := by
    apply From.wires
    intro i
    have b := (From.self y).get (Fin.natAdd m i)
    exact b.fst.pair b.snd.snd.snd
  obtain ⟨f,hf,he⟩ := (h.trans a).weaken (show _ ≤ (m+n)*rate w by
    have := lookup_bound w m n hn hs
    omega)
  have hf' : f = fun z => fetch z.1 z.2 := funext he
  rwa [hf'] at hf

end FourierSchur.SmallValid

end
end

-- Sparse Forward
section

/-! # Lemma 4.3. Circuits for products of Fisher–Yates swaps

A complete sparse table uses two entries per source address, including
repeated destinations. Concatenated address lists and swap destinations
come from fixed wires. The two child products act by two batched lookups.
-/
set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
open FourierSchur.Fisher FourierSchur.SparseLookup
namespace FourierSchur.SparseForward

variable {X A : Type} [Encoding A] {u : X → A} {w d l k : ℕ}

theorem zip {a b : X → Arr w k} (ha : From u a 0) (hb : From u b 0) :
    From u (fun x i => (a x i,b x i)) 0 :=
  From.wires (fun i => (ha.get i).pair (hb.get i))

theorem first {a : X → Table w k} (ha : From u a 0) :
    From u (fun x i => (a x i).1) 0 :=
  From.wires (fun i => (ha.get i).fst)

theorem second {a : X → Table w k} (ha : From u a 0) :
    From u (fun x i => (a x i).2) 0 :=
  From.wires (fun i => (ha.get i).snd)

theorem const (u : X → A) (l d w : ℕ) :
    From u (fun _ (i : Fin (2^d)) => addr w (l+i.val)) 2 :=
  ⟨_,HasCost.const _ _,fun _ => rfl⟩

theorem keys_cost (t : X → Word w → Word w) (l d : ℕ) :
    From t (fun x => keys (t x) l d) 2 := by
  have h : From t (fun x => digit (t x) l d) 0 :=
    From.wires (fun i => (From.self t).get (addr w (l+i.val)))
  exact SparseLookup.append (const t l d w) h

theorem swap_table (t : X → Word w → Word w) (l : ℕ) :
    From t (fun x => table (t x) l 0) 2 := by
  have h := From.self (fun x => (t x,fun i : Fin (2^0) => addr w (l+i.val)))
  refine ((From.self t).pair (const t l 0 w)).trans (t := 0) ?_
  apply From.wires
  intro i
  cases i using Fin.addCases with
  | left j =>
    refine from_eq ((h.snd.get j).pair (h.fst.get (addr w l))) ?_
    intro x
    have hj : j.val = 0 := by have := j.isLt; simp at this; omega
    simp only [table,keys,Fin.append_left,hj,block_leaf,Nat.add_zero,Equiv.swap_apply_left]
  | right j =>
    refine from_eq ((h.fst.get (addr w l)).pair (h.snd.get j)) ?_
    intro x
    have hj : j.val = 0 := by have := j.isLt; simp at this; omega
    simp only [table,keys,Fin.append_right,hj,block_leaf,digit,Nat.add_zero,Equiv.swap_apply_right]

theorem act (t : X → Word w → Word w) (l d : ℕ) (q : X → Arr w k)
    (hs : (2^d+2^d)+k ≤ 8*2^w) (hd : From u (fun x => table (t x) l d) 0)
    (hq : From u q 0) :
    From u (fun x i => block (t x) l (2^d) (q x i)) (((2^d+2^d)+k)*rate w) :=
  SparseLookup.lookup (fun x y => block (t x) l (2^d) y) hs hd hq
    (fun _ _ => rfl) (fun x => table_miss (t x) l d)

def charge (w d : ℕ) := 8*2^d*(d+1)*rate w

theorem merge_bound (w d : ℕ) :
    (charge w d + charge w d + 2) +
      (((2^d+2^d)+(2^(d+1)+2^(d+1)))*rate w) +
      (((2^d+2^d)+(2^(d+1)+2^(d+1)))*rate w) ≤ charge w (d+1) := by
  have h : 1 ≤ 2^d * rate w := Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 2^d) (rate_pos w)
  unfold charge
  rw [pow_succ]
  nlinarith only [h]

theorem uncharged {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v 0) (g : From u z s) :
    From u (fun x => (v x,z x)) s := by
  simpa only [Nat.zero_add] using h.pair g

theorem tail {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v s) (g : From v z 0) :
    From u z s := by
  simpa only [Nat.add_zero] using h.trans g

theorem head {B C : Type} [Encoding B] [Encoding C] {v : X → B} {z : X → C}
    {s : ℕ} (h : From u v 0) (g : From v z s) :
    From u z s := by
  simpa only [Nat.zero_add] using h.trans g

theorem table_cost (t : X → Word w → Word w) (l d : ℕ) (hd : d ≤ w) :
    From t (fun x => table (t x) l d) (charge w d) := by
  induction d generalizing l with
  | zero =>
    refine (swap_table t l).weaken ?_
    exact (by decide : 2 ≤ 8*2^0*(0+1)).trans (Nat.le_mul_of_pos_right _ (rate_pos w))
  | succ d ih =>
    have hl := ih l (by omega)
    have hr := ih (l+2^d) (by omega)
    have hk := keys_cost t l (d+1)
    have hs : (2^d+2^d)+(2^(d+1)+2^(d+1)) ≤ 8*2^w := by
      have h : 2^d ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ]
      omega
    let u := fun x => ((table (t x) l d,table (t x) (l+2^d) d),keys (t x) l (d+1))
    have hu := From.self u
    have h₁ := act t l d (fun x => keys (t x) l (d+1)) hs hu.fst.fst hu.snd
    let y := fun x i => block (t x) l (2^d) (keys (t x) l (d+1) i)
    let v := fun x => (u x,y x)
    have hv := From.self v
    have h₂ := act t (l+2^d) d y hs hv.fst.fst.snd hv.snd
    have h := (((hl.pair hr).pair hk).trans (uncharged hu h₁)).trans
      (uncharged hv.fst.snd h₂)
    let r := fun x i => block (t x) (l+2^d) (2^d) (y x i)
    have hz := From.self (fun x => (keys (t x) l (d+1),r x))
    have hpair := zip hz.fst hz.snd
    have hc := h.weaken (merge_bound w d)
    have hh := tail hc hpair
    have he (x : X) : (fun i => (keys (t x) l (d+1) i,r x i)) = table (t x) l (d+1) :=
      funext fun i => Prod.ext rfl (block_merge (t x) l d (keys (t x) l (d+1) i)).symm
    exact from_eq hh he

theorem forward {w : ℕ} (t : X → Word w → Word w) :
    From t (fun x i => block (t x) 0 (2^w) i) (charge w w) := by
  refine tail (table_cost t 0 w le_rfl) ?_
  apply From.wires
  intro i
  have h := From.self (fun x => table (t x) 0 w)
  refine from_eq (h.get (Fin.castAdd (2^w) i)).snd ?_
  intro x
  simp only [table,keys,Fin.append_left,Nat.zero_add,addr_id]

end FourierSchur.SparseForward

end
end

-- Tensor Pair Wire Bill
section

/-! # Section 8. Width and costs for a paired row and letter stream -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit
open GateBounds (bits)
variable {l a : ℕ}

abbrev Letters (l a : ℕ) := (Fin l → Fin (a+1)) × (Fin l → Fin a)
abbrev Joined (l a : ℕ) := Fin l → Fin ((a+1)*a)
def span (a : ℕ) := bits (a+1)+bits a

theorem fits (a : ℕ) : (a+1)*a ≤ 2^span a := by
  rw [span,pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem joined_width (a : ℕ) : width (Fin ((a+1)*a)) ≤ span a :=
  Nat.clog_le_of_le_pow (fits a)

theorem table_size (hl : l ≤ a^2) : (a+1)*a+l ≤ 8*2^span a := by
  nlinarith only [hl,fits a,Nat.zero_le a,Nat.zero_le (a^2)]

theorem span_le (a : ℕ) : span a+1 ≤ 2*(bits a+1) := by
  have h : bits (a+1) ≤ bits a+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have h : a ≤ 2^bits a := Nat.le_pow_clog (by decide) _
    have hp : 0 < 2^bits a := by positivity
    omega
  unfold span
  omega

theorem bill (ha : 2 ≤ a) (hl : l ≤ a^2) :
    192*((2 + l*(span a*2) + ((a+1)*a+l)*SparseLookup.rate (span a)) +
      (2 + l*(span a*2) + ((a+1)*a+l)*SparseLookup.rate (span a))) +
      3*(width (Letters l a)+width (Joined l a)) ≤
      1000000000000 * a^2 * (bits a+1)^3 := by
  have hp : 1 ≤ a^2*(bits a+1)^3 :=
    Nat.mul_pos (pow_pos (by omega) _) (by positivity)
  have hu : span a ≤ 2*(bits a+1)^3 :=
    (Nat.le_succ _).trans ((span_le a).trans
      (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) _)))
  have hm : (a+1)*a+l ≤ 3*a^2 := by nlinarith
  have h₀ : width (Letters l a) = l*span a := by
    simp only [Letters,width_product,width_function,Fintype.card_fin]
    rw [span,mul_add]
    rfl
  have h₁ : width (Joined l a) ≤ l*span a := by
    simp only [Joined,width_function,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (joined_width a)
  have hr := Nat.mul_le_mul hm (Nat.pow_le_pow_left (span_le a) 3)
  unfold SparseLookup.rate
  linarith only [hp,h₀,h₁,hr,Nat.mul_le_mul hl hu]

end FourierSchur.TensorPairWire

end
end

-- Refine Match Columns
section

/-! # Algorithm 4.2. The two physical columns preserve changes in the key amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped InnerProductSpace Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d h : ℕ}

theorem ket_sep {A : Type} [Encoding A] {x y : A} (hxy : x ≠ y) :
    ⟪ket (code x),ket (code y)⟫_ℂ = 0 := by
  have e : code x ≠ code y := Encoding.inj.ne hxy
  rw [ket,ket,EuclideanSpace.inner_single_left]
  simp [e]

theorem sum_diff {ι A : Type} [Fintype ι] [Encoding A] (x : ι → A)
    (hx : Function.Injective x) (f g : ι → ℂ) :
    ‖(∑ i, f i • ket (code (x i))) - (∑ i, g i • ket (code (x i)))‖ ^ 2 =
      ∑ i, ‖f i - g i‖^2 := by
  rw [← sum_sub_distrib]
  simp only [← sub_smul]
  rw [UniformDigit.pythagoras]
  · simp [norm_smul,ket]
  · intro i j e
    rw [inner_smul_left,inner_smul_right,ket_sep (hx.ne e),mul_zero,mul_zero]

def byKeys (l : Label n d) (f : Keys n h → ℂ) :=
  ∑ K, f K • ket (code (sorted l K))

def byRef (l : Label n d) (g : Keys n h → ℂ) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
    ∑ K, g K • ket (code (data l,K,tab T))

theorem byKeys_diff (l : Label n d) (f g : Keys n h → ℂ) :
    ‖byKeys l f - byKeys l g‖^2 = ∑ K, ‖f K - g K‖^2 :=
  sum_diff (sorted l) (sorted_injective l h) f g

theorem byRef_expand (l : Label n d) (g : Keys n h → ℂ) :
    byRef l g = ∑ p : SYT l.1 × Keys n h,
      (((Canonical.vectors l.1 l.2).coeff p.1:ℂ) * g p.2) • ket (code (data l,p.2,tab p.1)) := by
  rw [byRef,Fintype.sum_prod_type]
  simp only [smul_sum,smul_smul]

theorem byRef_diff (l : Label n d) (f g : Keys n h → ℂ) :
    ‖byRef l f - byRef l g‖^2 = ∑ K, ‖f K - g K‖^2 := by
  let x := fun p : SYT l.1 × Keys n h => (data l,p.2,tab p.1)
  have hx : Function.Injective x := by
    rintro ⟨T,K⟩ ⟨U,J⟩ e
    obtain ⟨ek,et⟩ := Prod.mk.inj (Prod.mk.inj e).2
    exact Prod.ext (tab_injective _ et) ek
  rw [byRef_expand,byRef_expand,sum_diff x hx,Fintype.sum_prod_type]
  simp only [← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← mul_sum,← sum_mul,(Canonical.vectors l.1 l.2).norm_sq,one_mul]

theorem label_sep {l r : Label n d} (he : l ≠ r) (p q : Keys n h × Tab n) :
    ⟪ket (code (data l,p)),ket (code (data r,q))⟫_ℂ = 0 :=
  ket_sep fun e => he (data_injective n d (Prod.mk.inj e).1)

theorem columns_sep {l r : Label n d} (he : l ≠ r) (f g u v : Keys n h → ℂ) :
    ⟪byKeys l f - byRef l g,byKeys r u - byRef r v⟫_ℂ = 0 := by
  simp only [byKeys,byRef,sorted,inner_sub_left,inner_sub_right,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,label_sep he,mul_zero,sum_const_zero,sub_zero]

end FourierSchur.RefineMatch

end
end

-- Uniform Digit Clean
section

/-! # Uniform digits directly from the bound
This circuit starts with only the retained upper bound. A reversible suffix OR
computes its width flags. The inverse suffix OR clears the flags on every
ideal output, so the error bound includes all work registers. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitClean
open Model NandCompiler UniformDigitCore UniformDigitPhase UniformDigit
open RoutingRecord (Word)
open Fisher (widthFlag)
variable {n w m : ℕ}

theorem xor_or (i j k : Fin n) (hi : i ≠ k) (hj : j ≠ k) :
    ∃ c : Circuit n, c.length ≤ 7 ∧ ∀ s : Bits n,
      run c (ket s) = ket (Function.update s k (s k ^^ (s i || s j))) := by
  obtain ⟨a,ha,ea⟩ := (Bennett.physical_library n).cx i k hi
  obtain ⟨b,hb,eb⟩ := (Bennett.physical_library n).cx j k hj
  obtain ⟨c,hc,ec⟩ := (Bennett.physical_library n).andXor i j k hi hj
  refine ⟨a ++ b ++ c,by simp only [List.length_append]; omega,fun s => ?_⟩
  rw [run_append,run_append,ea,eb,Function.update_self,Function.update_of_ne hj,
    Function.update_idem,ec,Function.update_self,Function.update_of_ne hi,
    Function.update_of_ne hj,Function.update_idem]
  cases s k <;> cases s i <;> cases s j <;> rfl

theorem set_left (x : Bits n) (y : Bits m) (i : Fin n) (v : Bool) :
    Function.update (join x y) (left n m i) v = join (Function.update x i v) y := by
  apply bits_ext
  · intro j
    by_cases he : j = i
    · subst j; simp [join_left]
    rw [Function.update_of_ne ((left_inj _ _).ne he),join_left,join_left,Function.update_of_ne he]
  · intro j
    rw [Function.update_of_ne ((separate _ _ i j).symm),join_right,join_right]

theorem set_right (x : Bits n) (y : Bits m) (i : Fin m) (v : Bool) :
    Function.update (join x y) (right n m i) v = join x (Function.update y i v) := by
  apply bits_ext
  · intro j
    rw [Function.update_of_ne (separate _ _ j i),join_left,join_left]
  · intro j
    by_cases he : j = i
    · subst j; simp [join_right]
    rw [Function.update_of_ne ((right_inj _ _).ne he),join_right,join_right,Function.update_of_ne he]

def F (w m : ℕ) := left (w+w+w) m ∘ left (w+w) w ∘ right w w

theorem apart (i j : Fin w) : X w m i ≠ F w m j :=
  (left_inj _ _).ne ((left_inj _ _).ne (separate _ _ i j))

theorem finj : Function.Injective (F w m) :=
  (left_inj _ _).comp ((left_inj _ _).comp (right_inj _ _))

def suffix (k : ℕ) (x : Word w) : Bits w :=
  fun j => if k ≤ j.val then widthFlag x j else false

theorem extend (x : Word w) (i : Fin w) :
    Function.update (suffix (i.val+1) x) i (widthFlag x i) = suffix i.val x := by
  funext j
  by_cases h : j = i
  · subst j; simp [suffix]
  rw [Function.update_of_ne h]
  have h' : i.val + 1 ≤ j.val ↔ i.val ≤ j.val := by omega
  simp [suffix,h']

theorem bit_width (x : Word w) (i : Fin w) (h : x.val < 2^(i.val+1)) :
    bits x i = widthFlag x i := by
  by_cases hx : 2^i.val ≤ x.val
  · simp [bits,widthFlag,hx,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx h]
  simp [bits,widthFlag,hx,Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hx)]

def prior (m : ℕ) (i : Fin w) : Fin (size w m) :=
  if h : i.val+1 < w then F w m ⟨i.val+1,h⟩ else X w m i

theorem prior_ne (i : Fin w) : prior m i ≠ F w m i := by
  unfold prior
  split
  · exact finj.ne (fun e => Nat.succ_ne_self _ (congrArg Fin.val e))
  · exact apart i i

theorem prior_read (x y : Word w) (t : Bits m) (i : Fin w) :
    (bits x i || key x (suffix (i.val+1) x) y t (prior m i)) = widthFlag x i := by
  unfold prior
  split
  · rename_i h
    simp only [key,F,Function.comp_apply,join_left,join_right,suffix,le_refl,if_true]
    by_cases hx : 2^(i.val+1) ≤ x.val
    · have hl : 2^i.val ≤ x.val := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
        (Nat.le_succ _)).trans hx
      simp [widthFlag,hx,hl]
    rw [bit_width x i (lt_of_not_ge hx)]
    simp [widthFlag,hx]
  · rename_i h
    have hx : x.val < 2^(i.val+1) := by rw [show i.val+1 = w by omega]; exact x.isLt
    simp only [key,X,Function.comp_apply,join_left,Bool.or_self,bit_width x i hx]

theorem write_one (m : ℕ) (i : Fin w) :
    ∃ c : Circuit (size w m), c.length ≤ 7 ∧ ∀ (x y : Word w) (t : Bits m),
      run c (ket (key x (suffix (i.val+1) x) y t)) = ket (key x (suffix i.val x) y t) := by
  obtain ⟨c,hc,ec⟩ := xor_or (X w m i) (prior m i) (F w m i) (apart i i) (prior_ne i)
  refine ⟨c,hc,fun x y t => ?_⟩
  have h₀ : key x (suffix (i.val+1) x) y t (F w m i) = false := by
    simp [key,F,join_left,join_right,suffix]
  rw [ec,h₀,Bool.false_xor,show key x (suffix (i.val+1) x) y t (X w m i) = bits x i by
      simp [key,X,join_left],prior_read]
  simp only [key,F,Function.comp_apply,set_left,set_right,extend]

theorem build (w m l k : ℕ) (h : k+l = w) :
    ∃ c : Circuit (size w m), c.length ≤ 7*l ∧ ∀ (x y : Word w) (t : Bits m),
      run c (ket (key x (zeros w) y t)) = ket (key x (suffix k x) y t) := by
  induction l generalizing k with
  | zero =>
    have he (x : Word w) : suffix k x = zeros w := by
      funext i
      simp [suffix,zeros,show ¬ k ≤ i.val by omega]
    exact ⟨[],by simp,fun x y t => by rw [he]; rfl⟩
  | succ l ih =>
    obtain ⟨c,hc,ec⟩ := ih (k+1) (by omega)
    obtain ⟨d,hd,ed⟩ := write_one m (⟨k,by omega⟩ : Fin w)
    refine ⟨c ++ d,by rw [List.length_append]; omega,fun x y t => ?_⟩
    rw [run_append,ec]
    exact ed x y t

theorem width (w m : ℕ) :
    ∃ c : Circuit (size w m), c.length ≤ 7*w ∧ ∀ (x y : Word w) (t : Bits m),
      run c (ket (key x (zeros w) y t)) = ket (key x (widthFlag x) y t) := by
  have he (x : Word w) : suffix 0 x = widthFlag x := by funext i; simp [suffix]
  simpa only [he] using build w m w 0 (Nat.zero_add w)

def init (x : Word w) (m : ℕ) : Space (size w m) := ket (key x (zeros w) 0 (zeros m))

def target (x : Word w) (m : ℕ) : Space (size w m) :=
  (Real.sqrt ((x.val:ℝ)+1) : ℂ)⁻¹ • ∑ y ∈ Finset.Iic x, ket (key x (zeros w) y (zeros m))

theorem clean (w b : ℕ) (hw : 0 < w) :
    ∃ c : Circuit (size w (steps b)), c.length ≤ cost w b + 14*w ∧
      ∀ α : Word w → ℂ,
        ‖run c (∑ x, α x • init x (steps b)) - (∑ x, α x • target x (steps b))‖ ≤
          ((2:ℝ)^b)⁻¹ ^ 8 * ‖WithLp.toLp 2 α‖ := by
  obtain ⟨f,hf,ef⟩ := width w (steps b)
  obtain ⟨c,hc,ec⟩ := digit w b hw
  refine ⟨f ++ c ++ dagger f,by simp only [List.length_append,dagger_cost]; omega,fun α => ?_⟩
  have ei (x : Word w) : run f (init x (steps b)) = input (tag x) (steps b) :=
    ef x 0 (zeros _)
  have et (x : Word w) : run f (target x (steps b)) = ideal x (steps b) := by
    rw [target,ideal,map_smul,map_sum]
    simp only [ef,spot,tag]
  rw [← LinearIsometryEquiv.norm_map (run f),map_sub,run_append,run_append,
    run_dagger,LinearIsometryEquiv.apply_symm_apply]
  simp only [map_sum,map_smul,ei,et]
  simpa only [map_sum,map_smul] using ec α

end FourierSchur.UniformDigitClean

end
end

-- Uniform Digit Error
section

set_option autoImplicit false
noncomputable section

namespace FourierSchur.UniformDigitError
open scoped InnerProductSpace

/-- Diagonal overlaps give dimension-independent error on coherent inputs. -/
theorem coherent {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (A B : I → Model.Space n) (ρ : I → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : ∀ i j, ⟪A i,A j⟫_ℂ = if i=j then 1 else 0)
    (hB : ∀ i j, ⟪B i,B j⟫_ℂ = if i=j then 1 else 0)
    (hAB : ∀ i j, ⟪B i,A j⟫_ℂ = if i=j then (ρ i : ℂ) else 0)
    (hρ : ∀ i, 1 - δ^2/2 ≤ ρ i) (β : I → ℂ) :
    ‖(∑ i, β i • A i) - (∑ i, β i • B i)‖ ≤ δ * ‖WithLp.toLp 2 β‖ := by
  have NA (i:I) : ‖A i‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hA, if_pos rfl]
    simp
  have NB (i:I) : ‖B i‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hB, if_pos rfl]
    simp
  let err (i:I) := A i - B i
  have hb (i:I) : ‖err i‖^2 ≤ δ^2 := by
    unfold err
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),NB,NA,hAB,if_pos rfl,
      RCLike.re_to_complex, Complex.ofReal_re]
    linarith [hρ i]
  have ho : ∀ i j, i ≠ j → ⟪β i • err i, β j • err j⟫_ℂ = 0 := by
    intro i j he
    unfold err
    rw [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
      inner_sub_right,hA,hB,hAB,← inner_conj_symm,hAB]
    simp [he,Ne.symm he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  change ‖∑ i, β i • err i‖^2 ≤ _
  rw [UniformDigit.pythagoras _ ho,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

end FourierSchur.UniformDigitError

end
end

-- Design SK Dense
section

/-! # Lemma 7.3. Generated subgroup density in the matrix operator norm -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DesignSK
open Model DenseLibrary
open scoped Matrix.Norms.L2Operator

abbrev Four := GroupU (Bits 2)

variable {I : Type*} (S : I → UnitaryOn 2)

def generated : Subgroup Four := Subgroup.closure (Set.range ((gateEquiv 2).symm ∘ S))

theorem realize (hc : closed S) {U : Four} (hu : U ∈ generated S) :
    ∃ w, value S w = gateEquiv 2 U := by
  unfold generated at hu
  induction hu using Subgroup.closure_induction with
  | mem U h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨[i],by simp [value]⟩
  | one => exact ⟨[],by simp [value]⟩
  | mul U V _ _ ih ih' =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ih'
    exact ⟨u++v,by rw [append,hu,hv,map_mul]⟩
  | inv U _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,_,hv⟩ := inverse S hc u
    exact ⟨v,by rw [hv,hu,map_inv]⟩

theorem member (w : List I) : (gateEquiv 2).symm (value S w) ∈ generated S := by
  induction w with
  | nil => simp [value]
  | cons i w ih =>
    change (gateEquiv 2).symm (S i * value S w) ∈ _
    rw [map_mul]
    exact (generated S).mul_mem (Subgroup.subset_closure ⟨i,rfl⟩) ih

theorem distance (U V : Four) :
    dist U V = ‖difference (gateEquiv 2 U) (gateEquiv 2 V)‖ := by
  let e := Matrix.toEuclideanCLM (n:=Bits 2) (𝕜:=ℂ)
  change dist U.val V.val = ‖e U.val - e V.val‖
  rw [← map_sub,dist_eq_norm,Matrix.l2_opNorm_toEuclideanCLM]

theorem dense_iff (hc : closed S) :
    dense S ↔ ∀ U : Four, special (gateEquiv 2 U) → U ∈ (generated S).topologicalClosure := by
  constructor
  · intro hd U hu
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨w,hw⟩ := hd _ hu _ (half_pos hδ)
    refine ⟨_,member S w,?_⟩
    rw [distance,MulEquiv.apply_symm_apply]
    exact hw.trans_lt (half_lt_self hδ)
  · intro hd V hV δ hδ
    obtain ⟨U,rfl⟩ := (gateEquiv 2).surjective V
    obtain ⟨A,hA,he⟩ := Metric.mem_closure_iff.mp (hd U hV) δ hδ
    obtain ⟨w,hw⟩ := realize S hc hA
    exact ⟨w,by rw [hw,← distance]; exact he.le⟩

end FourierSchur.DesignSK

end
end

-- Design SK Step
section

/-! # Lemma 7.3. Solovay–Kitaev refinement with a fixed wire order

The alphabet acts on one specific ordered pair. Each correction below
uses products and inverses of these words. No wire permutation is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignSK
open Model SpecialLibrary

variable {I : Type*} (S : I → UnitaryOn 2) {δ : ℝ} {k : ℕ}

theorem compile_pair (hc : closed S) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget S (δ^2) k) (p : UnitaryOn 2 × UnitaryOn 2) (hp : SKDecompose.Good δ p) :
    ∃ w : List I, w.length ≤ 4*k ∧ Near (value S w) (SKDecompose.comm p) (20*δ^3) := by
  obtain ⟨ha,hb,ea,eb⟩ := hp
  obtain ⟨u,hu,eu⟩ := h p.1 ha
  obtain ⟨v,hv,ev⟩ := h p.2 hb
  obtain ⟨w,hw,ew⟩ := commutator S hc u v
  refine ⟨w,by omega,?_⟩
  rw [ew]
  exact SKStability.stability p.1 p.2 (value S u) (value S v) hδ hδ' ea eb eu ev

theorem compile_list (hc : closed S) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Budget S (δ^2) k) (ps : List (UnitaryOn 2 × UnitaryOn 2))
    (hps : ∀ p ∈ ps, SKDecompose.Good δ p) :
    ∃ w : List I, w.length ≤ ps.length*(4*k) ∧
      Near (value S w) (SKDecompose.run ps) (ps.length*(20*δ^3)) := by
  induction ps with
  | nil =>
    refine ⟨[],Nat.zero_le _,fun x _ => ?_⟩
    change ‖x-x‖ ≤ _
    simp
  | cons p ps ih =>
    obtain ⟨u,hu,eu⟩ := compile_pair S hc hδ hδ' h p (hps p List.mem_cons_self)
    obtain ⟨v,hv,ev⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    refine ⟨v ++ u,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add hv hu
    · rw [append,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact near_comp eu ev

theorem residual_special {V U : UnitaryOn 2} (hv : special V) (hu : special U) :
    special (V.symm.trans U) := by
  have hi := LinearEquiv.det_mul_det_symm V.toLinearEquiv
  unfold special at hv hu
  rw [hv,one_mul] at hi
  change LinearMap.det (U.toLinearEquiv.toLinearMap.comp V.symm.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp,hu,one_mul]
  exact hi

theorem upgrade (hs : ∀ i, special (S i)) (hc : closed S)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : Budget S (δ^2) k) :
    Budget S (360*δ^3) (13*k) := by
  intro U hu
  obtain ⟨w,hw,ew⟩ := h U hu
  let V := value S w
  obtain ⟨ps,hp,hps,ep⟩ := SKDecompose.decompose_exact_count (V.symm.trans U)
    (residual_special (word_special S hs w) hu) hδ hδ'
    (SKStepCore.residual_error (V:=V) (U:=U) ew)
  obtain ⟨v,hv,ev⟩ := compile_list S hc hδ hδ' h ps hps
  change ps.length = 3 at hp
  rw [hp] at hv ev
  refine ⟨v ++ w,by rw [List.length_append]; omega,?_⟩
  rw [append]
  intro x hx
  have hx' := (V.norm_map x).trans hx
  have hh := ep (V x) hx'
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,norm_sub_rev] at hh
  change ‖value S v (V x)-U x‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (SKDecompose.run ps (V x)) _).trans ?_
  refine (add_le_add (ev _ hx') hh).trans ?_
  exact le_of_eq (by norm_num; ring)

def scale (n : ℕ) : ℝ := 1/4000 * (1/2)^n

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_small (n : ℕ) : scale n ≤ 1/4000 := by
  exact mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem refine_scale (n : ℕ) : 360 * scale n ^ 3 ≤ scale (n+1) ^ 2 := by
  have hh : scale (n+1) = scale n * (1/2) := by unfold scale; rw [pow_succ,mul_assoc]
  rw [hh]
  have he : 360 * scale n ≤ 1 / 4 := by linarith [scale_small n]
  calc
    _ = 360 * scale n * scale n ^ 2 := by ring
    _ ≤ 1/4 * scale n ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring

theorem iterate (hs : ∀ i, special (S i)) (hc : closed S) (h : Budget S (scale 0 ^ 2) k)
    (n : ℕ) : Budget S (scale n ^ 2) (13^n*k) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h' := upgrade S hs hc (scale_pos n) ((scale_small n).trans (by norm_num)) ih
    rw [pow_succ' (13:ℕ) n,mul_assoc (13:ℕ)]
    intro V hV
    obtain ⟨w,hw,ew⟩ := h' V hV
    exact ⟨w,hw,fun x hx => (ew x hx).trans (refine_scale n)⟩

end FourierSchur.DesignSK

end
end

-- SK Scales
section

/-! # Local dictionaries for finite synthesis

A level k table need only cover a ball of radius 2^(-k) about the identity.
Three lookups near half the scale furnish the commutator factors.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKScales
open Model Library SpecialLibrary

def r (k : ℕ) : ℝ := (2^k : ℝ)⁻¹
theorem pos (k : ℕ) : 0 < r k := by unfold r; positivity

theorem anti {a b : ℕ} (h : a ≤ b) : r b ≤ r a := by
  unfold r
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)

theorem small (k : ℕ) : r k ≤ 1 := (anti (Nat.zero_le k)).trans_eq (by norm_num [r])

theorem shift (a b : ℕ) : r (a+b) = r a / 2^b := by
  simp [r,pow_add,div_eq_mul_inv,mul_comm]

theorem coarser (k : ℕ) (hk : 2 ≤ k) : r (k-2) = 4 * r k := by
  have h := shift (k-2) 2
  rw [Nat.sub_add_cancel hk] at h
  linarith

theorem halved (k : ℕ) : r k ≤ r (k/2)^2 ∧ r (k/2)^2 ≤ 2 * r k := by
  have he : r (k/2)^2 = r (k/2+k/2) := by rw [shift,sq,div_eq_mul_inv]; rfl
  rw [he]
  refine ⟨anti (by omega),?_⟩
  have h := anti (show k ≤ k/2+k/2+1 by omega)
  rw [shift _ 1] at h
  linarith

theorem accumulated {k : ℕ} (hk : 100 ≤ k) :
    (8 * (2 * (r (k/2) / 2^46) * (2 * (4*r (k/2)) + r (k/2)/2^46))) +
    8 * (100 * r (k/2)^3) ≤ r k / 2^32 := by
  have h := anti (show 50 ≤ k/2 by omega)
  have h' : r (k/2) ≤ 1/1125899906842624 := h.trans_eq (by norm_num [r])
  have h₁ := mul_le_mul_of_nonneg_right h' (sq_nonneg (r (k/2)))
  linarith [(halved k).2,sq_nonneg (r (k/2))]

end FourierSchur.SKScales

end
end

-- Synthesis Cost
section

/-! Phase-sensitive synthesis at arbitrary real error, with natural logarithms.
The three extra units in the inverse-accuracy request also handle the upper
end of the error interval. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SynthesisCost
open Library Model SolovayKitaev

theorem precision {T : ℕ} {ε : ℝ} (hT : 0 < T) (he : 0 < ε) (hf : ε < 1/2) :
    ∃ r : ℕ, 1 / ((r:ℝ)+3) ≤ ε ∧
      (1 + (Nat.log 2 (T * (r+3)):ℝ)) ≤ (4 / Real.log 2) * Real.log (T / ε) := by
  let r := ⌈1 / ε⌉₊
  have hr : 1/ε ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ) < 1/ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ht' : (2:ℝ) ≤ T / ε := (le_div_iff₀ he).mpr (by linarith)
  have he' : (2:ℝ) ≤ 1 / ε := (le_div_iff₀ he).mpr (by linarith)
  have hh : ((T * (r+3) : ℕ):ℝ) ≤ 4 * (T / ε) := by
    push_cast
    rw [show 4 * (T / ε) = T * (4 * (1/ε)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨r, (div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (by linarith)
  · have hq := Real.log_le_log (by positivity) hh
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Nat.cast_ofNat] at hq
    have h2 := Real.log_le_log (by norm_num) ht'
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb := Real.natLog_le_logb (T * (r+3)) 2
    simp only [Nat.cast_ofNat, Real.logb] at hb
    apply (add_le_add_right hb 1).trans
    field_simp
    linarith

theorem arbitrary_error {G : Alphabet} (hc : Closed G) (hu : Universal G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Circuit n) (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ D : Circuit (n+1), Allowed G D ∧ C.length ≤ D.length ∧
        (D.length:ℝ) ≤ K * C.length * Real.log ((C.length:ℝ) / ε)^11 ∧
        Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry) ε := by
  obtain ⟨c,hc'⟩ := finite_synthesis hc hu
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((c:ℝ)+1) * (4 / Real.log 2)^11,by positivity,fun n C ε he hf => ?_⟩
  by_cases ht : C.length = 0
  · have hnil := List.length_eq_zero_iff.mp ht
    subst C
    refine ⟨[],fun _ h => (List.not_mem_nil h).elim,le_rfl,by simp,?_⟩
    intro x _
    change ‖clean n 1 x - clean n 1 x‖ ≤ ε
    simpa using he.le
  obtain ⟨r,hr,hl⟩ := precision (Nat.pos_of_ne_zero ht) he hf
  obtain ⟨D,ha,hb,hd,he'⟩ := hc' n r C
  refine ⟨D,ha,hb,?_,fun x hx => (he' x hx).trans hr⟩
  have hD := Nat.cast_le (α := ℝ) |>.mpr hd
  push_cast at hD
  refine hD.trans ?_
  rw [show ((c:ℝ)+1) * (4 / Real.log 2)^11 * C.length * Real.log ((C.length:ℝ) / ε)^11 =
    C.length * (((c:ℝ)+1) * ((4 / Real.log 2) * Real.log ((C.length:ℝ) / ε))^11) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hl 11) (by positivity)
      (by positivity)) (by positivity)

end FourierSchur.SynthesisCost

end
end

-- TM Letter Check
section

/-! A fixed symbol string can be recognized in one left-to-right scan.
The successful branch emits exactly one true bit. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMLetter
open Computability Model.Generation EffectiveLibraryScan EffectiveLibraryTime

def emptyReader : Reader Bool where
  initial := true
  next _ _ := false
  emit _ _ := []
  finish b := [.bit b]

theorem emptyReader_false (x : Tape) :
    scan emptyReader false x = [.bit false] := by
  induction x with
  | nil => rfl
  | cons a xs ih => exact ih

variable {S : Type}

def matchHead (c : Γ') (R : Reader S) : Reader (Option (Option S)) where
  initial := none
  next s a := match s with
    | none => if a = c then some (some R.initial) else some none
    | some none => some none
    | some (some u) => some (some (R.next u a))
  emit s a := match s with
    | some (some u) => R.emit u a
    | _ => []
  finish s := match s with
    | some (some u) => R.finish u
    | _ => [.bit false]

theorem matchHead_dead (c : Γ') (R : Reader S) (x : Tape) :
    scan (matchHead c R) (some none) x = [.bit false] := by
  induction x with
  | nil => rfl
  | cons a xs ih => exact ih

theorem matchHead_live (c : Γ') (R : Reader S) (u : S) (x : Tape) :
    scan (matchHead c R) (some (some u)) x = scan R u x := by
  induction x generalizing u with
  | nil => rfl
  | cons a xs ih =>
    exact congrArg (List.append (R.emit u a)) (ih (R.next u a))

theorem matchHead_read (c : Γ') (R : Reader S) (a : Γ') (xs : Tape) :
    read (matchHead c R) (a :: xs) = if a = c then read R xs else [.bit false] := by
  change scan (matchHead c R) (if a = c then some (some R.initial) else some none) xs = _
  split
  · exact matchHead_live _ _ _ _
  · exact matchHead_dead _ _ _

theorem reader_exists (t : Tape) :
    ∃ (S : Type) (_ : Finite S) (R : Reader S), ∀ x, read R x = [.bit (decide (x = t))] := by
  induction t with
  | nil =>
    refine ⟨Bool,inferInstance,emptyReader,?_⟩
    intro x
    cases x with
    | nil => rfl
    | cons a xs => exact emptyReader_false xs
  | cons c t ih =>
    obtain ⟨S,hS,R,hR⟩ := ih
    let _ := hS
    refine ⟨Option (Option S),inferInstance,matchHead c R,?_⟩
    intro x
    cases x with
    | nil => rfl
    | cons a xs =>
      rw [matchHead_read,hR]
      by_cases h : a = c <;> simp [h]

theorem poly_test (t : Tape) : Poly (fun x => [.bit (decide (x = t))]) := by
  obtain ⟨S,hS,R,hR⟩ := reader_exists t
  let _ := Fintype.ofFinite S
  rw [← funext hR]
  exact poly_read R

end FourierSchur.TMLetter

end
end

-- Phase Log Coherent
section

/-!
# Lemma 6.4 with variable word lengths and coherent control

The control label can include a length, a precision-preserving copy of
the parameter, and an arbitrary finite reference label. The sum-of-squares
estimate is on their orthogonal direct sum.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogCoherent
open HeckeEncoding PhaseLogHecke PhaseLogComplete PhaseLogCalls PhaseLogResult
open PhaseLogRetained Transport Matrix Set

def Wref (k d : ℕ) (a : ℝ) := atParameter (HeckeCharacter.realization k d) a

/-- The squared estimate in 6.4 is an operator norm guarantee, with no
    input-size loss even on the full labelled subspace. -/
theorem op_error {k d : ℕ} {T : HeckeTensor.Realization k d}
    {H : Matrix (Register k d) (Register k d) ℂ} {h ε : ℝ}
    (hε : 0 ≤ ε) (he : Accurate T H h ε) :
    ‖(Matrix.toEuclideanLin (H * atParameter T 0 - atParameter T h)).toContinuousLinearMap‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro v
  change ‖Matrix.toEuclideanLin (H * atParameter T 0 - atParameter T h) v‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq]
  let x : Labels k d → ℂ := fun i => v i
  change ∑ i, ‖((H * atParameter T 0 - atParameter T h) *ᵥ x) i‖ ^ 2 ≤ _
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec]
  exact he x

theorem coherent {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ (Γ : Type) [Fintype Γ] (k d : Γ → ℕ) (h : Γ → ℝ)
          (S : ∀ j : Γ, ℂ → Matrix (Register (k j) (d j)) (Register (k j) (d j)) ℂ),
          (∀ j, h j ∈ Icc (-1:ℝ) 0) →
          (∀ j, DifferentiableOn ℂ (S j) (Ω K)) →
          (∀ j, ∀ z ∈ Ω K, ‖S j z‖ ≤ Real.exp (C*K^r)) →
          (∀ j, ∀ a ∈ Icc (-1:ℝ) 0, (S j a)ᴴ * S j a = 1) →
          (∀ j, S j 0 = 1) →
          (∀ j, CarriesLines (HeckeCharacter.realization (k j) (d j)) (S j)) →
          (∀ j, program n p (h j) = (program n p (-1)).map (scale (-(h j))) ∧
            Inside (h j) (program n p (h j)) ∧
            ((program n p (h j)).length : ℝ) ≤ B*L^2) ∧
          ∀ x : ∀ j, Labels (k j) (d j) → ℂ,
            (∑ j, ∑ i, ‖(applied (S j) n p (h j) *ᵥ (Wref (k j) (d j) 0 *ᵥ x j) -
              Wref (k j) (d j) (h j) *ᵥ x j) i‖ ^ 2) ≤
              Real.exp (-A*L)^2 * ∑ j, ∑ a, ‖x j a‖^2 := by
  obtain ⟨B,hB,h⟩ := lemma_6_4 ha hc r
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,hp,hpl,h⟩ := h L hL
  refine ⟨p,hp,hpl,fun K hk hk' => ?_⟩
  obtain ⟨n,hn⟩ := h K hk hk'
  refine ⟨n,?_⟩
  intro Γ _ k d t S ht hs hb hu hz hg
  constructor
  · intro j
    obtain ⟨h₁,h₂,h₃,_⟩ := hn _ (ht j)
    exact ⟨h₁,h₂,h₃⟩
  · intro x
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact ((hn _ (ht j)).2.2.2 _ _ _ _ (hs j) (hb j) (hu j) (hz j) (hg j)).2 (x j)

end FourierSchur.PhaseLogCoherent

end
end

-- Phase Log Order
section

/-!
# Explicit linear degree and depth for Lemma 6.4

Both integers can be chosen from A, C, r and L alone. The first
parameter interval is strictly shorter than 1/(32K), including when
32K itself is a power of two. All further intervals double.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogOrder
open PhaseLogCalls PhaseLogComplete PhaseLogHecke PhaseLogLine PhaseLogOperator
open PhaseLogResult PhaseLogRetained Transport Matrix Set

def depth (C L : ℝ) := ⌈(6 + 2*C)*L⌉₊

def budget (C : ℝ) (r : ℕ) := 10 + 3*C + r*C

def factor (A C : ℝ) (r : ℕ) := 5*(A + 2*budget C r + 100)

def degree (A C : ℝ) (r : ℕ) (L : ℝ) := 2*⌈factor A C r * L⌉₊ + 1

variable {A C K L h : ℝ} {r : ℕ}

theorem depth_bound (hc : 0 ≤ C) (hl : 1 ≤ L) (r : ℕ) :
    ((depth C L + 1 : ℕ) : ℝ) ≤ budget C r * L := by
  have hp : 0 < L := by linarith
  have h : (depth C L : ℝ) < (6 + 2*C)*L + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold budget
  push_cast
  linarith [show 0 ≤ C*L by positivity, show 0 ≤ (r:ℝ)*C*L by positivity]

theorem depth_strict (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L)) :
    32*K < (2:ℝ)^(depth C L) := by
  have hs : 1/2 ≤ Real.log 2 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at he
    linarith
  have hp : 0 < K := by linarith
  have hc : (6 + 2*C)*L ≤ depth C L := Nat.le_ceil _
  have hu := (Real.log_le_iff_le_exp hp).mpr hk'
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_mul
    (by norm_num) hp.ne',show (32:ℝ) = 2^5 by norm_num,Real.log_pow,Real.log_pow]
  push_cast
  have hn : 5 ≤ (depth C L:ℝ) := by linarith [Real.log_nonneg (by linarith : 1 ≤ K)]
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hn)]

theorem degree_bound (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (r : ℕ) :
    Odd (degree A C r L) ∧ L ≤ degree A C r L ∧
      (degree A C r L:ℝ) ≤ (2 * factor A C r + 3)*L := by
  have hf : 1 ≤ factor A C r := by
    unfold factor budget
    linarith [show 0 ≤ (r:ℝ)*C by positivity]
  have hp : 0 < L := by linarith
  have hh : L ≤ factor A C r * L := by linarith [mul_le_mul_of_nonneg_right hf hp.le]
  unfold degree
  refine ⟨⟨_,rfl⟩,?_,?_⟩ <;> push_cast
  · linarith [Nat.le_ceil (factor A C r * L)]
  · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ factor A C r * L)]

theorem queries_bound (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (r : ℕ) (h : ℝ) :
    ((program (depth C L) (degree A C r L) h).length : ℝ) ≤
      (2 * budget C r * (2 * factor A C r + 3) + 1)*L^2 := by
  apply (PhaseLogCalls.queries_bound _ _ _).trans
  have hd := depth_bound hc hl r
  have hp := (degree_bound ha hc hl r).2.2
  have hu := mul_le_mul hd hp (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd)
  linarith [one_le_pow₀ hl (n:=2)]

theorem accurate {k d : ℕ} {T : HeckeTensor.Realization k d}
    {S : ℂ → Matrix (Register k d) (Register k d) ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0)
    (hs : DifferentiableOn ℂ S (Ω K)) (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r))
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (hz : S 0 = 1) (hg : CarriesLines T S) :
    Accurate T (applied S (depth C L) (degree A C r L) h) h (Real.exp (-A*L)) := by
  have hk₀ : 0 < K := by linarith
  have hm : 0 ≤ 2*(C*K^r) := by positivity
  have hm' : 2*(C*K^r) ≤ Real.exp (budget C r * L) := by
    apply (growth r hc hl hk hk').2.trans
    apply Real.exp_le_exp.mpr
    unfold budget
    linarith
  have hp : 10*(A + 2*budget C r + 100)*L ≤ degree A C r L := by
    unfold degree
    push_cast
    have ht := Nat.le_ceil (factor A C r * L)
    unfold factor at *
    linarith
  apply all_columns hg
  intro v w g
  obtain ⟨z,hz,he⟩ := PhaseLogResult.error hk₀ hm hh (depth_strict hl hk hk').le
    (degree_bound ha hc hl r).1 (from_operator hs hb hu hz) g
  refine ⟨z,hz,he.trans (le_trans ?_
    (PhaseTaylor.fixed_order hl (depth_bound hc hl r) hm hm' hp))⟩
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
  · linarith
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem first_piece (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0) : |PhaseTaylorSchedule.cuts h (depth C L) 1| < 1/(32*K) := by
  have hp : 0 < K := by linarith
  rw [PhaseTaylorSchedule.cuts, Nat.sub_zero, abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2^(depth C L))]
  have hu : |h| ≤ 1 := by rw [abs_of_nonpos hh.2]; linarith [hh.1]
  apply (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^(depth C L))).trans_lt
  exact one_div_lt_one_div_of_lt (by positivity) (depth_strict hl hk hk')

end FourierSchur.PhaseLogOrder

end
end

-- Phase Log Jucys
section

/-!
# The paired Jucys–Murphy observables in Lemma 6.3

Prefix generators on either physical word generate every Jucys–Murphy
observable inside that prefix. The right action uses the transpose in
the tensor matrix because paired vectorization uses row, column order.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PhaseLogJucys
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogRigidity Matrix
open YoungIrrep (colVal)

variable {k d : ℕ} {s : Tableaux.Shape k} {t : ℝ}

def side (b : Bool) (X : Mat k d) := if b then right X else left X

theorem side_step (b : Bool) (A B : Mat k d) :
    side b (A * B * A + A) = side b A * side b B * side b A + side b A := by
  cases b
  · simp only [side,Bool.false_eq_true,if_false,left,add_kronecker,← mul_kronecker_mul,
      Matrix.one_mul]
  · simp only [side,if_true,right,Matrix.transpose_add,Matrix.transpose_mul,kronecker_add,
      ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_assoc]

theorem side_star (b : Bool) (A : Mat k d) (ha : Aᴴ = A) : (side b A)ᴴ = side b A := by
  have ht : Aᵀᴴ = Aᵀ := congrArg Matrix.transpose ha
  cases b <;> simp [side,left,right,Matrix.conjTranspose_kronecker,ha,ht]

theorem side_zero (b : Bool) : side b (0 : Mat k d) = 0 := by
  cases b <;> simp [side,left,right]

def J (T : Realization k d) (b : Bool) (i : Fin k) (t : ℝ) :=
  side b (T.L t (HeckeUnits.D i t))

theorem J_star (T : Realization k d) (b : Bool) (i : Fin k) (ht : 0 < t) :
    (J T b i t)ᴴ = J T b i t := by
  apply side_star
  rw [T.adjoint ht]
  congr 1
  funext r
  simp [HeckeUnits.D,HeckeUnits.diagFamily,Matrix.diagonal_conjTranspose]

theorem J_commute (T : Realization k d) (ht : 0 < t) (b : Bool) (n : ℕ)
    (R : Matrix (Register k d) (Register k d) ℂ)
    (hc : ∀ u : ℕ, u+1 < n → Commute R (side b (family t k d u))) :
    ∀ i : Fin k, i.val < n → Commute R (J T b i t) := by
  refine YoungIrrep.D_induction (fun i => i.val < n → Commute R (J T b i t)) ?_ ?_
  · intro i hi _
    rw [J,HeckeUnits.d_zero hi,map_zero,side_zero]
    exact Commute.zero_right _
  · intro i j hij hi hj
    have h := hc i.val (by omega)
    specialize hi (by omega)
    rw [J,HeckeUnits.jucys_step ht hij,map_add,map_mul,map_mul,T.generator t ht,side_step]
    exact ((h.mul_right hi).mul_right h).add_right h

theorem mul_unit (P Q : Tableaux.SYT s) (i : Fin k) :
    HeckeUnits.D i t * unit P Q =
      (HeckeUnits.eigen t (colVal P i):ℂ) • unit P Q := by
  funext r
  by_cases he : r = s
  · subst r
    ext U V
    by_cases h : U = P
    · subst U
      simp [HeckeUnits.D,HeckeUnits.diagFamily,unit_self,Matrix.diagonal_mul,Matrix.single_apply]
    · simp [HeckeUnits.D,HeckeUnits.diagFamily,unit_self,Matrix.diagonal_mul,Ne.symm h]
  · simp [unit_other P Q he]

theorem unit_mul (P Q : Tableaux.SYT s) (i : Fin k) :
    unit P Q * HeckeUnits.D i t =
      (HeckeUnits.eigen t (colVal Q i):ℂ) • unit P Q := by
  funext r
  by_cases he : r = s
  · subst r
    ext U V
    by_cases h : V = Q
    · subst V
      simp [HeckeUnits.D,HeckeUnits.diagFamily,unit_self,Matrix.mul_diagonal,Matrix.single_apply,
        mul_comm]
    · simp [HeckeUnits.D,HeckeUnits.diagFamily,unit_self,Matrix.mul_diagonal,Ne.symm h]
  · simp [unit_other P Q he]

def scalar (t : ℝ) (b : Bool) (i : Fin k) (x : Labels k d) : ℂ :=
  HeckeUnits.eigen t (colVal (tableau b x) i)

theorem column (T : Realization k d) (ht : 0 < t) (b : Bool) (i : Fin k) (x : Labels k d) :
    J T b i t *ᵥ (fun j => W T t (principal t d) j x) =
      scalar t b i x • (fun j => W T t (principal t d) j x) := by
  let M := half k (principal t d)
  let X := T.L t (unit x.2.1 x.2.2)
  let Y := T.L t (HeckeUnits.D i t)
  let r := (Real.sqrt (Z x.1.val (principal t d)):ℂ)⁻¹
  change side b Y *ᵥ (r • Hecke.vec (X * M)) = scalar t b i x • (r • Hecke.vec (X * M))
  rw [Matrix.mulVec_smul,smul_comm (scalar t b i x) r]
  congr 1
  cases b
  · change left Y *ᵥ _ = _
    have he : Y * X = scalar t false i x • X := by
      unfold Y X
      rw [← map_mul,mul_unit,map_smul]
      rfl
    rw [left_action,← Matrix.mul_assoc,he,Matrix.smul_mul]
    rfl
  · change right Y *ᵥ _ = _
    have he : X * Y = scalar t true i x • X := by
      unfold Y X
      rw [← map_mul,unit_mul,map_smul]
      rfl
    have hm : M * Y = Y * M := (T.commute ht _ _).eq
    rw [right_action,Matrix.mul_assoc,hm,← Matrix.mul_assoc,he,Matrix.smul_mul]
    rfl

theorem intertwine (T : Realization k d) (ht : 0 < t) (b : Bool) (i : Fin k) :
    J T b i t * W T t (principal t d) = W T t (principal t d) * diagonal (scalar t b i) := by
  ext j x
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrFun (column T ht b i x) j

end FourierSchur.PhaseLogJucys

end
end

-- Rect Phase
section

/-! # Section D.3. The positive diagonal on row words

In increasing order of the number of row inversions the highest-weight
matrix is triangular. An adjacent descent removes a single inversion.
The diagonal therefore multiplies by the positive off-diagonal Young
coefficient, starting with the sorted-word phase convention.
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.RectPhase
open Tableaux CanonicalGT HighestWeight SlotBlocks
open scoped Classical ComplexConjugate
variable {k d : ℕ} {r : Shape k}

def rowWord (hr : height r ≤ d) (T : SYT r) : Word k d :=
  (highest r hr).val ∘ T.val.symm

def inversions (T : SYT r) : Finset (Cell r × Cell r) :=
  Finset.univ.filter fun p => T.val p.1 < T.val p.2 ∧ row p.2 < row p.1

def inv (T : SYT r) : ℕ := (inversions T).card

theorem mem_inv (P : SYT r) (p : Cell r × Cell r) :
    p ∈ inversions P ↔ P.val p.1 < P.val p.2 ∧ row p.2 < row p.1 := by
  simp [inversions]

theorem swap_le (P Q : SYT r) {i j : Fin k} (h : i.val + 1 = j.val)
    (he : Q.val = P.val.trans (Equiv.swap i j)) : inv P ≤ inv Q + 1 := by
  let p := (P.val.symm i,P.val.symm j)
  have hs : inversions P ⊆ insert p (inversions Q) := by
    intro q hq
    rw [Finset.mem_insert]
    by_cases e : q = p
    · exact Or.inl e
    obtain ⟨ha,hb⟩ := (mem_inv P q).mp hq
    apply Or.inr
    rw [mem_inv,he,Equiv.trans_apply,Equiv.trans_apply]
    refine ⟨adjacent_order h ha ?_,hb⟩
    rintro ⟨hx,hy⟩
    exact e (Prod.ext (P.val.eq_symm_apply.mpr hx) (P.val.eq_symm_apply.mpr hy))
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

theorem generator_le (P Q : SYT r) {i j : Fin k} (h : i.val + 1 = j.val)
    (he : generator r i j Q P ≠ 0) : inv P ≤ inv Q + 1 := by
  by_cases e : Q = P
  · subst Q
    omega
  apply swap_le P Q h
  by_contra hn
  simp [generator,e,hn] at he

theorem swap_lt (T U : SYT r) {i j : Fin k} (h : i.val + 1 = j.val)
    (hd : row (T.val.symm j) < row (T.val.symm i))
    (he : U.val = T.val.trans (Equiv.swap i j)) : inv U < inv T := by
  apply Finset.card_lt_card
  constructor
  · intro p hp
    obtain ⟨ha,hb⟩ := (mem_inv U p).mp hp
    rw [mem_inv,swap_back U T i j he,Equiv.trans_apply,Equiv.trans_apply]
    refine ⟨adjacent_order h ha ?_,hb⟩
    rintro ⟨hx,hy⟩
    have hx' : T.val p.1 = j := by
      rw [swap_back U T i j he,Equiv.trans_apply,hx,Equiv.swap_apply_left]
    have hy' : T.val p.2 = i := by
      rw [swap_back U T i j he,Equiv.trans_apply,hy,Equiv.swap_apply_right]
    rw [← hx',← hy',Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hd
    exact hb.not_ge hd.le
  · intro hs
    have ht : (T.val.symm i,T.val.symm j) ∈ inversions T := by
      rw [mem_inv]
      exact ⟨by simp; omega,hd⟩
    have hu := ((mem_inv _ _).mp (hs ht)).1
    simp [he] at hu
    omega

theorem descent {x : Word k d} (hx : ¬ Monotone x) :
    ∃ i j : Fin k, i.val + 1 = j.val ∧ x j < x i := by
  cases k with
  | zero => exact False.elim (hx fun {i} => Fin.elim0 i)
  | succ n =>
    by_contra! hn
    exact hx (Fin.monotone_iff_le_succ.mpr fun i => hn i.castSucc i.succ rfl)

theorem step (hr : height r ≤ d) (T : SYT r) (hx : ¬ Monotone (rowWord hr T)) :
    ∃ (U : SYT r) (i j : Fin k), i.val+1 = j.val ∧ U.val = T.val.trans (Equiv.swap i j) ∧
      inv U < inv T := by
  obtain ⟨i,j,hij,hd⟩ := descent hx
  have hd' : row (T.val.symm j) < row (T.val.symm i) := hd
  have h : CanSwap T i j := (canSwap_iff T hij).mpr (fun he => hd'.not_ge he.1)
  let U : SYT r := ⟨_,h⟩
  exact ⟨U,i,j,hij,rfl,swap_lt T U hij hd' rfl⟩

theorem amp_adjacent (hr : height r ≤ d) (T U P : SYT r) {i j : Fin k}
    (h : i.val + 1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) :
    amplitude (highest r hr) P (rowWord hr T) =
      ∑ Q, amplitude (highest r hr) Q (rowWord hr U) * generator r i j Q P := by
  have hd : slots (Equiv.swap i j) (delta (rowWord hr U)) = delta (rowWord hr T) := by
    have hu : rowWord hr U = rowWord hr T ∘ Equiv.swap i j := by
      funext u
      simp [rowWord,he]
    funext x
    simp only [slots,delta,Pi.single_apply,hu]
    have hi : x ∘ Equiv.swap i j = rowWord hr T ∘ Equiv.swap i j ↔ x = rowWord hr T :=
      (Equiv.swap i j).surjective.injective_comp_right.eq_iff
    simp only [hi]
  have hA := congrFun (slot_action (Equiv.swap i j) (delta (rowWord hr U)) (highest r hr)) P
  rw [hd,YoungIrrep.adjacent_action _ h] at hA
  have hx (x : Word k d) (Q : SYT r) :
      readBlock (highest r hr) (S k d (delta x)) Q = (amplitude (highest r hr) Q x : ℂ) :=
    delta_amplitude _ _ _
  rw [hx] at hA
  apply Complex.ofReal_injective
  rw [hA,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun Q _ => by
    rw [hx,generator_symmetric,Complex.ofReal_mul,mul_comm]

theorem sorted_row (hr : height r ≤ d) (T : SYT r) (hx : Monotone (rowWord hr T)) :
    rowWord hr T = letters (highest r hr) := by
  let f := (highest r hr).val ∘ (enumerate r).symm
  let σ := T.val.symm.trans (enumerate r)
  have he : f ∘ σ = rowWord hr T := by funext i; simp [f,σ,rowWord]
  rw [← he] at hx ⊢
  exact Tuple.unique_monotone (f:=f) (σ:=σ) hx (Tuple.monotone_sort _)

theorem no_inversions (hr : height r ≤ d) (P : SYT r) (h : Monotone (rowWord hr P)) :
    inv P = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨ha,hb⟩ := (mem_inv P p).mp hp
  have hh : row (P.val.symm (P.val p.1)) ≤ row (P.val.symm (P.val p.2)) := h ha.le
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
  exact hb.not_ge hh

theorem sorting_induction (hr : height r ≤ d) (T : SYT r) :
    (∀ P : SYT r, amplitude (highest r hr) P (rowWord hr T) ≠ 0 → inv P ≤ inv T) ∧
      0 < amplitude (highest r hr) T (rowWord hr T) := by
  induction T using (measure inv).wf.induction with
  | h T ih =>
    by_cases hm : Monotone (rowWord hr T)
    · constructor
      · intro P hp
        have he : rowWord hr P = rowWord hr T := by
          funext i
          simpa [rowWord] using amplitude_support (highest r hr) P (rowWord hr T)
            id monotone_id hm hp (P.val.symm i)
        rw [no_inversions hr P (he.symm ▸ hm)]
        exact Nat.zero_le _
      · rw [sorted_row hr T hm]
        apply amplitude_pos
        intro c
        rw [← sorted_row hr T hm]
        simp [rowWord]
    obtain ⟨U,i,j,h,he,hlt⟩ := step hr T hm
    obtain ⟨ha,hb⟩ := ih U hlt
    constructor
    · intro P hp
      rw [amp_adjacent hr T U P h he] at hp
      obtain ⟨Q,_,hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hq
      exact (generator_le P Q h h₂).trans (Nat.succ_le_of_lt ((ha Q h₁).trans_lt hlt))
    · have hz : amplitude (highest r hr) T (rowWord hr U) = 0 :=
        Classical.byContradiction fun hn => hlt.not_ge (ha T hn)
      rw [amp_adjacent hr T U T h he,generator_apply_swappable T U i j he _,
        hz,zero_mul,zero_add]
      have hw : CanSwap T i j := by rw [CanSwap,← he]; exact U.property
      have ha' := allowed_axial T h hw
      have hsq : 1 < (axial T i j : ℝ)^2 := by
        have hh : (1 : ℤ) < axial T i j ^ 2 := by rcases ha' with hl|hr <;> nlinarith
        exact_mod_cast hh
      refine mul_pos hb ?_
      rw [Real.sqrt_pos,sub_pos,inv_pow]
      exact inv_lt_one_of_one_lt₀ hsq

theorem basis_amplitude (G : SSYT r d) (T : SYT r) (x : Word k d) :
    Canonical.basis ⟨r,G,T⟩ x = (amplitude G T x : ℂ) := by
  have h : Coset.ip (Canonical.basis ⟨r,G,T⟩) (delta x) = Canonical.transform (delta x) ⟨r,G,T⟩ :=
    SchurBasis.schur_entry _ Canonical.vectors (SchurAssembly.irreps _) (Canonical.complete k) _ _
  rw [delta_amplitude,Coset.ip,Finset.sum_eq_single x] at h
  · simpa [delta] using congrArg (starRingEnd ℂ) h
  · intro y _ hy
    simp [delta,hy]
  · simp

theorem phase_pos (hr : height r ≤ d) (T : SYT r) :
    ∃ a : ℝ, 0 < a ∧ Canonical.basis ⟨r,highest r hr,T⟩ (rowWord hr T) = (a:ℂ) :=
  ⟨_,(sorting_induction hr T).2,basis_amplitude _ _ _⟩

theorem off (hr : height r ≤ d) (T : SYT r) (G : SSYT r d) (hG : G ≠ highest r hr) :
    Canonical.basis ⟨r,G,T⟩ (rowWord hr T) = 0 := by
  by_contra hn
  apply hG
  apply unique_highest
  rw [← highest_weight r hr]
  funext i
  rw [← SiteWidth.count_basis G T (rowWord hr T) hn i,SiteWidth.count,weight,
    Finset.card_filter,Finset.card_filter]
  exact Fintype.sum_equiv T.val.symm _ _ (fun _ => rfl)

end FourierSchur.RectPhase

end
end

-- Half Params
section

/-! # Algorithm 5.3. Parameters of one halving call -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HalfParams

def shift (B j : ℕ) (L : ℝ) : ℝ := -4*(B:ℝ)*L^2/(2*j)

theorem power {L : ℝ} (hl : 4 ≤ L) : 12*L^7 ≤ L^10 := by
  calc
    _ ≤ L^3*L^7 := by
      have h : (4:ℝ)^3 ≤ L^3 := by gcongr
      gcongr
      norm_num at h
      linarith
    _ = _ := by ring

theorem parameter {r v M L j : ℕ} (hL : 4 ≤ L) (hr : (L^5)^2 ≤ 4*r)
    (hv : v ≤ 3*r) (hm : M ≤ r*v) (hj : r ≤ j) :
    shift (L^5) j L ∈ Set.Icc (-1:ℝ) 0 ∧
    Real.exp (-Real.pi*shift (L^5) j L) = InitDecay.parameter (L^5) j L ∧
    r ≤ 3*(2*j) ∧ v ≤ 3*(2*j) ∧ (3*(2*j):ℝ)*|shift (L^5) j L| ≤ (L:ℝ)^10 ∧
    M ≤ (3*(2*j))^2 := by
  have hl : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hp := power hl
  have hq : (L:ℝ)^10 ≤ 4*j := by
    rw [show 10 = 5*2 by decide,pow_mul]
    exact_mod_cast hr.trans (Nat.mul_le_mul_left 4 hj)
  have hj' : 0 < (j:ℝ) := by
    have h : 0 < (L:ℝ)^10 := by positivity
    linarith
  have hs : shift (L^5) j L ≤ 0 := by
    unfold shift
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity))
      (by positivity)
  have hrb : r ≤ 3*(2*j) := by omega
  have hvb : v ≤ 3*(2*j) := by omega
  refine ⟨⟨?_,hs⟩,?_,hrb,hvb,?_,hm.trans (by rw [sq]; exact Nat.mul_le_mul hrb hvb)⟩
  · rw [shift,le_div_iff₀ (by positivity)]
    push_cast
    linarith only [hp,hq,hj']
  · rw [shift,InitDecay.parameter]
    congr 1
    ring
  · rw [abs_of_nonpos hs,shift]
    push_cast
    calc
      _ = 12*(L:ℝ)^7 := by field_simp; ring
      _ ≤ _ := hp

theorem loss {A C L : ℝ} {M : ℕ} (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hm : (M:ℝ) ≤ Real.exp (C*L)) :
    Real.sqrt (2 * (M * Real.exp (-2*Real.pi*L^2))) ≤ Real.exp (-A*L) := by
  have hL : 0 ≤ L := by linarith
  have he : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ Real.exp L * (Real.exp (C*L) * Real.exp (-2*Real.pi*L^2)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hl hL,
        mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg L),
        mul_nonneg hc hL,hL,sq_nonneg L]

theorem total {A C L : ℝ} {J : ℕ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hl : 16*(InitCapacity.factor A C+1) ≤ L) (hj : (J:ℝ) ≤ InitCapacity.factor A C * L) :
    Real.exp (-A*L)/2 + (J:ℝ)*(Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) +
      Real.exp (-(A+1)*L)) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have hf : 0 ≤ InitCapacity.factor A C := by unfold InitCapacity.factor; positivity
  have hL : 0 ≤ L := by linarith
  have he : 6*(J:ℝ)+2 ≤ Real.exp L := by
    linarith only [hj,hl,hf,Real.quadratic_le_exp_of_nonneg hL,
      mul_le_mul_of_nonneg_right hl hL, Nat.cast_nonneg (α:=ℝ) J]
  have hid : Real.exp (-A*L) = Real.exp L * Real.exp (-(A+1)*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-(A+1)*L)).le]

end FourierSchur.HalfParams

end
end

-- Small Corner Grow
section

/-! # A.7. Matching the added content with the Young-graph branch -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SmallCorner
open Tableaux SmallFourier
variable {k : ℕ} {μ : Shape k}

theorem extra_content (i : Up μ) : (content (extra i.property) : ℝ) = x i := by
  apply added_content
  intro h
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  exact extra_new i.property p hp he

theorem grow_last (i : Up μ) (P : SYT μ) :
    (YoungIrrep.colVal (grow i.property P) (Fin.last k) : ℝ) = x i := by
  rw [YoungIrrep.colVal,grow_inv_last,extra_content]

end FourierSchur.SmallCorner

end
end

-- Hecke Permutation
section

/-! The permutation encoder in (5.1) with the canonical Young Fourier
transform, and the exact change of coordinates in (5.3) on its promised
domain. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckePermutation
open Tableaux HeckeEncoding HeckeFactor Matrix Orthogonality
open AlphabetMask (Pair)

variable {k d : ℕ} {t : ℝ}

def F (k : ℕ) : Matrix (FourierLabel k) (Perm k) ℂ :=
  qft (complexify (YoungForm.young k).rho)

theorem F_iso (k : ℕ) : (F k)ᴴ * F k = 1 ∧ F k * (F k)ᴴ = 1 :=
  YoungComplete.concrete_gram k

def includeLabel (p : Labels k d) : FourierLabel k := ⟨p.1.val,p.2⟩

theorem include_injective : Function.Injective (includeLabel (k := k) (d := d)) := by
  rintro ⟨⟨s,hs⟩,x⟩ ⟨⟨r,hr⟩,y⟩ h
  have e : s = r := congrArg Sigma.fst h
  subst r
  simp only [includeLabel, Sigma.mk.injEq, heq_eq_eq] at h
  rw [h.2]

def Q (k d : ℕ) : Matrix (Labels k d) (Perm k) ℂ :=
  (F k).submatrix includeLabel id

theorem Q_rows (k d : ℕ) : Q k d * (Q k d)ᴴ = 1 := by
  ext p q
  have he := congrArg (fun A : Matrix (FourierLabel k) (FourierLabel k) ℂ =>
    A (includeLabel p) (includeLabel q)) (F_iso k).2
  rw [Matrix.one_apply] at he ⊢
  by_cases e : p = q
  · rw [if_pos e]
    rw [if_pos (congrArg includeLabel e)] at he
    exact he
  · rw [if_neg e]
    rw [if_neg (include_injective.ne e)] at he
    exact he

def V (k d : ℕ) : Matrix (Pair k d) (Perm k) ℂ := encode k d 1 * Q k d

theorem V_Fourier (k d : ℕ) : V k d * (Q k d)ᴴ = encode k d 1 := by
  rw [V,Matrix.mul_assoc,Q_rows,Matrix.mul_one]

theorem V_gram (k d : ℕ) : (V k d)ᴴ * V k d = (Q k d)ᴴ * Q k d := by
  rw [V, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (encode k d 1)ᴴ,
    encode_iso _ _ one_pos,Matrix.one_mul]

def Supported (d : ℕ) (x : Perm k → ℂ) : Prop :=
  ∀ p : FourierLabel k, d < height p.1 → (F k *ᵥ x) p = 0

theorem V_isometry {x : Perm k → ℂ} (hx : Supported d x) :
    (V k d)ᴴ *ᵥ (V k d *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec,V_gram,← Matrix.mulVec_mulVec]
  have hi : (F k)ᴴ *ᵥ (F k *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,(F_iso k).1,Matrix.one_mulVec]
  refine Eq.trans ?_ hi
  funext i
  refine Fintype.sum_of_injective includeLabel include_injective _ _ ?_ (fun _ => rfl)
  intro p hp
  have h : d < height p.1 := lt_of_not_ge (fun h => hp ⟨⟨⟨p.1,h⟩,p.2⟩,rfl⟩)
  rw [hx _ h,mul_zero]

/-- Partial isometry implementing the prescribed basis change on the
entire image of the unit-deformation encoder. -/
def changeOfBasis (k d : ℕ) (t : ℝ) : Matrix (Pair k d) (Pair k d) ℂ :=
  encode k d t * (encode k d 1)ᴴ

theorem forward (k d : ℕ) (t : ℝ) :
    changeOfBasis k d t * encode k d 1 = encode k d t := by
  rw [changeOfBasis,Matrix.mul_assoc,encode_iso _ _ one_pos,Matrix.mul_one]

theorem backward (k d : ℕ) (ht : 0 < t) :
    (changeOfBasis k d t)ᴴ * encode k d t = encode k d 1 := by
  rw [changeOfBasis, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, encode_iso _ _ ht,Matrix.mul_one]

def coherent (M d : ℕ) (t : ℝ) :
    Matrix (Σ i : Fin (M+1), Pair i.val d) (Σ i : Fin (M+1), Labels i.val d) ℂ :=
  blockDiagonal' fun i : Fin (M+1) => encode i.val d t

theorem coherent_iso (M d : ℕ) (ht : 0 < t) :
    (coherent M d t)ᴴ * coherent M d t = 1 := by
  unfold coherent
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  simp_rw [encode_iso _ _ ht]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ e,Matrix.one_apply,if_neg]
    exact fun h => e (congrArg Sigma.fst h)

end FourierSchur.HeckePermutation

end
end
