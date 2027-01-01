import FourierSchur.Interactions.SharedLayers
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.TensorPowers.ControlledTransform

-- Interaction Layer Share Pulse
section

/-! A common pair of masked subwords for all positive lengths.
The controls are computed from the retained clock rather than supplied
as extra input. The slot size is exactly M even for short words. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity BitCircuit RoutingCircuit
open GridFlagAux (turn)
open InteractionLayerLayout (act single_slot section_ideal spare zero_pair)
open ElementaryFixed (quant)
variable {p M d D g : ℕ} {X : Type} {c : Clock M → Controls p M}
    {x y : FullFamily M d X}

theorem addressed (hd : 1 ≤ d) (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1)
    (hq : ∀ k, quant p (s k) = (c k).1)
    (hf : ∀ z : X × Positive M, fits D (left (c z.2.val)) (joined hd x z) ∧
      fits D (right (c z.2.val)) (joined hd x z))
    (hy : ∀ z : X × Positive M, joined hd y z = act D (c z.2.val) (s z.2.val) (joined hd x z)) :
    Step p M d D (prepared hd c x) (prepared hd c y) := by
  refine ⟨SmallCycleControl.bits M,turn (flat _ _),?_⟩
  intro z b
  simp only [prepared,SmallCycleControl.tagged,ShuffleLift.slot_block]
  split
  · rw [hy]
    exact section_ideal _ _ _ (hs _) (hq _) (hf z)
  · exact zero_pair _ _ _ _

theorem last_bucket (M : ℕ) : M ∈ buckets M := by
  have h := cap_mem (le_refl M)
  rw [cap,scale,min_eq_left (Nat.le_pow_clog (by decide) M)] at h
  exact h

def pulseCost (M d p g : ℕ) := feedCost M d p g + wiresCount p M d

theorem paired (hd : 1 ≤ d) (hm : 0 < M) (hc : From (fun k : Clock M => k) c g)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (hq : ∀ k, quant p (s k) = (c k).1)
    (hf : ∀ z : X × Positive M, fits D (left (c z.2.val)) (joined hd x z) ∧
      fits D (right (c z.2.val)) (joined hd x z))
    (hy : ∀ z : X × Positive M, joined hd y z = act D (c z.2.val) (s z.2.val) (joined hd x z)) :
    InteractionLayerPrice.Plan p M d D (pulseCost M d p g) (stacked hd x) (stacked hd y) := by
  have hj : ∀ j ∈ ({d} : Finset ℕ), 0 < j ∧ j ≤ d := by
    intro j hj
    rw [Finset.mem_singleton] at hj
    omega
  have ht := addressed hd s hs hq hf hy
  refine ⟨_,{d},_,_,by simp,hj,
    (stage hd hc x).trans (spare _ (wiresCount p M d)),
    (stage hd hc y).trans (spare _ (wiresCount p M d)),?_⟩
  exact single_slot ht (last_bucket M) (Finset.mem_singleton_self _) hm hj

theorem fits_le {s : Finset (Fin (M+M))} (h : s.card ≤ D) (v : Words M d) :
    fits D s v := by
  intro z l hl
  exact False.elim (Nat.lt_irrefl D (hl.trans_le ((RefinementPad.width_le l.1).trans h)))

theorem all_widths (h : M ≤ D) (c : Controls p M) (v : Words M d) :
    fits D (left c) v ∧ fits D (right c) v :=
  ⟨fits_le ((masks c).2.1.trans h) v,fits_le ((masks c).2.2.trans h) v⟩

theorem prefix_plan (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D)
    (p : ℕ) (t : ℝ) (ht : |t| ≤ 1) (b : Bool)
    (hy : ∀ z : X × Positive M, joined hd y z =
      act D (masked (quant p t) b z.2.val) t (joined hd x z)) :
    InteractionLayerPrice.Plan p M d D (pulseCost M d p (2+(2+(heads M+heads M))))
      (stacked hd x) (stacked hd y) :=
  paired hd hm (compute_masked M _ _) (fun _ => t) (fun _ => ht) (fun _ => rfl)
    (fun _ => all_widths hD _ _) hy

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Return Cut
section

/-! The inverse bisection circuit has one sorted join per group, followed
by arithmetic on the returned letters. The number of branches is absent. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InteractionLayerUnpack
open InteractionLayerDynamic (Room interval_room)
open InteractionLayerRoute (digitFee testCost differenceCost upFee)
open QueryCapacity (bucket_card)
open QueryPulseThreshold (threshold base)
open QueryKey (bits keyBits)
open BitCircuit (width)
variable {M H d j L t r : ℕ} {A : ℝ} {s : Finset ℕ}

theorem pickFee_bound (h : Room M (keyBits (2*M) d) H) (hj : j ≤ d) :
    pickFee d j ≤ 120*H^3 := by
  obtain ⟨hb,hd,_⟩ := h.letters
  have h₁ := (Nat.clog_mono_right 2 hj).trans hd
  have h₂ : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have h₃ : (bits d+1)^3 ≤ H^3 := Nat.pow_le_pow_left hb _
  have h₄ : (bits d+1)^2 ≤ H^3 :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right h.scale (by decide))
  have h₅ : width (Fin d) ≤ H := hd
  have h₆ := h.scale
  unfold pickFee testCost differenceCost upFee digitFee
  omega

theorem stepFee_bound (h : Room M (keyBits (2*M) d) H) (hj : j ≤ d) (K : ℕ) :
    stepFee M d K j ≤ 12000000001000*(M*H^3) := by
  have hh := (Nat.clog_mono_right 2 hj).trans h.letters.2.1
  have hm := h.one
  have hn := Nat.div_mul_le_self (4*M) K
  have h₁ := (h.table (Nat.div_le_self (4*M) K) hn
    (show Nat.clog 2 j ≤ 8*H by omega)).2
  have h₂ : 2*M*pickFee d j ≤ 240*(M*H^3) :=
    (Nat.mul_le_mul_left (2*M) (pickFee_bound h hj)).trans_eq (by ring)
  unfold stepFee
  omega

theorem fee_room (h : Room M (keyBits (2*M) d) H) (hs : s.card ≤ 2)
    (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    fee M d s ≤ 50000000000000*(M*H^4) := by
  have h₀ : 0 < M*H^4 := Nat.mul_pos h.pos (pow_pos h.scale _)
  have hc : (groups M s).card ≤ H*(2*2) := by
    rw [groups,Finset.card_product,Finset.card_product,Finset.card_univ,
      Fintype.card_bool,bucket_card]
    exact Nat.mul_le_mul h.size (Nat.mul_le_mul_right _ hs)
  have h₁ : (∑ u ∈ groups M s, stepFee M d u.1 u.2.1) ≤ 48000000004000*(M*H^4) := by
    calc
      _ ≤ ∑ _u ∈ groups M s, 12000000001000*(M*H^3) := by
        refine Finset.sum_le_sum fun u hu => stepFee_bound h (hj u.2.1 ?_).2 u.1
        exact (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
      _ = (groups M s).card * (12000000001000*(M*H^3)) := by
        rw [Finset.sum_const,Nat.nsmul_eq_mul]
      _ ≤ H*(2*2)*(12000000001000*(M*H^3)) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have h₂ : 2*M*(2+digitFee d) ≤ 40*(M*H^4) := by
    have hl : H ≤ H^4 := Nat.le_self_pow (by decide) _
    have hd := h.letters.2.1
    have hh := h.scale
    calc
      _ ≤ 2*M*(20*H^4) := Nat.mul_le_mul_left _ (by unfold digitFee; omega)
      _ = _ := by ring
  unfold fee
  omega

theorem fee_bound (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hs : s.card ≤ 2) (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    fee M d s ≤ M*L^(4*t+27) := by
  have hl := (base hL).1
  have hc : 12800000000000000 ≤ L^27 :=
    (by decide : 12800000000000000 ≤ 4^27).trans (Nat.pow_le_pow_left hl _)
  calc
    _ ≤ 50000000000000*(M*(4*L^t)^4) := fee_room (interval_room hL ht hM hm hd) hs hj
    _ = 12800000000000000*(M*(L^t)^4) := by ring
    _ ≤ L^27*(M*(L^t)^4) := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [pow_add,mul_comm 4 t,pow_mul]; ring

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Unpack Rows
section

/-! The decoder sweeps the allocated buckets, the two arms and the
alphabet sizes. During the sweep a site keeps its idle letter until its
unique return join has delivered the current letter and restored its offset. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerUnpack
open Finset Model BitCircuit RoutingCircuit QueryKey
open InteractionLayerEvolve InteractionLayerRoute
open QueryCapacity (buckets)
open QueryScan (len)
open QuerySegmentsStatic (Regular item)
open QueryCutLevel (Level)
open PrefixCoordinates (Sites)
open LabelRankBits (widen)
open Copies (Reg)
variable {X : Type} {n m M d p K j : ℕ}
  {e : Fin (2*M) ≃ Sites M} {rs : X → Layer (Sites M) d} {sizes : Finset ℕ}

def partialWord (hd : 0 < d) (e : Fin (2*M) ≃ Sites M) (rs : X → Layer (Sites M) d)
    (m : ℕ) (x : X → Sites M → Fin d) (A : Finset Group) (a : X) (l : Fin (2*M)) :=
  let z := keys e rs m x a
  if (z l).1 ≠ idle d l ∧ groupAt d z l ∈ A then x a (e l) else seed e rs m x hd a l

def cost (M d : ℕ) (A : Finset Group) :=
  2*M*(2+digitFee d) + ∑ u ∈ A, stepFee M d u.1 u.2.1

variable (p : ℕ) (s : X → Bool → ℝ) (e : Fin (2*M) ≃ Sites M)
  (tag : X → Bits n) (x : X → Sites M → Fin d) (hl : ∀ a, Level m (rs a))
  (hs : ∀ a, Static (rs a)) (hr : ∀ a, Regular Prod.fst (rs a)) (hd : 0 < d)

include hl hs hr in
theorem one_step (hk : K ∈ buckets M) (hj' : j ∈ sizes) (hj : 0 < j) (hjd : j ≤ d)
    (c : Bool) (A : Finset Group)
    (hp : From (source p s e rs m sizes tag x) (partialWord hd e rs m x A) (cost M d A)) :
    From (source p s e rs m sizes tag x) (partialWord hd e rs m x (insert (K,j,c) A))
      (cost M d A + stepFee M d K j) := by
  let z := keys e rs m x
  let w a := stripe p M K hj c (cells p s e rs m x a)
  let r a := collectRows (z a) K (4*M/K) c (w a)
  let b a := (z a,w a)
  let f a := ((parts d (z a),r a),partialWord hd e rs m x A a)
  have hv (a : X) : fiber e (rs a) m (z a) (x a) := rfl
  have hz (a : X) : ∀ i, len (z a) i ≤ M := cut_bound e (hl a) (hs a) (hr a) (x a)
  have h₁ := (keys_from p s e rs m sizes tag x).pair
    (stripe_from p s e rs m sizes tag x hk hj' hj c)
  have h₂ := ((From.self b).fst.trans (parts_from (d:=d) (z:=z) (fun a => decode_site (hv a)))).pair
    ((collectRows_from M (keyBits (2*M) d) K (4*M/K) (Nat.clog 2 j) c).restrict b)
  have h₃ : From f (partialWord hd e rs m x (insert (K,j,c) A)) (2*M*pickFee d j) := by
    apply From.tab
    intro l
    have h : From f (fun a => pick hd hj (parts d (z a) l) (r a l)
        (partialWord hd e rs m x A a l)) (pickFee d j) := by
      let q := From.self f
      exact pick_from hd hj (q.fst.fst.get l) (q.fst.snd.get l) (q.snd.get l)
    convert h using 1
    funext a
    have he := choose_iff (hl a) (hs a) (hv a) (hz a) hk hjd c l (w a)
    simp only [pick,r,he]
    by_cases ha : (z a l).1 ≠ idle d l ∧ groupAt d (z a) l = (K,j,c)
    · rw [if_pos ha]
      erw [live_value (hl a) (hs a) (hv a) (hz a) (hr a) hd hj p (s a) l c ha.1 ha.2]
      have hi : groupAt d (z a) l ∈ insert (K,j,c) A := mem_insert.mpr (Or.inl ha.2)
      change (if (z a l).1 ≠ idle d l ∧ groupAt d (z a) l ∈ insert (K,j,c) A then _ else _) = _
      rw [if_pos (And.intro ha.1 hi)]
    · rw [if_neg ha]
      have he' : ((z a l).1 ≠ idle d l ∧ groupAt d (z a) l ∈ insert (K,j,c) A) ↔
          ((z a l).1 ≠ idle d l ∧ groupAt d (z a) l ∈ A) := by
        rw [mem_insert]
        tauto
      unfold partialWord
      change (if (z a l).1 ≠ idle d l ∧ groupAt d (z a) l ∈ insert (K,j,c) A then _ else _) = _
      exact if_congr he' rfl rfl
  exact (((h₁.trans h₂).pair hp).trans h₃).weaken (by unfold stepFee; omega)

variable (hsize : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (hcard : ∀ a, ∀ r ∈ rs a, r.1.I.card ∈ sizes)

include hl hs hr hsize in
theorem through (A : Finset Group) (hA : A ⊆ groups M sizes) :
    From (source p s e rs m sizes tag x) (partialWord hd e rs m x A) (cost M d A) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : partialWord hd e rs m x ∅ = seed e rs m x hd := by
      funext a l
      simp [partialWord]
    rw [he,cost,sum_empty,add_zero]
    exact seed_from p s e rs m sizes tag x hd
  | @insert u A hu ih =>
    rcases u with ⟨K,j,c⟩
    have hmem : (K,j,c) ∈ groups M sizes := hA (mem_insert_self _ _)
    obtain ⟨hk,hj,_⟩ := show K ∈ buckets M ∧ j ∈ sizes ∧ c ∈ (univ : Finset Bool) by
      simpa only [groups,Finset.mem_product] using hmem
    have ht := one_step p s e tag x hl hs hr hd hk hj (hsize j hj).1 (hsize j hj).2 c A
      (ih (fun _ h => hA (mem_insert_of_mem h)))
    simpa only [cost,sum_insert hu,add_assoc,add_comm,add_left_comm] using ht

include hl hs hr hcard in
theorem complete :
    partialWord hd e rs m x (groups M sizes) = fun a => x a ∘ e := by
  funext a l
  let z := keys e rs m x a
  have hx : fiber e (rs a) m z (x a) := rfl
  have hz : ∀ i, len z i ≤ M := cut_bound e (hl a) (hs a) (hr a) (x a)
  change (if (z l).1 ≠ idle d l ∧ groupAt d z l ∈ groups M sizes then x a (e l)
    else seed e rs m x hd a l) = x a (e l)
  by_cases h : (z l).1 = idle d l
  · have hn : ¬ ((z l).1 ≠ idle d l ∧ groupAt d z l ∈ groups M sizes) := fun H => H.1 h
    rw [if_neg hn]
    unfold seed idleLetter
    rw [if_pos h]
    exact digit_eq hd _ _ rfl
  · obtain ⟨_,_,a',_,hc,_⟩ := recover_site (hl a) (hs a) hx hz l h
    have hh : (groupAt d z l).2.1 = (item (rs a) a').I.card := hc
    have hm : groupAt d z l ∈ groups M sizes := by
      refine mem_product.mpr ⟨(allotted hz l).1,mem_product.mpr ⟨?_,mem_univ _⟩⟩
      rw [hh]
      exact hcard a _ (List.get_mem (rs a) a')
    rw [if_pos (And.intro h hm)]

include hl hs hr hd hsize hcard in
theorem dynamic_from :
    From (fun a => Reg.mk (cutRow p (s a) e (rs a) m sizes (tag a) (x a)))
      (fun a => (Reg.mk (tag a),x a ∘ e)) (fee M d sizes) := by
  have h := through p s e tag x hl hs hr hd hsize (groups M sizes) (Subset.refl _)
  rw [complete e x hl hs hr hd hcard] at h
  exact (back_tag p s e rs m sizes tag x).pair h

theorem unpack_from {rs : Layer (Sites M) d} (hl : Level m rs)
    (hs : Static rs) (hr : Regular Prod.fst rs) (hd : 0 < d)
    (hsize : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (hcard : ∀ r ∈ rs, r.1.I.card ∈ sizes) :
    From (fun a => Reg.mk (cutRow p (s a) e rs m sizes (tag a) (x a)))
      (fun a => (Reg.mk (tag a),x a ∘ e)) (fee M d sizes) :=
  dynamic_from (rs:=fun _ => rs) p s e tag x (fun _ => hl) (fun _ => hs) (fun _ => hr) hd
    hsize (fun _ => hcard)

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Route Forward
section

/-! Full forward circuit on each site word. The number of gates does
not depend on the number of coherent branches or their time values. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

open PrefixCoordinates (Sites)
open InteractionLayerEvolve (Copies cutRow cut_bound)
open InteractionLayerShare (gather wrap)

def groupFee (p M d m K j : ℕ) := selectedFee p M d K (4*M/K) j (keyFee M d m) 4

def forwardFee (p M d m : ℕ) (sizes : Finset ℕ) :=
  watchFee M d m + (∑ j ∈ sizes, ∑ K ∈ buckets M, groupFee p M d m K j) + 2

variable {X : Type} {rs : Layer (Sites M) d} {sizes : Finset ℕ}

theorem forward (p : ℕ) (e : Fin (2*M) ≃ Sites M)
    (hl : Level m rs) (hs : Static rs) (hr : Regular Prod.fst rs)
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (tag : X → Bits n) (s : X → Bool → ℝ)
    (x : X → Sites M → Fin d) (hc : ∀ c, Copies tag (fun u => code (quant p (s u c)))) :
    From (fun u => (Copies.Reg.mk (tag u),x u ∘ e))
      (fun u => Copies.Reg.mk (cutRow p (s u) e rs m sizes (tag u) (x u)))
      (forwardFee p M d m sizes) := by
  let z := fun u => encode e rs m (x u ∘ e)
  have h : ∀ u, fiber e rs m (z u) (x u) := fun _ => rfl
  let v := fun u => cutBits p (s u) e Prod.fst rs m (z u) (x u)
  refine gather (M:=M) (sizes:=sizes) (v:=v) (B:=groupFee p M d m)
    (watch_from e hl hs tag x) ?_
  intro K hk j hmem
  obtain ⟨h₁,h₂⟩ := hj j hmem
  let neg := signAt Prod.fst rs ∘ e
  let y := fun u => selected p K (4*M/K) h₁ (s u) neg (z u) (x u ∘ e)
  have hu := selected_from (z:=z) (x:=fun u => x u ∘ e) (s:=s)
    (fun u => decode_site (h u)) (raw_from e rs m tag x)
    (From.self (branch e tag x)).snd (times_from p e tag s x hc) K (4*M/K) h₁ neg
  refine ⟨_,fun u => code (y u),wrap hu,?_⟩
  intro i hi
  let q : Fin (4*M/K) := ⟨i,hi⟩
  have he (u : X) : v u ⟨K,j,i⟩ = code (y u q) :=
    (selected_eq hl hs (h u) (cut_bound e hl hs hr (x u)) hr hk q hi h₁ h₂ p (s u)).symm
  simp_rw [he]
  exact Copies.get y q

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link Budget
section

/-! Uniform price of the complete physical frame. Forward and return
costs are charged for a call, including the coherent tag, the residual
key and idle letters, the bank, and the two conjugating phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open BitCircuit
open QueryPulseThreshold (base digits threshold)
open QueryCapacity (bucket_pos requests_bill)
open InteractionLayerRoute (Slot table span table_map table_mem span_bound tagFee)
open QueryCapacityPack (Seq)
open InteractionLayerEvolve (cutWidth)
open InteractionLayerWire (phaseFee phaseRate)
variable {M d p L t n r a c : ℕ} {A : ℝ} {S : Finset ℕ}

theorem label_width (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    cutWidth n M d ≤ n + 12*(M*L^2) := by
  have hl := (base hL).1
  have h₀ : 16 ≤ L^2 := Nat.pow_le_pow_left hl 2
  have ha := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).2
  have hb := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have hk : Nat.clog 2 (2*M+1) ≤ L^2 :=
    (Nat.clog_mono_right 2 (show 2*M+1 ≤ 2*(2*M) by omega)).trans ha
  have hq : Nat.clog 2 (d+1) ≤ L^2 := by
    refine le_trans (Nat.clog_le_of_le_pow ?_) hb
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) d
    have : 1 ≤ 2^(Nat.clog 2 d) := Nat.one_le_pow _ _ (by decide)
    omega
  have hg : QueryKey.keyBits (2*M) d + 1 ≤ 5*L^2 := by
    unfold QueryKey.keyBits QueryKey.bits
    omega
  simp only [cutWidth,QueryScan.Input,width_product,width_function,Fintype.card_fin,
    CapacityCircuit.word_width]
  change n + (2*M*(QueryKey.keyBits (2*M) d+1) + 2*M*Nat.clog 2 (d+1)) ≤ _
  exact Nat.add_le_add_left
    ((Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hq)).trans_eq (by ring)) _

theorem span_price (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) (hsizes : S.card ≤ 2) (hj : ∀ j ∈ S, 0 < j ∧ j ≤ d) : span p n (table M S) ≤ n + M * L^(t+6) := by
  have hl := (base hL).1
  have ha := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).1
  have hb := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have hs (g : Slot) (hg : g ∈ table M S) : 0 < g.K ∧ Nat.clog 2 g.j ≤ L^t := by
    obtain ⟨hk,hg',_⟩ := table_mem.mp hg
    exact ⟨bucket_pos hM hk,(Nat.clog_mono_right 2 (hj g.j hg').2).trans
      ((Nat.le_add_right _ 1).trans (hb.trans (Nat.pow_le_pow_right (by omega) ht)))⟩
  refine (span_bound _ (by omega) hp hs).trans ?_
  rw [table_map]
  apply Nat.add_le_add_left
  have hh : 88 ≤ L^4 := (by decide : 88 ≤ 4^4).trans (Nat.pow_le_pow_left hl _)
  calc
    _ ≤ 2 * (L^2 * (4*M)) * (11*L^t) := Nat.mul_le_mul_right _
      ((requests_bill M hsizes).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)))
    _ = M * (L^t * L^2 * 88) := by ring
    _ ≤ M * (L^t * L^2 * L^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = M * L^(t+6) := by rw [← pow_add,← pow_add,Nat.add_assoc]

theorem phase_price (hL : threshold A 1 r ≤ L) (hd : (d:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) : phaseFee M d ≤ 80000*(M*L^(t+6)) := by
  have hl := (base hL).1
  have hb := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have h₀ : 16 ≤ L^2 := Nat.pow_le_pow_left hl 2
  have h₁ : 1 ≤ L^6 := Nat.one_le_pow _ _ (by omega)
  have h₂ : 16 ≤ L^t := h₀.trans (Nat.pow_le_pow_right (by omega) ht)
  have hf : phaseRate d ≤ 1600*L^6 := by
    refine (Nat.mul_le_mul_left 200
      (Nat.pow_le_pow_left (show QueryKey.bits d+1 ≤ 2*L^2 by unfold QueryKey.bits; omega) 3)).trans_eq ?_
    ring
  have hz : 16*L^6 ≤ L^(t+6) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h₂
  unfold phaseFee
  calc
    _ = M*(2*(384*phaseRate d+3)) := by ring
    _ ≤ M*(80000*L^(t+6)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem cut_price (hL : threshold A 1 r ≤ L) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (ht : 2 ≤ t) (hn : n ≤ M*L^t)
    (hs : S.card ≤ 2) (hj : ∀ j ∈ S, 0 < j ∧ j ≤ d)
    (ha : a ≤ M*L^t) (hc : c ≤ M*L^t) :
    cutFee p M d n 0 S a c ≤ M*L^(t+16) := by
  let B := M*L^(t+6)
  have hl := (base hL).1
  have hpow (i : ℕ) (hi : i ≤ t+6) : M*L^i ≤ B :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi)
  have h₀ : 1 ≤ B := Nat.mul_pos hM (pow_pos (by omega) _)
  have h₁ : M*L^t ≤ B := hpow t (by omega)
  have h₂ : width (Seq (2*M) d) ≤ 2*B := by
    change width (Fin (2*M) → Fin d) ≤ 2*B
    rw [width_function,Fintype.card_fin,mul_assoc]
    have hb := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left M ((Nat.le_add_right _ 1).trans hb)).trans
      (hpow 2 (by omega)))
  have h₃ : cutWidth n M d ≤ n + 12*B :=
    (label_width hL hM hm hd).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hpow 2 (by omega))) _)
  have h₄ : span p (cutWidth n M d) (table M S) ≤ cutWidth n M d+B :=
    span_price hL hM hm hd hp ht hs hj
  have h₅ : phaseFee M d ≤ 80000*B := phase_price hL hd ht
  have h₆ := (InteractionLayerPrice.extra_bound hL hm).trans (hpow 4 (by omega))
  unfold InteractionLayerPrice.extra at h₆
  have h₇ : B*1048576 ≤ M*L^(t+16) := by
    rw [show t+16 = t+6+10 by omega,pow_add,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 10)
  unfold cutFee middleFee loadFee rowFee InteractionLayerRoute.tagFee
  omega

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Clock
section

/-! A branch stores both quantized signs of every pulse time. This
covers the sign-dependent cut controls and the negative clock of a
rotation, including zero time and different branch word lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model BitCircuit QueryPulse ElementaryFixed
open InteractionLayerEvolve (Copies)
open NandCompiler (join)
variable {J : Type} {n p q k l : ℕ} {τ : J → Bits n}

def times (p l : ℕ) (z : J → RegisterWord q k) (j : J) (i : Fin l) (c : Bool) : W p :=
  match (z j)[i.val]? with
  | some a => quant p (InteractionLayerEvolve.clocks (-val a.2) c)
  | none => 0

def stamped (τ : J → Bits n) (p l : ℕ) (z : J → RegisterWord q k) (j : J) :=
  join (τ j) (code (times p l z j))

def tagBits (n p l : ℕ) := n + width (Fin l → Bool → W p)

theorem injective (hτ : Function.Injective τ) (p l : ℕ) (z : J → RegisterWord q k) :
    Function.Injective (stamped τ p l z) := by
  intro i j he
  apply hτ
  funext u
  exact (NandCompiler.join_left (τ i) (code (times p l z i)) u).symm.trans
    ((congrFun he _).trans (NandCompiler.join_left (τ j) (code (times p l z j)) u))

def Reads (τ : J → Bits n) (p : ℕ) (z : J → RegisterWord q k) :=
  ∀ i t, Tables z i t → ∀ c,
    Copies τ (fun j => code (quant p (signed (fun j => val (t j)) j c)))

theorem reads (τ : J → Bits n) (p : ℕ) (z : J → RegisterWord q k)
    (hl : ∀ j, (z j).length ≤ l) : Reads (stamped τ p l z) p z := by
  intro i t ht c
  obtain ⟨u,hu⟩ := ht
  cases isEmpty_or_nonempty J with
  | inl h => exact fun _ => .inr ⟨false,fun j => (h.false j).elim⟩
  | inr h =>
    obtain ⟨j⟩ := h
    have e : u < l := ((List.getElem?_eq_some_iff.mp (hu j)).choose).trans_le (hl j)
    have hr : (fun j => quant p (signed (fun j => val (t j)) j c)) =
        fun j => times p l z j ⟨u,e⟩ c := by
      funext a
      simp only [times,hu,signed]
    change Copies (stamped τ p l z)
      (fun a => code ((fun j => quant p (signed (fun j => val (t j)) j c)) a))
    rw [hr]
    exact ((Copies.snd τ (fun j => code (times p l z j))).trans
      (Copies.get (times p l z) ⟨u,e⟩)).trans
      (Copies.get (fun j => times p l z j ⟨u,e⟩) c)

theorem reads_single [Subsingleton J] (τ : J → Bits n) (p : ℕ) (z : J → RegisterWord q k) :
    Reads τ p z := by
  intro i t _ c a
  cases isEmpty_or_nonempty J with
  | inl h => exact .inr ⟨false,fun j => (h.false j).elim⟩
  | inr h =>
    obtain ⟨j⟩ := h
    exact .inr ⟨code (quant p (signed (fun j => val (t j)) j c)) a,
      fun i => by rw [Subsingleton.elim i j]⟩

theorem Reads.turn {z : J → RegisterWord q k} (h : Reads τ p z) (i : Fin q) (t : J → W k)
    (ht : Tables z i t) :
    Copies τ (fun j => code (quant p (-val (t j)))) :=
  h i t ht false

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Pool
section

/-! All bisections at depth m have the same two possible cell sizes,
independently of the active lengths or the list of participating sites.
Empty lists represent idle states without any support restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Finset QueryKey QueryCutLevel
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts)
open QuerySegmentsTemplate (sector)
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full)
variable {d k m : ℕ}

def small (d : ℕ) : ℕ → ℕ
  | 0 => d
  | a+1 => small d a / 2

def pool (d m : ℕ) : Finset ℕ :=
  ({small d m,small d m+1} : Finset ℕ).filter fun j => 2 ≤ j ∧ j ≤ d

theorem pool_card (d m : ℕ) : (pool d m).card ≤ 2 := by
  refine (card_filter_le _ _).trans ?_
  exact (card_insert_le _ _).trans (by simp)

theorem pool_ok {j : ℕ} (h : j ∈ pool d m) : 0 < j ∧ j ≤ d := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp h
  exact ⟨by omega,hb⟩

theorem window_pair (i : Fin d) (m : ℕ) :
    small d m ≤ (window m i).2 - (window m i).1 ∧
    (window m i).2 - (window m i).1 ≤ small d m+1 := by
  induction m with
  | zero =>
    change d ≤ d-0 ∧ d-0 ≤ d+1
    omega
  | succ m ih =>
    have := window_bound m i
    rw [small,window_step,QueryCutLevel.step]
    split <;> dsimp only <;> omega

theorem pool_mem {rs : Layer (Sites k) d} (hl : Level m rs) :
    ∀ r ∈ rs, r.1.I.card ∈ pool d m := by
  intro r hr
  obtain ⟨h,hx⟩ := hl.cells r hr
  have h' : r.1.I.card ≤ d := by simpa using card_le_univ r.1.I
  refine mem_filter.mpr ⟨?_,h,h'⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < r.1.I.card by omega)
  have := window_pair j m
  rw [hx j hj,interval_card,mem_insert,mem_singleton]
  omega

theorem idle (k d : ℕ) : Cuts (k:=k) (d:=d) [] := by
  have hb : QueryCut.Batch Prod.fst 0 (univ : Finset (Sites k)) (univ : Finset (Fin d)) ∅ [] := by
    constructor <;> simp [QueryCapacity.Batch]
  have hm : List.Forall₂ (QueryCutTemplate.Matches (S:=Sites k) (α:=Fin d) Prod.fst 0) [] [] := .nil
  exact ⟨QuerySegmentsStatic.regular hm hb,⟨0,Nat.zero_le _,Level.empty _⟩,∅,[],by simp,hm,hb⟩

theorem idle_sector (w : ℕ) (v : Full k d) :
    ∃ u : QueryFlow.Sector (sector (d:=d) (source k) [] w),
      QueryFlow.embed (source k) _ u = v := by
  apply QueryNarrow.guard_sector (rs:=[])
  simp [QueryNarrow.Guard,QueryNarrow.Used]

end FourierSchur.InteractionLayerLink

end
end

-- Small Convert Linear
section

/-! Linear extension to all coefficient arrays. Exactly the physical
encodings and the real Young coefficients in Appendix J. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit Model NandCompiler Tableaux Krovi
open scoped Classical
variable {n : ℕ}

def coef (x : Perm n → ℂ) : SmallLayer.Vec n := WithLp.toLp 2 x

theorem enter (hn : 0 < n) :
    Reach (@source n) (fun x => SmallDigits.input (coef x)) (rowCost n+n*rowCost n) := by
  have b := (in_basis hn).reindex (fun z : Σ _ : Perm n → ℂ, Perm n => z.2)
  simp_rw [show @source n = _ from funext (@image_list n)]
  exact b.sum fun x g => x g

theorem leave (hn : 0 < n) :
    Reach (fun x => SmallLayer.fourier n (coef x)) (@target n) (rowCost n) := by
  have b := (out_basis hn).reindex (fun z : Σ _ : Perm n → ℂ, FourierLabel n => z.2)
  rw [show @target n = _ from funext (@tableau_pairs n)]
  exact @Reach.sum (Perm n → ℂ) _ _ _ (fun _ => FourierLabel n)
    (fun _ => inferInstance) _ _ b (fun x L => SmallFourier.transform x L)

theorem size (hn : 0 < n) (x : Perm n → ℂ) : ‖coef x‖ = ‖source x‖ := by
  obtain ⟨_,a,b,_,_,c,_,e⟩ := enter hn
  rw [← SmallDigits.input_norm,← (ReachPad b).norm_map,← e x,
    (run c).norm_map,(ReachPad a).norm_map]

end FourierSchur.SmallConvert

end
end

-- Small Uniform Sizes
section

/-! # Exact offsets of coset digits on binary length parameters -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

theorem bits_step (n : ℕ) :
    bits (n+1) = bits n ∨ (n = 2^bits n ∧ bits (n+1) = bits n + 1) := by
  have h : n ≤ 2^bits n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hm : bits n ≤ bits (n+1) := Nat.clog_mono_right _ (Nat.le_succ _)
  rcases lt_or_eq_of_le h with ht|he
  · exact Or.inl (Nat.le_antisymm (Nat.clog_le_of_le_pow ht) hm)
  · right
    have h₁ : bits n < bits (n+1) := by
      by_contra! hh
      have hu : n+1 ≤ 2^bits n := (Nat.le_pow_clog (by decide : 1 < 2) (n+1)).trans
        (Nat.pow_le_pow_right (by decide) hh)
      omega
    have h₂ : n+1 ≤ 2^(bits n+1) := by
      rw [pow_succ]
      have : 0 < 2^bits n := by positivity
      omega
    exact ⟨he,Nat.le_antisymm (Nat.clog_le_of_le_pow h₂) h₁⟩

theorem size_identity (n : ℕ) :
    SmallDigits.size (n+1) + 2^bits (n+1) = (n+1)*(bits (n+1)+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SmallDigits.size]
    change bits (n+1+1)+1 + SmallDigits.size (n+1) + 2^bits (n+1+1) = _
    rcases bits_step (n+1) with he|⟨h,he⟩
    · rw [he,Nat.add_mul (n+1) 1,one_mul]
      omega
    · rw [he,pow_succ,Nat.add_mul (n+1) 1,one_mul,
        Nat.mul_add (n+1) (bits (n+1)+1) 1,mul_one]
      omega

theorem size_formula (n : ℕ) :
    SmallDigits.size n = n*(bits n+1) - 2^bits n := by
  cases n with
  | zero => rfl
  | succ n => rw [← size_identity,Nat.add_sub_cancel]

theorem previous_bits (n : ℕ) : SmallCycleControl.bits (n-1) = bits n := by
  cases n with
  | zero => rfl
  | succ => rfl

theorem index_fast : Fast bits := by
  rw [← funext previous_bits]
  exact bits_small.binary.comp (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))

theorem next_power_fast : Fast (fun n => 2^bits n) := by
  have h := TMMultiplyShift.power_nat.comp (EffectiveLibraryBinary.bits.comp
    (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1))))
  simpa only [bit_length,previous_bits] using h

theorem size_fast : Fast SmallDigits.size := by
  rw [funext size_formula]
  exact nat_sub.comp ((nat_mul.comp ((fast_id (α:=ℕ)).pair
    (nat_add.comp (index_fast.pair (fast_const 1))))).pair next_power_fast)

end FourierSchur.SmallUniform

end
end

-- Recursion Node Additive
section

/-! Actual two-child encoding with one charge per recursive child
and additive errors. This uses the promise-only extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursion (linearPrice)
variable {L M u s w : ℕ} {A B : ℝ}

def linearCost (L M u s w : ℕ) (G : Change → ℝ) (E g C : ℝ) (c : ℕ) :=
  let v := width M u w
  let d := 2*delta L u
  linearPrice M d (s-u) v (G ⟨M,u,w,false⟩) (G ⟨M,d,v,true⟩)
    (G ⟨M,rows L u s,v,false⟩) (G ⟨M,s,w,true⟩) E g C L c

theorem additive (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L M u s w : ℕ} {g E η : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Supply L M u s w G (tolerance A L) →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      Encoder M (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (linearCost L M u s w G E g C c) (η + Real.exp (-A*L)) := by
  obtain ⟨C,c,hT⟩ := RowRecursion.linear A B ha
  refine ⟨C,c,?_⟩
  intro L M u s w g E η G h hb hl hL supply hη child hf
  obtain ⟨e₁,e₂,e₃,_,_⟩ := dimensions h
  obtain ⟨_,hΔ,hsize,_⟩ := cut_ok h
  obtain ⟨hv,hvw,_⟩ := width_ok h
  have hcap := (boundary_ok h).2.2
  have hs := h.upper
  have hu := h.site
  let v := width M u w
  let d := 2*delta L u
  let r := retained L u
  have a := supply ⟨M,u,w,false⟩ (by simp [changes])
  have b := supply ⟨M,d,v,true⟩ (by simp [changes,d,v])
  have f := supply ⟨M,rows L u s,v,false⟩ (by simp [changes,v])
  have k := supply ⟨M,s,w,true⟩ (by simp [changes])
  dsimp only at a b f k
  rw [parameter_eq] at a b f k
  have move {x y z : ℕ} {P : ℝ} (e : x = y)
      (p : ∀ hy : 1 ≤ y, AppendPort.Change M y z hy (parameter L (delta L u)) P (tolerance A L)) :
      ∀ hx : 1 ≤ x, AppendPort.Change M x z hx (parameter L (delta L u)) P (tolerance A L) :=
    by subst y; exact p
  have child' : ∀ hx : 1 ≤ d+(s-u), Encoder M (d+(s-u)) v hx E η := by
    unfold d
    rw [e₂]
    exact child
  have e : CutWidth.cutoff M (r+d) w = width M u w := by
    unfold r d
    rw [e₁]
    rfl
  have q := hT (M:=M) (r:=r) (h:=s-u) (w:=w) (g:=g) (E:=E) (η:=η)
    (G₁:=G ⟨M,u,w,false⟩) (G₂:=G ⟨M,d,v,true⟩)
    (G₃:=G ⟨M,rows L u s,v,false⟩) (G₄:=G ⟨M,s,w,true⟩)
    hl (scale_ok h hb).2.1 hL hΔ (by unfold r; omega) (by unfold r; omega)
  dsimp only at q
  rw [e] at q
  exact q hv hvw hcap (move e₁ a _) (b _) (move e₂ f _) (move e₃ k _) hη (child' _) hf

end FourierSchur.RowRecursionPrice

namespace FourierSchur.RecursionNodeRows
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursionPrice (Input rows width Change tolerance linearCost Supply dimensions boundary)

def localCost (L M u s w : ℕ) (G : Change → ℝ) (g C : ℝ) (c : ℕ) :=
  charge M u w 0 (linearCost L M u s w G 0 g C c)

theorem node (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L m M u s w : ℕ} {U E g δ η : ℝ} {G : Change → ℝ},
    M = min m (s*w) → Input L M u s w → ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    0 ≤ δ → 0 ≤ η →
    (∀ hx : 1 ≤ u, Encoder m u w hx U δ) →
    Supply L M u s w G (tolerance A L) →
    (∀ hp : 1 ≤ rows L u s, Encoder m (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    ∀ hs : 1 ≤ s, Encoder m s w hs
      (U + localCost L M u s w G g C c + E) (δ + Real.exp (-A*L) + η) := by
  obtain ⟨C,c,t⟩ := RowRecursionPrice.additive A B ha
  refine ⟨C,c,?_⟩
  intro L m M u s w U E g δ η G hm hi hb hl hL hδ hη top gates next hf
  have k := t hi hb hl hL gates hη (fun hp => (RecursionNodeResize.supplied hm hi).mpr (next hp)) hf
  obtain ⟨e₁,_,e₃,hu,hs⟩ := dimensions hi
  obtain ⟨h₁,h₂,_⟩ := RowRecursionPrice.scale hi
  have h₃ := hi.site
  have h₄ := hi.upper
  have b : ∀ hx : 1 ≤ RowRecursionPrice.retained L u + 2*RowRecursionPrice.delta L u,
      Encoder M (RowRecursionPrice.retained L u + 2*RowRecursionPrice.delta L u)
        w hx U δ := by
    rw [e₁]
    exact fun hx => (RecursionNodeResize.upper hm hi).mpr (top hx)
  have y := extend (by omega) (by omega) (m:=m) (by rw [e₃]; exact hm) hδ (b hu) k
  rw [e₁,e₃] at y
  intro hs'
  refine RectEncoder.weaken (y hs') ?_ (by apply le_of_eq; ring)
  unfold localCost charge linearCost RowRecursion.linearPrice RowRecursion.suffixPrice
  apply le_of_eq
  ring

end FourierSchur.RecursionNodeRows

end
end

-- Row Halving Scale End
section

/-! Algorithm 5.3, line 12. Instantiate Algorithm 5.2 with its child
equal to the true rectangular transform and specialize the four basis
changes to the backward schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width retained boundary)
open RowRecursion (totalPrice)
open GateBounds (narrow)
open RowHalving (loss)
open InitCapacity (factor)
open InitSchedule (size precision fits)
open InitLaunch (Domain)

def tolerance (A : ℝ) (L : ℕ) := Real.exp (-((A+1+1)*L))

def endPrice (L M r v : ℕ) (G : Call → ℝ) (g g' K C : ℝ) (e c : ℕ) :=
  let d := 2*delta L r
  let w := width M r v
  let price := endCost L r v G M
  totalPrice M d (delta L r) w (price r v false) (price d w true)
    (price (height L r) w false) (price (base L r) v true)
    (3*g+K*(rect L M r v)*(L:ℝ)^e) g' C L c

theorem ending (A B : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {L M r v J : ℕ} {g g' : ℝ} {G : Call → ℝ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      AppendPort.Extension M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (endPrice L M r v G g g' K C e c) (loss (A+1) L) := by
  obtain ⟨K,e,hE⟩ := rectangles (A+1+1) B (by linarith)
  obtain ⟨C,c,hT⟩ := RowRecursion.assembly (A+1) B (by linarith)
  refine ⟨K,C,e,c,?_⟩
  intro L M r v J g g' G h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  have he := (hE h ha hf hf').1
  obtain ⟨a,b,d,f⟩ := terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := endCost L r v G M
  let w' := width M r v
  have use := hT (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=p r v false) (G₂:=p (2*delta L r) w' true)
    (G₃:=p (height L r) w' false) (G₄:=p (base L r) v true)
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  exact use hv hv' (areas h).2.2.2.2.1 (a _) (b _) (d _) (f _) he hf'

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Ledger Shared
section

/-! Narrow transport through all lengths at once. The remaining routing
obligation is a single simultaneous column of allowed generators, with
digitized time words and an arbitrary inactive subset of lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def ColumnRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  RoutedColumns (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem shared_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : ColumnRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by
  intro h hh v a hv hx
  have hs := align hA hL hb.letters hb.scale hMD hw hM hD hh v hv
  have he : 0 ≤ err L A := by unfold err; positivity
  have hp := InteractionLayerShare.table (n:=cycles L r A) (b:=L^6) (x:=v) (y:=evolveAll h v)
    hd hb.sites he hr hs
  have hpay := hp.paid hb a hx
  have hg' := frame_price hL hM ht hG hg
  have ht' := frame_precision hL hM ((Nat.cast_le.mpr hb.scale).trans hD)
    (hb.letters.trans_le hb.scale) hδ
  exact hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl ht'

theorem shared {n p : ℕ} (hd : 2 ≤ d) (hA : 0 ≤ A)
    (hL : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : ColumnRoute M d w D L r g (A+4) (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*priceBound M L r t (A+4))
      ((program n p (-1)).length*priceBound M L r t (A+4)) (peak M D G)
      ((program n p (-1)).length*Real.exp (-(A+4)*L)) :=
  script hd (shared_forward hd (by linarith : 0 ≤ A+4) hL hM hMD hw hD hb hδ ht hG hg hr) hh hl

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Depth
section

/-! Each column may mix different alphabet depths. A sweep over depth
uses at most two alphabet sizes per round without multiplying the
number of pulses by the number of possible input lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open QueryCapacity (requests)
open InteractionLayerLedger (Tick Row tick_norm)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

def Panels (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ e ≤ Nat.clog 2 d, ∀ x y : FullFamily M d X,
    (∀ k, depthTick D w m e (x k) (y k)) →
    ∃ n, ∃ u v : X × Positive M → Space n, Reach (stacked hd x) u g ∧
      Reach (stacked hd y) v g ∧ Schedule p D (requests M (sizes d e)) u v

theorem panel_column (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Panels p D w m M d g X hd) (h : Column D w m x y) :
    Path p D M d X (stacked hd x) (stacked hd y)
      ((Nat.clog 2 d+1)*layerFee M g) ((Nat.clog 2 d+1)*capBill M) 0 := by
  obtain ⟨z,hx,hy,hz⟩ := by_depth h
  have aux (j : ℕ) (hj : j ≤ Nat.clog 2 d+1) :
      Path p D M d X (stacked hd (z 0)) (stacked hd (z j))
        (j*layerFee M g) (j*capBill M) 0 := by
    induction j with
    | zero =>
      rw [zero_mul,zero_mul]
      exact .same _
    | succ j ih =>
      obtain ⟨a,u,v,hu,hv,hq⟩ := hr j (by omega) _ _ (hz j)
      have hs : InteractionLayerPrice.Plan p M d D g (stacked hd (z j)) (stacked hd (z (j+1))) :=
        ⟨a,sizes d j,u,v,sizes_card _ _,sizes_bound _ _,hu,hv,hq⟩
      rw [Nat.succ_mul,Nat.succ_mul]
      simpa only [add_zero,layerFee] using (ih (by omega)).trans (Path.layout hm hs)
  rw [← hx,← hy]
  exact aux _ le_rfl

theorem columns_depth (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Panels p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    Path p D M d X (stacked hd x) (stacked hd y)
      (n*((Nat.clog 2 d+1)*layerFee M g)) (n*((Nat.clog 2 d+1)*capBill M)) 0 := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul]
    exact .same _
  | succ n ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (panel_column hd hm hr hz).trans (ih hl)
    rw [Nat.succ_mul n,Nat.succ_mul n,add_comm (n*_),add_comm (n*_)]
    simpa only [zero_add,layerFee] using e

theorem line_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Panels p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*((Nat.clog 2 d+1)*layerFee M g)) (n*((Nat.clog 2 d+1)*capBill M)) ε := by
  unfold Line Row at h
  choose z ht hz hn using h
  have ha : InteractionLayerLedger.Path (Column D w m) n x z :=
    InteractionLayerLedger.Path.together (R:=fun _ => Tick D w m) ht
  have hnorm := columns_norm ha
  have hε := Path.relative (p:=p) (D:=D) hd (x:=z) (y:=y) he
    (fun k i => (hn k i).trans_le (hnorm k i).symm.le)
    (fun k i => by rw [hnorm k i]; exact hz k i)
  simpa only [add_zero,zero_add] using (columns_depth _ hm hr ha).trans hε

theorem table_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Panels p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*((Nat.clog 2 d+1)*layerFee M g))) (b*(n*((Nat.clog 2 d+1)*capBill M))) (b*ε) := by
  induction b generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul,Nat.cast_zero,zero_mul]
    exact .same _
  | succ b ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (line_depth hd hm he hr hz).trans (ih hl)
    rw [Nat.succ_mul b,Nat.succ_mul b,Nat.cast_succ,add_mul (b:ℝ),one_mul,
      add_comm (b*_),add_comm (b*_),add_comm ((b:ℝ)*_)]
    exact e

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Width Masks
section

/-! A common pair of physical masks across lengths. The cutoff is
site dependent, but independent of the branch and of the generator. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerAddress
open Finset PrefixCoordinates QueryCapacity
open InteractionLayerLedger.Comb (Dyadic)
open InteractionLayerShare (Clock grow expandArm)
variable {M t n k : ℕ} {r : Row (Sites k)}

def cutoff (t : ℕ) (a : Sites M) :=
  max a.2.val ((2 * (ix t a / 2) + 1)*2^t)

def pickSide (t : ℕ) (i : Fin (n+1)) (j : Fin (2^n)) (a : Sites M) : Bool → Prop :=
  Fin.cases (motive := fun _ => Bool → Prop) (fun c => ix t a = 2*j.val + c.toNat)
    (fun l c => if c then ix t a % 2 = 0 ∧ ix t a / 2 / 2^l.val = 2*j.val+1
      else ix t a / 2 / 2^l.val = 2*j.val) i

def staticMask (M t : ℕ) (b : Bool) (i : Fin (n+1)) (c : Bool) (j : Fin (2^n)) :=
  univ.filter fun a : Sites M => a.1 = b ∧ pickSide t i j a c

theorem local_masks (h : Dyadic r t) (hl : r.n ≤ 2^n)
    (i : Fin (n+1)) (j : Fin (2^n)) (a : Sites k) :
    (a ∈ left hl r.A r.B i j ↔ live t r.b a ∧ pickSide t i j a false) ∧
    (a ∈ right hl r.A r.B i j ↔ live t r.b a ∧ pickSide t i j a true) := by
  cases i using Fin.cases with
  | zero => exact sibling_addresses h hl j a
  | succ l => exact interval_addresses h hl l j a

theorem lifted (k : Clock M) (b c : Bool) (i : Fin (n+1)) (j : Fin (2^n))
    (P : Fin (2^n) → Finset (Sites k.val))
    (h : ∀ a, a ∈ P j ↔ live t b a ∧ pickSide t i j a c) (s : Sites M) :
    s ∈ expandArm k P j ↔ cutoff t s < k.val ∧ s ∈ staticMask M t b i c j := by
  rw [expandArm,InteractionLayerShare.addSites,mem_map,staticMask,mem_filter,and_iff_right (mem_univ s)]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨⟨hb,hl⟩,hc⟩ := (h a).mp ha
    exact ⟨max_lt a.2.isLt hl,hb,hc⟩
  · rintro ⟨hp,hb,hc⟩
    obtain ⟨hk,hl⟩ := max_lt_iff.mp hp
    let a : Sites k.val := (s.1,⟨s.2.val,hk⟩)
    exact ⟨a,(h a).mpr ⟨⟨hb,hl⟩,hc⟩,rfl⟩

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Share Clock
section

/-! A classical lookup on the retained length register. Its cost is
linear in capacity times the clock precision. No list of controlled
quantum queries needs to be generated. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open QueryPhysical BitCircuit RoutingCircuit
open ElementaryFixed (W quant)
variable {M d p D : ℕ} {X : Type} {B : Type} [Encoding B]

def fetchFee (M b : ℕ) := 2+M*(0+2+(4*Nat.clog 2 (M+1)+5)+2+b*3)

theorem fetch (f : Clock M → B) :
    From (fun k : Clock M => k) f (fetchFee M (width B)) := by
  let F (i : ℕ) (k : Clock M) := f ⟨min i k.val,lt_of_le_of_lt (min_le_right _ _) k.isLt⟩
  let t := 0+2+(4*Nat.clog 2 (M+1)+5)
  have sub (i : ℕ) (hi : i ≤ M) :
      From (fun k : Clock M => k) (F i) (2+i*(t+2+width B*3)) := by
    induction i with
    | zero =>
      rw [zero_mul,add_zero]
      exact SparseLookup.from_eq (LabelRankBits.const _ (f ⟨0,Nat.succ_pos _⟩))
        (fun k => congrArg f (Fin.ext (min_eq_left (Nat.zero_le k.val)).symm))
    | succ i ih =>
      let j : Clock M := ⟨i,Nat.lt_succ_of_le (by omega)⟩
      have h : From (fun k : Clock M => k) (fun k => decide (j < k)) t := by
        have h := fin_compare (M+1)
        unfold Compare at h
        exact ((From.self _).pair (LabelRankBits.const _ j)).map h
      have hj := LabelRankBits.const (fun k : Clock M => k) (f ⟨i+1,by omega⟩)
      have hc := (h.pair (hj.pair (ih (by omega)))).map (RoutingCircuit.select B)
      refine (SparseLookup.from_eq hc ?_).weaken (by rw [Nat.succ_mul i]; omega)
      intro k
      change (if decide (j < k) then f ⟨i+1,by omega⟩ else F i k) = F (i+1) k
      by_cases hjk : j < k
      · rw [if_pos (decide_eq_true hjk)]
        exact congrArg f (Fin.ext (min_eq_left (show i+1 ≤ k.val from hjk)).symm)
      · rw [if_neg (fun h => hjk (of_decide_eq_true h))]
        have hk : k.val ≤ i := le_of_not_gt (show ¬ i < k.val from hjk)
        exact congrArg f (Fin.ext ((min_eq_right hk).trans
          (min_eq_right (hk.trans (Nat.le_succ i))).symm))
  exact SparseLookup.from_eq (sub M le_rfl) fun k =>
    congrArg f (Fin.ext (min_eq_right (Nat.le_of_lt_succ k.isLt)))

def timeCost (M d p : ℕ) :=
  pulseCost M d p (fetchFee M (width (W p × Bool)) + (heads M+heads M) + 0)

theorem clocks (s : Clock M → ℝ) (b : Clock M → Bool) (p : ℕ) :
    From (fun k : Clock M => k) (fun k => masked (quant p (s k)) (b k) k)
      (fetchFee M (width (W p × Bool)) + (heads M+heads M) + 0) := by
  let q (k : Clock M) := (quant p (s k), b k)
  have h := (fetch q).pair ((compute_prefix M).pair (compute_prefix M))
  refine h.trans ?_
  let f := From.self (fun k : Clock M => (q k,prefixMask k,prefixMask k))
  exact f.fst.fst.pair (f.fst.snd.pair f.snd)

theorem timed (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D) (p : ℕ)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (b : Clock M → Bool)
    {x y : FullFamily M d X}
    (hy : ∀ z : X × Positive M, joined hd y z = InteractionLayerLayout.act D
      (masked (quant p (s z.2.val)) (b z.2.val) z.2.val) (s z.2.val) (joined hd x z)) :
    InteractionLayerPrice.Plan p M d D (timeCost M d p) (stacked hd x) (stacked hd y) :=
  paired hd hm (clocks s b p) s hs (fun _ => rfl) (fun _ => all_widths hD _ _) hy

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Evolution
section

/-! Simultaneous evolution on the two prefixes of every length, with
the genuine ambient Hamiltonian, not a promise about the output. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open InteractionLayerEvolve (lane Chart)
open PrefixCoordinates (Sites β)
open QueryPhysical (left right Controls capBill)
open QueryPrecision (evolution)
open ElementaryFixed (quant W)
open Finset
variable {M d p D : ℕ} {X : Type}

def half (k : Clock M) (b : Bool) : Finset (Sites k.val) := univ.filter fun s => s.1 = b

theorem side_left (k : Clock M) (t : W p) (b : Bool) (j : Fin (M+M)) :
    j ∈ left (masked t b k) ↔ j ∈ used k ∧ (lane M j).1 = false := by
  rw [left,mem_image,mem_used]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have he : lane M (i.castAdd M) = (false,i) := (lane M).apply_symm_apply (false,i)
    rw [he]
    exact ⟨of_decide_eq_true (mem_filter.mp hi).2,rfl⟩
  · rintro ⟨hi,hj⟩
    refine ⟨(lane M j).2,mem_filter.mpr ⟨mem_univ _,decide_eq_true hi⟩,?_⟩
    change (lane M).symm (false,(lane M j).2) = j
    rw [← hj,Prod.mk.eta,Equiv.symm_apply_apply]

theorem side_right (k : Clock M) (t : W p) (b : Bool) (j : Fin (M+M)) :
    j ∈ right (masked t b k) ↔ j ∈ used k ∧ (lane M j).1 = true := by
  rw [right,mem_image,mem_used]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have he : lane M (Fin.natAdd M i) = (true,i) := (lane M).apply_symm_apply (true,i)
    rw [he]
    exact ⟨of_decide_eq_true (mem_filter.mp hi).2,rfl⟩
  · rintro ⟨hi,hj⟩
    refine ⟨(lane M j).2,mem_filter.mpr ⟨mem_univ _,decide_eq_true hi⟩,?_⟩
    change (lane M).symm (true,(lane M j).2) = j
    rw [← hj,Prod.mk.eta,Equiv.symm_apply_apply]

theorem side (hd : 1 ≤ d) (k : Clock M) {s : Finset (Fin (M+M))} {b : Bool}
    (h : ∀ j, j ∈ s ↔ j ∈ used k ∧ (lane M j).1 = b) :
    (frame hd k).Side (half k b) s := by
  refine ⟨fun j hj => ((h j).mp hj).1,?_,?_⟩
  · intro a
    rw [h,half,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun hh => hh.2,fun hh => ⟨a.property,hh⟩⟩
  · intro i _ _
    exact (axis k).surjective i

def across (D : ℕ) (t : ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => evolution
    (MixedConnection.coupling Prod.fst (half k.val false) (half k.val true) univ)
    D t (x k i)

theorem window_action (hd : 1 ≤ d) (p D : ℕ) (t : ℝ)
    (x : FullFamily M d X) (z : X × Positive M) :
    joined hd (across D t x) z = InteractionLayerLayout.act D
      (masked (quant p (-t)) true z.2.val) (-t) (joined hd x z) := by
  let k := z.2.val
  have hL := side hd k (side_left k (quant p (-t)) true)
  have hR := side hd k (side_right k (quant p (-t)) true)
  have hI : univ.map (frame hd k).alphabet = (univ : Finset (Fin d)) := by
    ext i
    exact iff_of_true (mem_map.mpr ⟨i,mem_univ _,rfl⟩) (mem_univ _)
  have he := Chart.read_evolution (o:=Prod.fst) (a:=false) (b:=true) hL hR
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) hI
    D t (x z.2 z.1)
  rw [joined_eq,joined_eq]
  exact he

def acrossFee (M d p : ℕ) := pulseCost M d p (2+(2+(heads M+heads M)))

theorem across_plan (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D)
    (p : ℕ) (t : ℝ) (ht : |t| ≤ 1) (x : FullFamily M d X) :
    InteractionLayerPrice.Plan p M d D (acrossFee M d p)
      (stacked hd x) (stacked hd (across D t x)) :=
  prefix_plan hd hm hD p (-t) (by rw [abs_neg]; exact ht) true (window_action hd p D t x)

theorem across_path (hd : 1 ≤ d) (hm : 0 < M) (hD : M ≤ D)
    (p : ℕ) (t : ℝ) (ht : |t| ≤ 1) (x : FullFamily M d X) :
    Path p D M d X (stacked hd x) (stacked hd (across D t x))
      (gateCost M (acrossFee M d p) + gateCost M (acrossFee M d p)) (capBill M) 0 :=
  Path.layout hm (across_plan hd hm hD p t ht x)

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Dynamic Cut
section

/-! At each interval depth there are at most two alphabet sizes.
Each size has a logarithmic number of capacity buckets. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open InteractionLayerRoute (testCost downFee digitFee keyFee markFee watchFee
  noticesFee armFee scanFee selectedFee groupFee forwardFee)
open QueryKey (keyBits bits)
open QueryCapacity (buckets bucket_card)
open QueryPulseThreshold (threshold base)
variable {M d H K j m p t L r : ℕ} {A : ℝ} {s : Finset ℕ}

theorem watch_bound (h : Room M (keyBits (2*M) d) H) (hm : m ≤ Nat.clog 2 d) :
    watchFee M d m ≤ 270*(M*H^3) := by
  have ht : markFee d ≤ 35*H^3 := by
    have := h.letters.2.2
    have := h.scale
    have : H ≤ H^3 := Nat.le_self_pow (by decide) _
    change 2+(9*Nat.clog 2 (d+1)+9)+Nat.clog 2 (d+1)*3 ≤ _
    omega
  have hk := h.keywork hm
  have hu : 2*M*markFee d ≤ 70*(M*H^3) :=
    (Nat.mul_le_mul_left (2*M) ht).trans_eq (by ring)
  unfold watchFee keyFee
  omega

theorem group_bound (h : Room M (keyBits (2*M) d) H) (hp : p ≤ H)
    (hm : m ≤ Nat.clog 2 d) (hj : j ≤ d) (K : ℕ) :
    groupFee p M d m K j ≤ 32000000000000*(M*H^3) := by
  have h₁ : 2*M*(testCost d+2) ≤ 120*(M*H^3) :=
    (Nat.mul_le_mul_left (2*M) h.ops.1).trans_eq (by ring)
  have h₂ : 2*M*downFee d ≤ 120*(M*H^3) :=
    (Nat.mul_le_mul_left (2*M) h.ops.2).trans_eq (by ring)
  have hl := h.scale
  have hb := h.letters.1
  have hN := Nat.div_le_self (4*M) K
  have hK := Nat.div_mul_le_self (4*M) K
  have ht := h.search hN (by omega : 2 ≤ 8*H)
  have hu := (h.table hN hK (by omega : bits d ≤ 8*H)).1
  have hv := h.chips hp hj hN hK
  have hk := h.keywork hm
  have hg := h.pos.trans_le h.one
  unfold groupFee selectedFee scanFee noticesFee armFee keyFee
  omega

theorem cut_bound (h : Room M (keyBits (2*M) d) H) (hp : p ≤ H)
    (hm : m ≤ Nat.clog 2 d) (hs : s.card ≤ 2) (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    forwardFee p M d m s ≤ 65000000000000*(M*H^4) := by
  have hf (j : ℕ) (hu : j ∈ s) :
      (∑ K ∈ buckets M, groupFee p M d m K j) ≤ 32000000000000*(M*H^4) := by
    calc
      _ ≤ ∑ _ ∈ buckets M, 32000000000000*(M*H^3) :=
        Finset.sum_le_sum (fun K _ => group_bound h hp hm (hj j hu).2 K)
      _ = (Nat.clog 2 M+1)*(32000000000000*(M*H^3)) := by
        rw [Finset.sum_const,bucket_card,Nat.nsmul_eq_mul]
      _ ≤ H*(32000000000000*(M*H^3)) := Nat.mul_le_mul_right _ h.size
      _ = _ := by ring
  have ht := Finset.sum_le_sum hf
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at ht
  have hu := ht.trans (Nat.mul_le_mul_right _ hs)
  have hw := watch_bound h hm
  have hc : M*H^3 ≤ M*H^4 := Nat.mul_le_mul_left M (Nat.pow_le_pow_right h.scale (by decide))
  have hg := h.pos.trans_le h.one
  unfold forwardFee
  omega

theorem cut_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hm' : m ≤ Nat.clog 2 d)
    (hs : s.card ≤ 2) (hj : ∀ j ∈ s, 0 < j ∧ j ≤ d) :
    forwardFee p M d m s ≤ M*L^(4*t+27) := by
  calc
    _ ≤ 65000000000000*(M*(4*L^t)^4) :=
      cut_bound (interval_room hL ht hM hm hd) (by omega) hm' hs hj
    _ = (65000000000000*4^4)*(M*(L^t)^4) := by ring
    _ ≤ L^27*(M*(L^t)^4) := Nat.mul_le_mul_right _
      ((by decide : 65000000000000*4^4 ≤ 4^27).trans (Nat.pow_le_pow_left (base hL).1 _))
    _ = _ := by rw [pow_add,mul_comm 4 t,pow_mul]; ring

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Route Program
section

/-! A shared branch-dependent layout. The four static fields for all
sites can be computed once and reused at every alphabet and capacity.
This adds their cost once, even for a coherent control over lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

open PrefixCoordinates (Sites)
open InteractionLayerEvolve (Copies cutRow cut_bound)
open InteractionLayerShare (gather wrap merge)
variable {X A : Type} [Encoding A] {R : ℕ} {rs : X → Layer (Sites M) d}
  {sizes : Finset ℕ} {e : Fin (2*M) ≃ Sites M} {x : X → Sites M → Fin d}
  {tag : X → Bits n} {f : X → A}

theorem program_watch (hl : ∀ a, Level m (rs a)) (hs : ∀ a, Static (rs a))
    (hf : From f (branch e tag x) 0)
    (hz : From f (fun a => encode e (rs a) m (x a ∘ e)) (keyFee M d m)) :
    From f (fun a => Copies.Reg.mk (cutTag e (encode e (rs a) m (x a ∘ e)) (x a) (tag a)))
      (watchFee M d m) := by
  let z := fun a => encode e (rs a) m (x a ∘ e)
  have hr := hz.pair hf.snd
  have hi := idle_from hl hs x (z:=z) (e:=e) (fun _ => rfl)
  have hw := hr.trans (pair_free (From.self _).fst hi)
  have hu := merge (y:=tag) hf.fst (wrap hw)
  unfold watchFee
  exact hu.weaken (by omega)

theorem programmable (p : ℕ) (e : Fin (2*M) ≃ Sites M)
    (hl : ∀ a, Level m (rs a)) (hs : ∀ a, Static (rs a)) (hr : ∀ a, Regular Prod.fst (rs a))
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (tag : X → Bits n) (s : X → Bool → ℝ)
    (x : X → Sites M → Fin d) (hc : ∀ c, Copies tag (fun u => code (quant p (s u c))))
    (hpanel : From (branch e tag x) (fun a => panel e Prod.fst (rs a)) R) :
    From (fun u => (Copies.Reg.mk (tag u),x u ∘ e))
      (fun u => Copies.Reg.mk (cutRow p (s u) e (rs u) m sizes (tag u) (x u)))
      (R + forwardFee p M d m sizes) := by
  let src := fun a => (branch e tag x a,panel e Prod.fst (rs a))
  let z := fun u => encode e (rs u) m (x u ∘ e)
  have h : ∀ u, fiber e (rs u) m (z u) (x u) := fun _ => rfl
  let v := fun u => cutBits p (s u) e Prod.fst (rs u) m (z u) (x u)
  refine (append_copy hpanel).trans (t:=forwardFee p M d m sizes) ?_
  have hf : From src (branch e tag x) 0 := (From.self src).fst
  have hp : From src (fun a => panel e Prod.fst (rs a)) 0 := (From.self src).snd
  have hz := panel_keys (x:=x) hp hf.snd m
  have hn := panel_sign hp
  have ht := after_free hf (times_from p e tag s x hc)
  refine gather (M:=M) (sizes:=sizes) (v:=v) (B:=groupFee p M d m)
    (program_watch hl hs hf hz) ?_
  intro K hk j hmem
  obtain ⟨h₁,h₂⟩ := hj j hmem
  let neg := fun a => signAt Prod.fst (rs a) ∘ e
  let y := fun u => selected p K (4*M/K) h₁ (s u) (neg u) (z u) (x u ∘ e)
  have hu := program_selected (z:=z) (x:=fun u => x u ∘ e) (s:=s) (neg:=neg)
    (fun u => decode_site (h u)) hz hf.snd hn ht K (4*M/K) h₁
  refine ⟨_,fun u => code (y u),wrap hu,?_⟩
  intro i hi
  let q : Fin (4*M/K) := ⟨i,hi⟩
  have he (u : X) : v u ⟨K,j,i⟩ = code (y u q) :=
    (selected_eq (hl u) (hs u) (h u) (cut_bound e (hl u) (hs u) (hr u) (x u))
      (hr u) hk q hi h₁ h₂ p (s u)).symm
  simp_rw [he]
  exact Copies.get y q

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link Book
section

/-! A common branch register for every layer in a script. A list of
layers may vary its generator count, widths, and signed clock words. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model BitCircuit ElementaryFixed
open QuerySegmentsLayer (Layer Wired Full)
open InteractionLayerEvolve (Copies)
open NandCompiler (join)
variable {J : Type} {M d w k n p l : ℕ} {τ : J → Bits n}

def bookWords (p l : ℕ) (ys : List (Layer J M d w k)) (j : J) (i : Fin ys.length) :=
  times p l (ys.get i).z j

def book (τ : J → Bits n) (p l : ℕ) (ys : List (Layer J M d w k)) (j : J) :=
  join (τ j) (code (bookWords p l ys j))

def bookBits (n p l a : ℕ) := n + width (Fin a → Fin l → Bool → W p)

theorem book_injective (hτ : Function.Injective τ) (p l : ℕ) (ys : List (Layer J M d w k)) :
    Function.Injective (book τ p l ys) := by
  intro i j he
  apply hτ
  funext u
  exact (NandCompiler.join_left (τ i) (code (bookWords p l ys i)) u).symm.trans
    ((congrFun he _).trans (NandCompiler.join_left (τ j) (code (bookWords p l ys j)) u))

theorem book_reads (τ : J → Bits n) (p : ℕ) (ys : List (Layer J M d w k))
    {y : Layer J M d w k} (hy : y ∈ ys) (hl : ∀ j, (y.z j).length ≤ l) :
    Reads (book τ p l ys) p y.z := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  let v := fun j => code (bookWords p l ys j)
  have he : Copies (book τ p l ys) (stamped τ p l (ys.get i).z) :=
    (Copies.fst τ v).pair ((Copies.snd τ v).trans (Copies.get (bookWords p l ys) i))
  intro j t ht b
  exact he.trans (reads τ p (ys.get i).z hl j t ht b)

theorem increase [Fintype J] {X : Type} {D b f g : ℕ}
    {P : PiLp 2 (fun _ : J => Full M d) →ₗᵢ[ℂ] Space n}
    {y : Layer J M d w k} (h : Wired P X p M D b f y) (hfg : f ≤ g) :
    Wired P X p M D b g y := by
  apply (InteractionLayerWire.wired_iff _ _).mpr
  intro i t hi ht u hu
  obtain ⟨I,hI,r,s,v,z,β,γ,hs,hj,hv,hz,he⟩ :=
    (InteractionLayerWire.wired_iff _ _).mp h i t hi ht u hu
  exact ⟨I,hI,r,s,v,z,β,γ,hs,hj,hv.mono hfg,hz.mono hfg,he⟩

theorem bookBits_eq (n p l a : ℕ) : bookBits n p l a = n + a*(l*(2*(2*p+4))) := by
  simp only [bookBits,width_function,Fintype.card_fin,Fintype.card_bool,W,width_bitvec]

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Direct
section

/-! Load and erase just the current pair of signed clock words around a
pulse. This construction leaves the input embedding independent of the
chosen script, the precision and the lengths of the digital lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model BitCircuit
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QueryCapacityPack (embed)
open QueryPulse (RegisterWord Tables)
open ElementaryFixed (val W)
open InteractionLayerWire (lay operator wired_iff)
variable {J X : Type} [Fintype J] {M d w D n p k b f : ℕ} {τ : J → Bits n}

def currentFee (M d a n p : ℕ) := tagFee M d a n (width (Fin 1 → Bool → W p))

theorem use_current (hτ : Function.Injective τ) (y : Layer J M d w k)
    (h : ∀ z : J → RegisterWord y.s.q k, (∀ j, (z j).length ≤ 1) →
      Wired (embed d (source M) (injective hτ p 1 z)) X p M D b f {y with z := z}) :
    Wired (embed d (source M) hτ) X p M D b (currentFee M d (Fintype.card J) n p + f) y := by
  apply (wired_iff _ _).mpr
  intro i t _ ht u hu
  let z : J → RegisterWord y.s.q k := fun j => [(i,t j)]
  have he : Tables z i t := ⟨0,fun _ => rfl⟩
  have hz := h z (fun _ => le_rfl)
  let g := times p 1 z
  have hf : Function.Injective (includeTag τ g) := injective hτ p 1 z
  let v := fun x j => QueryFlow.embed (source M) (y.s.T w) (u x j)
  let v' := fun x j => ModeDecomposition.rotation (operator y i) (val (t j)) (v x j)
  have h₁ := add_tag (source M) hτ g (fun _ _ => 0) hf v
  have h₂ := add_tag (source M) hτ g (fun _ _ => 0) hf v'
  have hg := (wired_iff _ _).mp hz i t he ht u
    (fun x => (QuerySegmentsBank.reach_norm h₁ x).trans_le (hu x))
  exact lay hg h₁ h₂

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Wired
section

/-! A single branch register suffices for a whole list of pulse words.
The original layer interface is obtained by applying the signed read to
the actual indexed table, followed by the cut layout on the sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (cut)
open QueryCutLevelRows (Cuts)
open PrefixCoordinates (Sites)
open ElementaryFixed (val quant)
open InteractionLayerEvolve (Copies)
variable {J X : Type} [Fintype J] {M d w D n p k a c : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {τ : J → Bits n}

def Clocked (τ : J → Bits n) (p : ℕ) (t : J → ℝ) :=
  ∀ b, Copies τ (fun j => code (quant p (signed t j b)))

theorem wired_of_maps (b : ℕ) (hτ : Function.Injective τ)
    (hr : Cuts rs) (hw : w ≤ D)
    (hf : ∀ t, Clocked τ p t → From (plain d (source M) τ)
      (packed p (source M) rs (depth rs) (sizes rs) τ (signed t)) a)
    (hb : ∀ t, From (packed p (source M) rs (depth rs) (sizes rs) τ (signed t))
      (plain d (source M) τ) c)
    (y : Layer J M d w k) (hy : y.s = cut D rs) (h : Reads τ p y.z) :
    Wired (QueryCapacityPack.embed d (source M) hτ) X p M D b
      (cutFee p M d n b (sizes rs) a c) y := by
  rcases y with ⟨s,T,unit,inv,self,z⟩
  change s = cut D rs at hy
  subst s
  apply (InteractionLayerWire.wired_iff _ _).mpr
  intro i t hi ht u _
  let v : J → ℝ := fun j => val (t j)
  have hc : Clocked τ p v := h i t hi
  have hu := cut_layout_of_from b hτ (depth_ok hr).2 hr (sizes_card hr) (size_ok hr) size_mem
    hw v ht (hf v hc) (hb v) u i
  exact hu

end FourierSchur.InteractionLayerLink

end
end

-- Small Convert Log
section

/-! The additional cost of the two exact encoding changes is quadratic
up to logarithms, with constants independent of the error parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace FourierSchur.SmallConvert
open Model NandCompiler Krovi SchurSlice LabelConversion
variable {n N : ℕ} {ε : ℝ}

theorem physical {c : Circuit N} (hn : 0 < n) (h : SmallQFT.Action n N c ε) :
    ∃ a, ∃ d : Circuit (W n+a), d.length ≤ c.length+(n+2)*rowCost n ∧
      Fourier n a d ε := by
  obtain ⟨a,b,e,_⟩ := h
  obtain ⟨z,d,hd,ed⟩ := enclose (enter hn) (leave hn) a b c
    (fun x => ε * ‖coef x‖) (fun x => e (coef x))
  refine ⟨z,d,hd.trans (by ring_nf; exact le_rfl),?_⟩
  intro x hx
  simpa only [size hn x,hx,mul_one] using ed x

def K : ℝ := 400000 * (3/Real.log 2+1)^3

theorem K_pos : 0 < K := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold K
  positivity

theorem row_log (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    (digits n:ℝ)+1 ≤ (3/Real.log 2+1)*Real.log (n/ε) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ := (Krovi.logarithm hn he hu).1
  have h₁ : Real.log (n:ℝ) ≤ Real.log (n/ε) :=
    Real.log_le_log (by positivity) ((le_div_iff₀ he).mpr (by nlinarith))
  have h₂ : (digits n:ℝ) ≤ (SmallValid.bits n:ℝ)+1 := by
    exact_mod_cast SmallRows.digits_le n
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3/Real.log 2 by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity)
  linarith [SmallQFT.bits_real hn]

theorem conversion (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    (((n+2)*rowCost n : ℕ):ℝ) ≤ K*(n:ℝ)^2*Real.log (n/ε)^3 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)+2 ≤ 2*n := by linarith
  have h₂ : (n:ℝ)+1 ≤ 2*n := by linarith
  have h₃ := row_log hn he hu
  unfold rowCost
  push_cast
  calc
    _ ≤ (2*n:ℝ)*(100000*(2*n)*((3/Real.log 2+1)*Real.log (n/ε))^3) := by
      gcongr
    _ = _ := by unfold K;ring

end FourierSchur.SmallConvert

end
end

-- Small Uniform Allot
section

/-! # A.7. Binary precision and memory arithmetic for all induction levels -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

theorem fast_power (p : ℕ) : Fast (fun x : ℕ => x^p) := by
  induction p with
  | zero => simp only [pow_zero]; exact fast_const 1
  | succ p ih =>
    simp only [pow_succ]
    exact nat_mul.comp (ih.pair fast_id)

theorem polynomial_fast (P : Polynomial ℕ) : Fast (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [Polynomial.eval_add]
    exact nat_add.comp (hp.pair hq)
  | monomial i a =>
    simp only [Polynomial.eval_monomial]
    exact nat_mul.comp ((fast_const a).pair (fast_power i))

theorem envelope_fast : Fast SmallCost.poly := by
  obtain ⟨P,hP⟩ := SmallCost.polynomial
  rw [← funext hP]
  exact polynomial_fast _

theorem precision_fast : Fast (fun x : ℕ × ℕ => precision x.1 x.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  exact nat_add.comp ((nat_add.comp ((fast_const 8).pair
    (nat_mul.comp ((index_fast.comp h.fst).pair (fast_const 3))))).pair h.snd)

def allot (n D : ℕ) := 4000000000001 * SmallCost.memory n (precision n D)

theorem cost_fast (c : ℕ) {u v : ℕ × ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun x : ℕ × ℕ => c*(x.1*(u x+1) + v x)) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hb := nat_add.comp (hu.pair (fast_const 1))
  have hm := nat_mul.comp (h.fst.pair hb)
  exact nat_mul.comp ((fast_const c).pair (nat_add.comp (hm.pair hv)))

theorem memory_fast (c : ℕ) : Fast (fun x : ℕ × ℕ => c*SmallCost.memory x.1 (precision x.1 x.2)) :=
  cost_fast (u:=fun x => bits x.1) (v:=fun x => SmallCost.poly (precision x.1 x.2))
    c (index_fast.comp (fast_id (α:=ℕ × ℕ)).fst) (envelope_fast.comp precision_fast)

theorem allot_fast : Fast (fun x : ℕ × ℕ => allot x.1 x.2) := memory_fast 4000000000001

theorem room (n D : ℕ) (h : 1 ≤ n) :
    let v := precision n D
    SmallDigits.space v v n ≤ allot n D ∧ ((SmallDigits.cost v v n:ℕ):ℝ) ≤ SmallCost.gates n v :=
  SmallCost.total h (by unfold bits precision; omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Exec
section

/-! # Physical contracts for the actual routed stage, with its own gate count -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires off off_injective)
open SmallGrowth (costLayer errorLayer spaceLayer)
open SmallDigits (space cost loss slice input_norm)

variable {a b u W : ℕ} {δ : ℝ}

def Executes {X : Type} {n m : ℕ} (x : X → Space n) (y : X → Space m) (s : X → ℝ)
    {N : ℕ} (C : Circuit N) (δ : ℝ) : Prop :=
  ∃ hi : n ≤ N, ∃ ho : m ≤ N,
    ∀ i, ‖run C (ReachPad hi (x i)) - ReachPad ho (y i)‖ ≤ δ * s i

theorem Executes.widened {X : Type} {x : X → Space n} {y : X → Space m} {s : X → ℝ}
    {C : Circuit N} (h : Executes x y s C δ) (hW : N ≤ W) :
    Executes x y s (widen hW C) δ := by
  obtain ⟨hi,ho,he⟩ := h
  refine ⟨hi.trans hW,ho.trans hW,fun i => ?_⟩
  rw [← ReachPad_comp hi hW,← ReachPad_comp ho hW,widen_run,← map_sub,LinearIsometry.norm_map]
  exact he i

theorem Executes.follow {X : Type} {x : X → Space n} {y : X → Space m}
    {z : X → Space t} {s : X → ℝ} {C D : Circuit N} {ε : ℝ}
    (h : Executes x y s C δ) (g : Executes y z s D ε) :
    Executes x z s (C ++ D) (δ+ε) := by
  obtain ⟨hi,hu,hc⟩ := h
  obtain ⟨_,ho,hd⟩ := g
  refine ⟨hi,ho,fun i => ?_⟩
  rw [run_append,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run D (ReachPad hu (y i))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add (hc i) (hd i)

def FourierExec (n : ℕ) (C : Circuit N) (δ : ℝ) :=
  Executes (@SmallDigits.input n) (fun x => fourier n x) (fun x => ‖x‖) C δ

def StageExec (k : ℕ) (C : Circuit N) (δ : ℝ) :=
  Executes (fun x => first k x) (fun x => goal k x) (fun x => ‖x‖) C δ

def LayerExec (k : ℕ) (C : Circuit N) (δ : ℝ) :=
  Executes (fun x => first k x) (fun x => fourier (k+1) x) (fun x => ‖x‖) C δ

theorem execute_one : FourierExec 1 ([] : Circuit 0) 0 := by
  refine ⟨le_rfl,le_rfl,fun x => ?_⟩
  have he : ReachPad (show SmallDigits.size 1 ≤ 0 from le_rfl) (SmallDigits.input x) =
      ReachPad (show after 0 ≤ 0 from le_rfl) (fourier 1 x) :=
    congrArg (ReachPad (show SmallDigits.size 1 ≤ 0 from le_rfl)) (SmallDigits.one x)
  exact (congrArg norm (sub_eq_zero.mpr he)).trans_le (by simp)

theorem execute_child {C : Circuit N} (h : FourierExec (k+1) C δ) (hδ : 0 ≤ δ) :
    Executes (fun x => SmallDigits.input x) (fun x => first (k+1) x) (fun x => ‖x‖)
      (SchurControl.carry (registers (k+1)) C) δ := by
  obtain ⟨hi,ho,ec⟩ := h
  refine ⟨Nat.add_le_add_left hi _,Nat.add_le_add_left ho _,fun x => ?_⟩
  have h := SmallGrowth.carry_bound off (off_injective _) hi ho
    (fun d => SmallDigits.input (slice x d)) (fun d => fourier (k+1) (slice x d))
    C hδ (fun d => by rw [input_norm]; exact ec _)
  rw [← SmallDigits.decompose,SmallDigits.after_child] at h
  exact h.trans_eq (congrArg (fun t : ℝ => δ*t) (input_norm x))

theorem execute_drop {C : Circuit N} (h : StageExec k C δ) (hW : wires k ≤ N) :
    LayerExec k (C ++ widen hW (drop k)) δ := by
  obtain ⟨hi,_,he⟩ := h
  refine ⟨hi,(Nat.le_add_left _ _).trans hW,fun x => ?_⟩
  rw [run_append,← ReachPad_comp (Nat.le_add_left (after k) (registers k)) hW,
    ← drop_run,← widen_run,← map_sub,LinearIsometryEquiv.norm_map]
  exact he x

theorem execute_fwd_rev {C : Circuit N} {ε : ℝ} (h : FourierExec n C δ) (hδ : δ ≤ ε) :
    SmallQFT.Action n N C ε := by
  obtain ⟨a,b,ec⟩ := h
  have e (x : Vec n) := (ec x).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  refine ⟨a,b,e,fun x => ?_⟩
  rw [run_dagger,← (run C).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact e x

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Assembly
section

/-! Algorithm 5.3 with its terminal call to Algorithm 5.2 expanded.
External circuit inputs are the actual basis changes of capacity M and
the two width-v Fourier primitives used three times each. The initial
alphabet and number of iterations are selected before these inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta boundary)
open InitSchedule (size precision fits)
open InitLaunch (Domain)
open InitCapacity (factor)
open GateBounds (narrow)
open RowHalving (loss permutation charge)

def cost (L M r v J b : ℕ) (A B : ℝ) (G : Call → ℝ) (g g' K C : ℝ) (e c : ℕ) :=
  charge M b J r A B L (top L M r v G) (bottom L M r v G)
    (endPrice L M r v G g g' K C e c)

theorem delayed {A : ℝ} {L : ℕ} : tolerance A L ≤ loss (A+1) L := by
  unfold tolerance loss
  exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])

theorem assembly (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A B L) a) ∧
      ∀ (G : Call → ℝ) (g g' : ℝ),
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      RoutedBoth (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (cost L M r v J b A B G g g' K C e c) (Real.exp (-A*L)) := by
  obtain ⟨K,C,e,c,hend⟩ := ending A B hA
  refine ⟨K,C,e,c,?_⟩
  intro L M r v h ha hl hL q
  obtain ⟨hpow,hbig,hr,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  have h4 : 4 ≤ L := by exact_mod_cast (by linarith : 4 ≤ (L:ℝ))
  obtain ⟨J,b,hj,hf,hb,hw,he,_,hphys⟩ := RowHalving.assembly hr h.site
    (by omega : 16 ≤ L^5) hbig hA hB hl hm v
  refine ⟨J,b,hj,hf,hb,hw,he,call_count ..,stage h ha h4 hw he,?_⟩
  intro G g g' supply f f'
  have tail := hend h ha hl' hL supply f f'
  exact hphys _ _ _ (pairs h delayed supply) tail

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Ledger Finish
section

/-! One shared plan per prescribed band. Summing over the elementary
partitions and the digital approximation never pays for all M lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
open InteractionLayerShare (FullFamily Positive)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M D w m k d n : ℕ} {X : Type}

theorem classify {x y : X → Full k d} (hk : k ≤ M) (h : Tick D w m x y) :
    ∃ b : Band M d, Slot D w m b x y := by
  have hq := Nat.clog_mono_right 2 hk
  let c : Fin (Nat.clog 2 M+1) := ⟨Nat.clog 2 k,by omega⟩
  rcases h with h|⟨s,hs,hi,ha,i,t,ht,u,hx,hy⟩
  · exact ⟨(c,.inl (false,0,0)),.inl h⟩
  rcases hs with ⟨z,hz,hl,hv,rfl,_⟩|⟨xs,rfl,hc,a,ha',hs⟩
  · obtain ⟨e,he,hd⟩ := dyadic hz
    change Fin (Nat.clog 2 k+1) at i
    refine ⟨(c,.inl (z.b,⟨e,by omega⟩,⟨i.val,by omega⟩)),Or.inr ⟨rfl,?_⟩⟩
    exact ⟨z,hz,hl,hv,rfl,hd,i,rfl,hi,ha,t,ht,u,hx,hy⟩
  · have hab : a < (Nat.clog 2 M+2)*Nat.clog 2 d :=
      ha'.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right hq _))
    refine ⟨(c,.inr (⟨a,hab⟩,i)),Or.inr ⟨rfl,?_⟩⟩
    exact ⟨xs,hc,ha',hs,hi,ha,t,ht,u,hx,hy⟩

def Column (D w m : ℕ) (x y : FullFamily M d X) :=
  ∀ k, Tick D w m (x k) (y k)

theorem grouped {x y : FullFamily M d X} (h : Column D w m x y) :
    ∃ z : ℕ → FullFamily M d X, z 0 = x ∧ z (Fintype.card (Band M d)) = y ∧
      ∀ j : Fin (Fintype.card (Band M d)), ∀ k,
        Slot D w m ((enumerate M d).symm j) (z j.val k) (z (j.val+1) k) := by
  choose b hb using fun k : Positive M => classify (M:=M) (D:=D)
    (Nat.le_of_lt_succ k.val.isLt) (h k)
  let e := enumerate M d
  let z : ℕ → FullFamily M d X := fun i k => if (e (b k)).val < i then y k else x k
  refine ⟨z,by funext k; simp [z],?_,?_⟩
  · funext k
    exact if_pos (e (b k)).isLt
  intro j k
  rcases lt_trichotomy (e (b k)).val j.val with hk|hk|hk
  · exact Or.inl ((if_pos hk).trans (if_pos (hk.trans (Nat.lt_succ_self _))).symm)
  · have hq : e (b k) = j := Fin.ext hk
    change Slot D w m (e.symm j) _ _
    rw [← hq,Equiv.symm_apply_apply]
    simp only [z,lt_self_iff_false,if_false,Nat.lt_succ_self,if_true]
    exact hb k
  · exact Or.inl ((if_neg (not_lt.mpr hk.le)).trans
      (if_neg (not_lt.mpr (Nat.succ_le_of_lt hk))).symm)

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open QueryPhysical
open InteractionLayerShare (FullFamily Positive stacked layerFee)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

def Bus (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ b : Band M d, ∀ x y : FullFamily M d X, (∀ k, Slot D w m b (x k) (y k)) →
    InteractionLayerPrice.Plan p M d D g (stacked hd x) (stacked hd y)

theorem columns_norm (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    ∀ k i, ‖y k i‖ = ‖x k i‖ := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact fun _ _ => rfl
  | succ n ih =>
    obtain ⟨z,hz,hl⟩ := h
    exact fun k i => (ih hl k i).trans (tick_norm (hz k) i)

def Line (D w m n : ℕ) (ε : ℝ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Row D w m n ε (x k) (y k)

theorem panel_column (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd) (h : Column D w m x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      ((Fintype.card (Band M d))*layerFee M g) ((Fintype.card (Band M d))*capBill M) 0 := by
  obtain ⟨z,hx,hy,hz⟩ := grouped h
  have aux (j : ℕ) (hj : j ≤ Fintype.card (Band M d)) :
      InteractionLayerShare.Path p D M d X (stacked hd (z 0)) (stacked hd (z j))
        (j*layerFee M g) (j*capBill M) 0 := by
    induction j with
    | zero =>
      rw [zero_mul,zero_mul]
      exact .same _
    | succ j ih =>
      have hs := hr _ _ _ (hz ⟨j,hj⟩)
      rw [Nat.succ_mul,Nat.succ_mul]
      simpa only [add_zero,layerFee] using (ih (by omega)).trans (InteractionLayerShare.Path.layout hm hs)
  rw [← hx,← hy]
  exact aux _ le_rfl

theorem columns_depth (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) 0 := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul]
    exact .same _
  | succ n ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (panel_column hd hm hr hz).trans (ih hl)
    rw [Nat.succ_mul n,Nat.succ_mul n,add_comm (n*_),add_comm (n*_)]
    simpa only [zero_add,layerFee] using e

theorem line_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) ε := by
  unfold Line Row at h
  choose z ht hz hn using h
  have ha : InteractionLayerLedger.Path (Column D w m) n x z :=
    InteractionLayerLedger.Path.together (R:=fun _ => Tick D w m) ht
  have hnorm := columns_norm ha
  have hε := InteractionLayerShare.Path.relative (p:=p) (D:=D) hd (x:=z) (y:=y) he
    (fun k i => (hn k i).trans_le (hnorm k i).symm.le)
    (fun k i => by rw [hnorm k i]; exact hz k i)
  simpa only [add_zero,zero_add] using (columns_depth _ hm hr ha).trans hε

theorem table_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*((Fintype.card (Band M d))*layerFee M g))) (b*(n*((Fintype.card (Band M d))*capBill M))) (b*ε) := by
  induction b generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul,Nat.cast_zero,zero_mul]
    exact .same _
  | succ b ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (line_depth hd hm he hr hz).trans (ih hl)
    rw [Nat.succ_mul b,Nat.succ_mul b,Nat.cast_succ,add_mul (b:ℝ),one_mul,
      add_comm (b*_),add_comm (b*_),add_comm ((b:ℝ)*_)]
    exact e

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open InteractionLayerShare (collect live weight initial finalAmp gateCost)
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def BandRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  Bus (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem shared_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by
  intro h hh v a hv hx
  have hs := align hA hL hb.letters hb.scale hMD hw hM hD hh v hv
  have he : 0 ≤ err L A := by unfold err; positivity
  have hp := table_depth (n:=cycles L r A) (b:=L^6) (x:=v) (y:=evolveAll h v)
    hd hb.sites he hr hs
  have hpay := hp.paid hb a hx
  have hbnd := band_price hL hM ((Nat.cast_le.mpr hb.scale).trans hD)
  have hg' := wide_price hL hM ht hG hg hbnd
  have ht' := wide_precision hL hM ((Nat.cast_le.mpr hb.scale).trans hD)
    (hb.letters.trans_le hb.scale) hbnd hδ
  exact hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl ht'

theorem shared {n p : ℕ} (hd : 2 ≤ d) (hA : 0 ≤ A)
    (hL : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g (A+4) (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*priceBound M L r t (A+4))
      ((program n p (-1)).length*priceBound M L r t (A+4)) (peak M D G)
      ((program n p (-1)).length*Real.exp (-(A+4)*L)) :=
  script hd (shared_forward hd (by linarith : 0 ≤ A+4) hL hM hMD hw hD hb hδ ht hG hg hr) hh hl

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Width Keys
section

/-! The static pair of tests recovers the actual scan key, including
the distinct singleton keys for sites outside the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerAddress
open Finset BitCircuit RoutingCircuit PrefixCoordinates QueryCapacity
open InteractionLayerEvolve (rotationKey)
open InteractionLayerLedger.Comb (Dyadic)
open InteractionLayerShare (Clock expandArm)
variable {M t n q : ℕ} (e : Fin (2*M) ≃ Sites M)

def witness (s : Fin (2*M)) (f : Fin q → Prop) : Fin q ⊕ Fin (2*M) :=
  if h : ∃ l, f l then .inl h.choose else .inr s

theorem owner_eq (P Q : Fin q → Finset (Sites M)) (s : Fin (2*M)) :
    InteractionLayerEvolve.owner e P Q s = witness s (fun j => e s ∈ P j ∪ Q j) := by
  by_cases h : ∃ l, e s ∈ P l ∪ Q l
  · simp only [InteractionLayerEvolve.owner,witness,dif_pos h]
  · simp only [InteractionLayerEvolve.owner,witness,dif_neg h]

theorem keys_agree {P Q U V : Fin q → Finset (Sites M)} (s : Fin (2*M))
    (h : ∀ j, (e s ∈ P j ↔ e s ∈ U j) ∧ (e s ∈ Q j ↔ e s ∈ V j)) :
    rotationKey e P Q s = rotationKey e U V s := by
  have hp : (fun j => e s ∈ P j ∪ Q j) = (fun j => e s ∈ U j ∪ V j) := by
    funext j
    simp only [mem_union,(h j).1,(h j).2]
  have hq : (∃ j, e s ∈ Q j) ↔ ∃ j, e s ∈ V j := exists_congr fun j => (h j).2
  unfold rotationKey
  have he : InteractionLayerEvolve.owner e P Q s = InteractionLayerEvolve.owner e U V s := by
    rw [owner_eq,owner_eq,hp]
  simp only [he,hq]

def blankArm (M q : ℕ) (_ : Fin q) : Finset (Sites M) := ∅

def readKeys (t : ℕ) (b : Bool) (i : Fin (n+1)) (enabled : Bool) (k : Clock M) :=
  chooseKeys (fun s => cutoff t (e s))
    (rotationKey e (staticMask M t b i false) (staticMask M t b i true))
    (rotationKey e (blankArm M (2^n)) (blankArm M (2^n))) enabled k

theorem read_disabled (t : ℕ) (b : Bool) (i : Fin (n+1)) (k : Clock M) :
    readKeys e t b i false k = rotationKey e (blankArm M (2^n)) (blankArm M (2^n)) := by
  funext s
  simp [readKeys,chooseKeys]

theorem read_enabled (k : Clock M) {r : Row (Sites k.val)}
    (h : Dyadic r t) (hl : r.n ≤ 2^n) (i : Fin (n+1)) :
    readKeys e t r.b i true k =
      rotationKey e (expandArm k (left hl r.A r.B i)) (expandArm k (right hl r.A r.B i)) := by
  funext s
  have hp (j : Fin (2^n)) := lifted (t:=t) k r.b false i j (left hl r.A r.B i)
    (fun a => (local_masks h hl i j a).1) (e s)
  have hq (j : Fin (2^n)) := lifted (t:=t) k r.b true i j (right hl r.A r.B i)
    (fun a => (local_masks h hl i j a).2) (e s)
  simp only [readKeys,chooseKeys,if_true]
  split
  · rename_i ha
    apply keys_agree
    intro j
    exact ⟨((hp j).trans (and_iff_right ha)).symm,((hq j).trans (and_iff_right ha)).symm⟩
  · rename_i ha
    apply keys_agree
    intro j
    simp [blankArm,hp,hq,ha]

theorem read_cost {X A : Type} [Encoding A] {x : X → A} {k : X → Clock M} {en : X → Bool}
    (hk : From x k 0) (ha : From x en 0) (t : ℕ) (b : Bool) (i : Fin (n+1)) :
    From x (fun a => readKeys e t b i (en a) (k a))
      (keyFee M (2*M) (width (Fin (2^n+2*M)))) :=
  keys_from hk ha _ _ _

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Panel Step
section

/-! Reading the pair of children of any node in a pairing round.
An odd last node is promoted unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open PrefixCoordinates (Sites)
open TwistTree
open InteractionLayerLedger.Comb (Chunks has)
open InteractionLayerShare (Clock grow addSites ordering)
variable {k e M i : ℕ} {b : Bool} {xs : List (Site (Sites k))}

def combine {S : Type} (b : Bool) : Option (Site S) → Option (Site S) → Option (Site S)
  | none, _ => none
  | some u, none => some u
  | some u, some v => some (joinSide b u v)

theorem pair_at {S : Type} (b : Bool) (ys : List (Site S)) (i : ℕ) :
    (pairSites b ys)[i]? = combine b ys[2*i]? ys[2*i+1]? := by
  induction ys using List.twoStepInduction generalizing i with
  | nil => simp [pairSites,combine]
  | singleton x =>
    cases i with
    | zero => rfl
    | succ i => simp [pairSites,Nat.mul_succ,combine]
  | cons_cons u v ys ih _ =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [pairSites,List.getElem?_cons_succ,ih,Nat.mul_succ]
      simp only [List.getElem?_cons_succ]

def Cell (b : Bool) (e i : ℕ) (s : Site (Sites k)) :=
  ∀ x : Sites k, x ∈ s.support ↔ x.1 = b ∧ x.2.val / 2^e = i

theorem cell (hc : Chunks b xs e) {s : Site (Sites k)} (h : xs[i]? = some s) :
    Cell b e i s := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  intro a
  rw [← hc.2]
  exact ⟨fun ha => ⟨hi,ha⟩,fun ⟨_,ha⟩ => ha⟩

theorem get_cell (hc : Chunks b xs e) (hi : i*2^e < k) :
    ∃ s, xs[i]? = some s ∧ Cell b e i s := by
  have h : i < xs.length := (hc.1 i).mpr hi
  have ht : xs[i]? = some xs[i] := List.getElem?_eq_getElem h
  exact ⟨xs[i],ht,cell hc ht⟩

theorem no_cell (hc : Chunks b xs e) (hi : k ≤ i*2^e) :
    xs[i]? = none :=
  List.getElem?_eq_none (not_lt.mp fun h => hi.not_gt ((hc.1 i).mp h))

theorem position (s : Sites M) :
    ((ordering M).symm s).val = if s.1 then M + s.2.val else s.2.val := by
  rcases s with ⟨b,j⟩
  cases b <;> rfl

theorem widen_cell {m : Clock M} {s : Site (Sites m.val)}
    (h : Cell b e i s) (a : Sites M) :
    a ∈ addSites m s.support ↔ a.2.val < m.val ∧ a.1 = b ∧ a.2.val / 2^e = i := by
  rw [addSites,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.2.isLt,(h x).mp hx⟩
  · rintro ⟨ha,hb,hi⟩
    exact ⟨(a.1,⟨a.2.val,ha⟩),(h _).mpr ⟨hb,hi⟩,rfl⟩

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Share Rotate
section

/-! All short rotations share the full physical bank. Both masks are
extended by zero. Only the two arms of a live rectangle need a width
bound, even partway through the sweep. An idle branch may be in an
arbitrary state. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open QueryCapacity (zone Pulse requests)
open InteractionLayerEvolve (rects run_zone zoneSpace)
open QueryNarrow (localWord descendant)
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full)
open InteractionLayerRoute (rotating total)
open PrefixCoordinates (Sites)
variable {M d D w n q : ℕ} {X : Type} {k : Clock M}
  {P Q : Fin q → Finset (Sites k.val)} {b : Bool}

def Eligible (w k d q : ℕ) (b : Bool) (v : Full k d) :=
  q = 0 ∨ ∃ u : QueryFlow.Sector (zoneSpace (source k) (zone k b) d w),
    QueryFlow.embed (source k) _ u = v

theorem guard_short (hd : 1 ≤ d) (h : Pulse (rects P Q d))
    (he : ∀ l, P l ∪ Q l ⊆ zone k.val b)
    (D t : ℝ) (U : Finset (Fin q)) {v : Full k.val d} (hv : Eligible w k.val d q b v) :
    guarded w (ordering M) (expandArm k P) (expandArm k Q)
      (InteractionLayerEvolve.run Prod.fst (rects (expandArm k P) (expandArm k Q) d)
        D t U (inflate hd k v)) := by
  rw [← grow_run (k:=k) hd h he]
  intro i
  rcases hv with hz|⟨u,rfl⟩
  · have := i.isLt
    omega
  obtain ⟨a,ha⟩ := run_zone (e:=source k.val) h he D t U u
  rw [ha,QueryFlow.embed_eq]
  have hv : QueryFlow.physical (source k.val) (QueryFlow.coord _ a) ∈
      localWord (source k.val) (zone k.val b) d w := ⟨_,(QueryFlow.coord_mem a).1,rfl⟩
  exact ⟨grow_local hd k _ (descendant (fun _ hs => he i (Finset.mem_union_left _ hs)) hv),
    grow_local hd k _ (descendant (fun _ hs => he i (Finset.mem_union_right _ hs)) hv)⟩

structure Rotation (k d : ℕ) where
  q : ℕ
  side : Bool
  P : Fin q → Finset (Sites k)
  Q : Fin q → Finset (Sites k)
  t : ℝ
  ht : |t| ≤ 1
  pulse : Pulse (rects P Q d)
  zone : ∀ i, P i ∪ Q i ⊆ QueryCapacity.zone k side

abbrev Roster (M d : ℕ) := ∀ k : Positive M, Rotation k.val.val d

def rotate (D : ℕ) (r : Roster M d) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => total (r k).P (r k).Q d D (r k).t (x k i)

def Allowed (w : ℕ) (r : Roster M d) (x : FullFamily M d X) :=
  ∀ k i, Eligible w k.val.val d (r k).q (r k).side (x k i)

def rotFrame (p : ℕ) (hd : 1 ≤ d) (r : Roster M d)
    (tag : X × Positive M → Bits n) (x : FullFamily M d X) (z : X × Positive M) :=
  rotating p (r z.2).t (ordering M) (expandArm z.2.val (r z.2).P) (expandArm z.2.val (r z.2).Q)
    ⟨0,hd⟩ (tag z) (inflate hd z.2.val (x z.2 z.1))

theorem short_rotations (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D)
    (hw : w ≤ D) (r : Roster M d) (tag : X × Positive M → Bits n)
    {x : FullFamily M d X} (hx : Allowed w r x) :
    Schedule p D (requests M {d}) (rotFrame p hd r tag x) (rotFrame p hd r tag (rotate D r x)) := by
  let e := fun _ : X × Positive M => ordering M
  let P := fun z : X × Positive M => expandArm z.2.val (r z.2).P
  let Q := fun z : X × Positive M => expandArm z.2.val (r z.2).Q
  let v := fun z : X × Positive M => inflate hd z.2.val (x z.2 z.1)
  have hr := rotations p e ⟨0,hd⟩ (fun z => (r z.2).t) (fun z => (r z.2).ht) hD
    (q:=fun z => (r z.2).q) (w:=fun _ => w) (c:=fun z => (r z.2).side) (P:=P) (Q:=Q)
    (fun z => grow_pulse (k:=z.2.val) (r z.2).pulse)
    (fun z => grow_zone (k:=z.2.val) (r z.2).zone)
    (fun _ => hw) tag v
    (fun z U => guard_short (k:=z.2.val) hd (r z.2).pulse (r z.2).zone D (r z.2).t U (hx z.2 z.1))
  have ht : rotFrame p hd r tag (rotate D r x) =
      fun z => rotating p (r z.2).t (ordering M) (P z) (Q z) ⟨0,hd⟩ (tag z)
        (total (P z) (Q z) d D (r z.2).t (v z)) := by
    funext z
    exact congrArg (rotating p (r z.2).t (ordering M) (P z) (Q z) ⟨0,hd⟩ (tag z))
      (grow_run (k:=z.2.val) hd (r z.2).pulse (r z.2).zone D (r z.2).t Finset.univ (x z.2 z.1))
  rw [ht]
  exact hr

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Panel Lookup
section

/-! Piecewise constant rows of a shared panel. The threshold lists may
have arbitrary order and repetitions. Only the intervals meeting the
required branch predicate constrain the chosen constants. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open RoutingCircuit BitCircuit
open InteractionLayerShare (Positive Clock fetch fetchFee)
open InteractionLayerAddress (bounded boundary)
open RectSlide (compareBill lt_cost)
variable {M n : ℕ} {B : Type} [Encoding B]

def cost (M n b : ℕ) := 2*M*(2+n*(compareBill M+2+b*3))

def flagCost (M n b : ℕ) :=
  fetchFee M (width Bool)+(cost M n b+cost M n b)+2*M*b*3

omit [Encoding B] in
theorem stationary (hM : 0 < M) (f : Positive M → B) (P : Positive M → Prop)
    (h : ∀ k l, P k → P l → f k = f l) : ∃ b, ∀ k, P k → b = f k := by
  by_cases hv : ∃ k, P k
  · obtain ⟨k,hk⟩ := hv
    exact ⟨f k,fun l hl => h k l hk hl⟩
  · exact ⟨f ⟨⟨1,by omega⟩,Nat.zero_lt_one⟩,fun k hk => (hv ⟨k,hk⟩).elim⟩

theorem sorted (hM : 0 < M) (ts : List ℕ) (f : Positive M → B) (P : Positive M → Prop)
    (ho : ts.Pairwise (· ≥ ·))
    (hf : ∀ k l, P k → P l → (∀ t ∈ ts, t < k.val.val ↔ t < l.val.val) → f k = f l) :
    ∃ g : Positive M → B, From (fun k : Positive M => k.val) g (2+ts.length*(compareBill M+2+width B*3)) ∧
      ∀ k, P k → g k = f k := by
  let x := fun k : Positive M => k.val
  induction ts generalizing P with
  | nil =>
    obtain ⟨b,hb⟩ := stationary hM f P (fun k l hk hl => hf k l hk hl (by simp))
    rw [List.length_nil,zero_mul,add_zero]
    exact ⟨_,LabelRankBits.const x b,hb⟩
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp ho
    have hhi (k l : Positive M) (hk : P k ∧ t < k.val.val) (hl : P l ∧ t < l.val.val) :
        f k = f l := by
      apply hf k l hk.1 hl.1
      intro v hv
      have hv' : v ≤ t := (List.mem_cons.mp hv).elim (fun e => le_of_eq e) (ht v)
      exact iff_of_true (hv'.trans_lt hk.2) (hv'.trans_lt hl.2)
    obtain ⟨b,hb⟩ := stationary hM f (fun k => P k ∧ t < k.val.val) hhi
    have hlo (k l : Positive M) (hk : P k ∧ ¬ t < k.val.val) (hl : P l ∧ ¬ t < l.val.val)
        (same : ∀ v ∈ ts, v < k.val.val ↔ v < l.val.val) : f k = f l := by
      apply hf k l hk.1 hl.1
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact iff_of_false hk.2 hl.2
      · exact same v h
    obtain ⟨g,hg,he⟩ := ih (fun k => P k ∧ ¬ t < k.val.val) hs hlo
    have c := lt_cost (From.self x) (bounded M t)
    have cap := (c.pair ((LabelRankBits.const x b).pair hg)).map (RoutingCircuit.select B)
    refine ⟨_,cap.weaken (by rw [List.length_cons,Nat.succ_mul]; omega),?_⟩
    intro k hk
    change (if decide (bounded M t < k.val) then b else g k) = f k
    simp only [decide_eq_true_eq,boundary]
    split
    · exact hb k ⟨hk,by assumption⟩
    · exact he k ⟨hk,by assumption⟩

theorem lookup_on (hM : 0 < M) (ts : Fin (2*M) → List ℕ)
    (f : Positive M → Fin (2*M) → B) (P : Positive M → Prop)
    (hn : ∀ i, (ts i).length ≤ n)
    (hf : ∀ i (k l : Positive M), P k → P l → (∀ t ∈ ts i, t < k.val.val ↔ t < l.val.val) → f k i = f l i) :
    ∃ g : Positive M → Fin (2*M) → B, From (fun k : Positive M => k.val) g (cost M n (width B)) ∧
      ∀ k, P k → g k = f k := by
  have piece (i : Fin (2*M)) :
      ∃ g : Positive M → B, From (fun k : Positive M => k.val) g (2+n*(compareBill M+2+width B*3)) ∧
        ∀ k, P k → g k = f k i := by
    let s := (ts i).toFinset
    have ht : (s.sort (· ≥ ·)).length ≤ n := by
      rw [Finset.length_sort]
      exact (List.toFinset_card_le (ts i)).trans (hn i)
    obtain ⟨g,hg,he⟩ := sorted hM (s.sort (· ≥ ·)) (fun k => f k i) P
      (s.pairwise_sort _) (fun k l hk hl e => hf i k l hk hl fun t h =>
        e t (by simpa only [Finset.mem_sort,s,List.mem_toFinset] using h))
    exact ⟨g,hg.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _),he⟩
  choose g hg he using piece
  exact ⟨fun k i => g i k, From.tab hg, fun k hk => funext fun i => he i k hk⟩

theorem lookup (hM : 0 < M) (ts : Fin (2*M) → List ℕ)
    (f : Positive M → Fin (2*M) → B) (hn : ∀ i, (ts i).length ≤ n)
    (hf : ∀ i (k l : Positive M), (∀ t ∈ ts i, t < k.val.val ↔ t < l.val.val) → f k i = f l i) :
    From (fun k : Positive M => k.val) f (cost M n (width B)) := by
  obtain ⟨g,hg,he⟩ := lookup_on hM ts f (fun _ => True) hn (fun i k l _ _ => hf i k l)
  exact SparseLookup.from_eq hg (fun k => he k trivial)

theorem lookup_flag (hM : 0 < M) (ts : Fin (2*M) → List ℕ)
    (f : Positive M → Fin (2*M) → B) (en : Positive M → Bool)
    (hn : ∀ i, (ts i).length ≤ n)
    (hf : ∀ i (k l : Positive M), en k = en l →
      (∀ t ∈ ts i, t < k.val.val ↔ t < l.val.val) → f k i = f l i) :
    From (fun k : Positive M => k.val) f (flagCost M n (width B)) := by
  let e := fun k : Clock M => if h : 0 < k.val then en ⟨k,h⟩ else false
  have he : From (fun k : Positive M => k.val) en (fetchFee M (width Bool)) := by
    apply SparseLookup.from_eq ((fetch e).restrict (fun k : Positive M => k.val))
    intro k
    exact dif_pos k.property
  have branch (b : Bool) := lookup_on hM ts f (fun k => en k = b) hn
    (fun i k l hk hl => hf i k l (hk.trans hl.symm))
  obtain ⟨a,ha,ea⟩ := branch true
  obtain ⟨b,hb,eb⟩ := branch false
  have h := (he.pair (ha.pair hb)).map (RoutingCircuit.select (Fin (2*M) → B))
  rw [width_function,Fintype.card_fin] at h
  apply SparseLookup.from_eq h
  intro k
  change (if en k then a k else b k) = f k
  cases hk : en k
  · exact eb k hk
  · exact ea k hk

open QueryPulseThreshold (threshold base digits)

theorem flag_bound {b H : ℕ} (hM : 0 < M) (h : 16 ≤ H)
    (hk : Nat.clog 2 (M+1) ≤ H) (hn : n ≤ 4*H) (hb : b ≤ 2*H) :
    flagCost M n b ≤ 220*(M*H^2) := by
  have ht : H ≤ H^2 := Nat.le_self_pow (by decide) _
  have hf : fetchFee M (width Bool) ≤ 6*(M*H^2) := by
    have hx := Nat.mul_le_mul_left M
      (show 0+2+(4*Nat.clog 2 (M+1)+5)+2+1*3 ≤ 5*H^2 by omega)
    rw [show M*(5*H^2) = 5*(M*H^2) by ring] at hx
    have hu := Nat.le_mul_of_pos_left (H^2) hM
    change 2+M*(0+2+(4*Nat.clog 2 (M+1)+5)+2+1*3) ≤ _
    omega
  have hc : cost M n b ≤ 100*(M*H^2) := by
    have hw : n*(compareBill M+2+b*3) ≤ 48*H^2 :=
      (Nat.mul_le_mul hn (show compareBill M+2+b*3 ≤ 12*H by unfold compareBill; omega)).trans_eq
        (by ring)
    unfold cost
    exact (Nat.mul_le_mul_left (2*M) (by omega : 2+n*(compareBill M+2+b*3) ≤ 50*H^2)).trans_eq
      (by ring)
  have hu : 2*M*b*3 ≤ 12*(M*H^2) :=
    (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left (2*M) (by omega : b ≤ 2*H^2))).trans_eq
      (by ring)
  unfold flagCost
  omega

theorem flag_power {A : ℝ} {L t r : ℕ} (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hn : n ≤ 4*L^t) :
    flagCost M n (width (Fin (2*M+1) × Bool × Bool × Bool)) ≤ M*L^(4*t+27) := by
  have hl := (base hL).1
  have he : L^2 ≤ L^t := Nat.pow_le_pow_right (by omega) ht
  have hh : 16 ≤ L^t := (show 16 ≤ L^2 from Nat.pow_le_pow_left hl 2).trans he
  have hs := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).2.trans he
  have hk := (Nat.clog_mono_right 2 (show M+1 ≤ 2*(2*M) by omega)).trans hs
  have hb := (Nat.clog_mono_right 2 (show 2*M+1 ≤ 2*(2*M) by omega)).trans hs
  have hw : width (Fin (2*M+1) × Bool × Bool × Bool) ≤ 2*L^t := by
    change Nat.clog 2 (2*M+1)+(1+(1+1)) ≤ _
    omega
  calc
    _ ≤ 220*(M*(L^t)^2) := flag_bound hM hh hk hn hw
    _ ≤ L^4*(M*(L^t)^2) := Nat.mul_le_mul_right _
      ((by decide : 220 ≤ 4^4).trans (Nat.pow_le_pow_left hl _))
    _ = M*L^(t*2+4) := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Share Entry
section

/-! Transition from the two clocked words to the common site order
used by the rotation table. A single lookup supplies any branch data
of the specified bit length, including the signed physical clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model RoutingCircuit BitCircuit InteractionLayerLength
open RectRegisters (A)
open PrefixCoordinates (Sites β)
open AlphabetMask (Pair)
open NandCompiler (ket join)
open InteractionLayerEvolve (lane)
open QuerySegmentsLayer (Full)
open Tableaux (Word)
variable {M d n : ℕ} {X B : Type} [Encoding B]

def widened (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :=
  combined hd k u ∘ (lane M).symm

theorem widen_lane (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    widened hd k u ∘ lane M = combined hd k u := by
  funext i
  simp [widened]

theorem widen_injective (hd : 1 ≤ d) (k : Clock M) : Function.Injective (widened hd k) := by
  intro u v he
  apply combined_inj hd k
  rw [← widen_lane,he,widen_lane]

theorem inflated_sum {E : Type} [AddCommMonoid E] [Module ℂ E]
    (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d) (f : (Sites M → Fin d) → E) :
    ∑ u, v ((β k.val d).symm u) • f (widened hd k u) = ∑ i, inflate hd k v i • f i := by
  refine Fintype.sum_of_injective (widened hd k) (widen_injective hd k) _ _ ?_ ?_
  · intro i hi
    have hp : ¬ (frame hd k).Padded (i ∘ lane M) := by
      intro h
      refine hi ⟨β k.val d ((frame hd k).restore (i ∘ lane M)),?_⟩
      unfold widened
      rw [combined_restore hd k _ h,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    simp only [inflate,WithLp.ofLp_toLp,InteractionLayerEvolve.Chart.slice_apply,if_neg hp,zero_smul]
  · intro u
    simp only [inflate,WithLp.ofLp_toLp,InteractionLayerEvolve.Chart.slice_apply,widen_lane,
      if_pos (combined_padded hd k u),restore_combined]

def entry (hd : 1 ≤ d) (f : Clock M → B) (r : Block M d) :=
  ((r.1,f r.1),widened hd r.1 r.2 ∘ ordering M)

theorem order_bits (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    widened hd k u ∘ ordering M = combined hd k u ∘ finCongr (two_mul M) := by
  funext i
  simp [widened,ordering]

def loadFee (M d n : ℕ) :=
  192*(fetchFee M n+0)+3*((A M d+A M d) +
    ((SmallCycleControl.bits M+n)+width (Word (2*M) d)))

theorem entry_bits (hd : 1 ≤ d) (f : Clock M → B) :
    Reach (fun r : Block M d => ket (code (port hd r.1 r.2)))
      (fun r => ket (code (entry hd f r))) (loadFee M d (width B)) := by
  let x := fun r : Block M d => port hd r.1 r.2
  have h := From.self x
  have u : From x (fun r => combined hd r.1 r.2) 0 :=
    SparseLookup.wires h.fst.snd h.snd.snd
  have hl : From x (fun r => widened hd r.1 r.2 ∘ ordering M) 0 := by
    apply From.wires
    intro i
    simp only [order_bits]
    exact u.get (finCongr (two_mul M) i)
  have hc := h.fst.fst.trans ((fetch f).restrict (fun r : Block M d => r.1))
  have he : From x (entry hd f) (fetchFee M (width B)) := by
    simpa only [zero_add,add_zero] using! (h.fst.fst.pair hc).pair hl
  have b := From.self (entry (M:=M) hd f)
  have v : From (entry hd f) (fun r : Block M d => combined hd r.1 r.2) 0 := by
    apply From.wires
    intro i
    have hu := b.snd.get ((finCongr (two_mul M)).symm i)
    simpa only [entry,order_bits,Function.comp_apply,Equiv.apply_symm_apply] using! hu
  have l : From (entry hd f) (fun r : Block M d => (pad hd r.1 r.2.1).2) 0 := by
    apply From.wires
    intro i
    simpa only [combined,Fin.append_left] using! v.get (Fin.castAdd M i)
  have r : From (entry hd f) (fun r : Block M d => (pad hd r.1 r.2.2).2) 0 := by
    apply From.wires
    intro i
    simpa only [combined,Fin.append_right] using! v.get (Fin.natAdd M i)
  have rev : From (entry hd f) x 0 := (b.fst.fst.pair l).pair (b.fst.fst.pair r)
  exact Reach.of_from he rev

def ordered (hd : 1 ≤ d) (f : Clock M → B) (x : FullFamily M d X) (z : X × Positive M) :=
  InteractionLayerRoute.line (ordering M) (code (z.2.val,f z.2.val)) (inflate hd z.2.val (x z.2 z.1))

theorem enter (hd : 1 ≤ d) (f : Clock M → B) (x : FullFamily M d X) :
    Reach (stacked hd x) (ordered hd f x) (loadFee M d (width B)) := by
  obtain ⟨N,hx,hy,h₁,h₂,u,hu,he⟩ := entry_bits hd f
  refine ⟨N,hx,hy,h₁,h₂,u,hu,?_⟩
  intro z
  have hket (i : Sites M → Fin d) :
      ket (join (code (z.2.val,f z.2.val)) (code (i ∘ ordering M))) =
        ket (code ((z.2.val,f z.2.val),i ∘ ordering M)) :=
    congrArg ket (GridFlagAux.code_pair (z.2.val,f z.2.val) (i ∘ ordering M)).symm
  rw [ordered,InteractionLayerRoute.line]
  simp only [hket]
  rw [← inflated_sum hd z.2.val (x z.2 z.1)
    (fun i => ket (code ((z.2.val,f z.2.val),i ∘ ordering M))),stacked,fullBox]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (he ⟨z.2.val,i⟩)

end FourierSchur.InteractionLayerShare

end
end
