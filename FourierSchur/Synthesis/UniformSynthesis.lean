import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.SchurTransform.Padding
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Hecke.InitialState
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import FourierSchur.Encodings.RectCorner
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.RowOperations.LastRow
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.CircuitPrimitives.CFourBlocks
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.CircuitPrimitives.CountPhase

-- Query Cut Level
section

/-! # Lemma 6.1. The ordered balanced tree agrees with integer bisection -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace FourierSchur.QueryCutLevel
open Finset TwistSites QueryKey
variable {S : Type*} [DecidableEq S] {d k m : ℕ} {I J : Finset (Fin d)}

def step (x : ℕ) (p : ℕ × ℕ) :=
  if x < (p.1+p.2)/2 then (p.1,(p.1+p.2)/2) else ((p.1+p.2)/2,p.2)

theorem locate_step (x n lo hi : ℕ) :
    locate x (n+1) lo hi = step x (locate x n lo hi) := by
  induction n generalizing lo hi with
  | zero =>
    by_cases hx : x < (lo+hi)/2 <;> simp [locate,step,hx]
  | succ n ih =>
    conv_lhs => rw [locate]
    conv_rhs => rw [locate]
    split <;> apply ih

theorem window_step (k : ℕ) (j : Fin d) :
    window (k+1) j = step j.val (window k j) := locate_step _ _ _ _

theorem interval_sub (hkm : k ≤ m) (j : Fin d) : interval m j ⊆ interval k j := by
  induction m, hkm using Nat.le_induction with
  | base => exact Subset.refl _
  | succ m _ ih =>
    refine Subset.trans ?_ ih
    intro i hi
    have := window_bound m j
    rw [mem_iff,window_step,step] at hi
    rw [mem_iff]
    split at hi <;> dsimp only at hi <;> omega

def At (k : ℕ) (I : Finset (Fin d)) : Prop :=
  ∃ lo hi, lo ≤ hi ∧ hi ≤ d ∧ I = region d lo hi ∧
    ∀ j ∈ I, window k j = (lo,hi)

theorem At.root (d : ℕ) : At 0 (univ : Finset (Fin d)) := by
  refine ⟨0,d,Nat.zero_le _,le_rfl,?_,fun j _ => rfl⟩
  ext j
  exact iff_of_true (mem_univ _) ((mem_region _ _ _).mpr ⟨Nat.zero_le _,j.isLt⟩)

theorem At.cell (h : At k I) (j : Fin d) (hj : j ∈ I) : I = interval k j := by
  obtain ⟨lo,hi,_,_,he,hw⟩ := h
  rw [interval,hw j hj]
  exact he

theorem At.leaf (h : At k I) (hc : I.card ≤ 1) (hm : k ≤ m)
    (A Z : Finset S) : Local A Z I m [] := by
  refine Local.empty ?_
  intro _ _ j hj
  have h' := card_le_card (interval_sub hm j)
  rw [← h.cell j hj] at h'
  omega

theorem lower_half {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ d) (he : I = region d lo hi)
    (hs : ∀ i ∈ left I J, ∀ j ∈ right I J, i < j)
    (hc : (left I J).card = I.card / 2) :
    left I J = region d lo ((lo+hi)/2) := by
  have hsize : (left I J).card = (region d lo ((lo+hi)/2)).card := by
    rw [hc,he,region_card hhi,region_card (by omega : (lo+hi)/2 ≤ d)]
    omega
  refine eq_of_subset_of_card_le ?_ hsize.ge
  intro i hi'
  by_contra h
  have hiI : i ∈ I := (mem_filter.mp hi').1
  rw [he,mem_region] at hiI
  rw [mem_region] at h
  have hsub : region d lo ((lo+hi)/2) ⊆ left I J := by
    intro j hj
    rw [mem_region] at hj
    have hjI : j ∈ I := by rw [he,mem_region]; omega
    refine mem_filter.mpr ⟨hjI,fun hjJ => ?_⟩
    have hlt := hs i hi' j (mem_filter.mpr ⟨hjI,hjJ⟩)
    omega
  have hEq := eq_of_subset_of_card_le hsub hsize.le
  apply h
  rw [← mem_region,hEq]
  exact hi'

theorem At.split (h : At k I) (hs : ∀ i ∈ left I J, ∀ j ∈ right I J, i < j)
    (hc : (left I J).card = I.card / 2) :
    At (k+1) (left I J) ∧ At (k+1) (right I J) ∧
      ∀ j ∈ I, j ∈ right I J ↔ (window k j).1 + I.card / 2 ≤ j.val := by
  obtain ⟨lo,hi,hlo,hhi,he,hw⟩ := h
  have hl := lower_half hlo hhi he hs hc
  have hr : right I J = region d ((lo+hi)/2) hi := by
    ext j
    rw [mem_region]
    constructor
    · intro hj
      have hnot : j ∉ left I J := fun hm => disjoint_left.mp (disjoint_children I J) hm hj
      have hm : j ∈ I := (mem_filter.mp hj).1
      rw [he,mem_region] at hm
      rw [hl,mem_region] at hnot
      omega
    · intro hj
      have hm : j ∈ I := by rw [he,mem_region]; omega
      refine mem_filter.mpr ⟨hm,?_⟩
      by_contra hn
      have hnot : j ∈ left I J := mem_filter.mpr ⟨hm,hn⟩
      rw [hl,mem_region] at hnot
      omega
  refine ⟨⟨lo,(lo+hi)/2,by omega,by omega,hl,?_⟩,
    ⟨(lo+hi)/2,hi,by omega,hhi,hr,?_⟩,?_⟩
  · intro j hj
    rw [window_step,hw j (mem_filter.mp hj).1]
    rw [hl,mem_region] at hj
    simp [step,hj.2]
  · intro j hj
    rw [window_step,hw j (mem_filter.mp hj).1]
    rw [hr,mem_region] at hj
    simp [step,not_lt.mpr hj.1]
  · intro j hj
    rw [hr,mem_region,hw j hj,he,region_card hhi]
    rw [he,mem_region] at hj
    dsimp only
    omega

theorem At.single {A Z : Finset S} (h : At k I) (ha : A.Nonempty) (hz : Z.Nonempty)
    (hc : 2 ≤ I.card) (hl : (left I J).card = I.card / 2)
    (hr : (right I J).card = (I.card+1)/2)
    (hs : ∀ j ∈ I, j ∈ right I J ↔ (window k j).1 + I.card / 2 ≤ j.val) :
    Local A Z I k [(⟨A,Z,I⟩,right I J)] := by
  have hL : left I (right I J) = left I J := by
    ext j
    simp only [left,right,mem_filter]
    tauto
  constructor
  · intro r hr'
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨hc,h.cell⟩
  · intro r hr'
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨filter_subset _ _,(congrArg Finset.card hL).trans hl,hr⟩
  · intro r hr'
    obtain rfl := List.mem_singleton.mp hr'
    exact hs
  · intro r hr'
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨rfl,ha,hz⟩
  · intro _ _ j hj _
    exact ⟨_,List.mem_singleton_self _,hj⟩

end FourierSchur.QueryCutLevel

/-! # Lemma 6.1. Generating one entire bisection at each depth -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QueryCutLevel
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
open TwoGroupsSibling (Ordered)
open QuerySegmentsWire (weighted phase)
variable {S : Type*} [Fintype S] [DecidableEq S] {a n : ℕ}
  {d : S → Bool} {A Z : Finset S} {I J : Finset (Fin a)} {B : Finset ℕ}
  {X : ℝ → Op (Space S (Fin a))}

/-- The branch mask is allowed to include arbitrary letters outside the
parent interval. Restricting it leaves the differential equation unchanged. -/
theorem restrict_mask (hab : Disjoint A Z) {h : ℝ} {U : Op (Space S (Fin a))}
    (hu : C d A Z I J h U) : C d A Z I (right I J) h U := by
  obtain ⟨hw,f,hf,hd,ht⟩ := hu
  refine ⟨hw,f,hf,?_,?_⟩
  · intro t hpos
    have he : weighted d A Z I (right I J) t = weighted d A Z I J t := by
      unfold weighted
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      simp only [phase,right,mem_filter,hi,hj,true_and]
    rw [QuerySegmentsWire.field d hab,he,← QuerySegmentsWire.field d hab]
    exact hd t hpos
  · have hl : left I (right I J) = left I J := by
      ext j
      simp only [left,right,mem_filter]
      tauto
    have hr : right I (right I J) = right I J := by
      ext j
      simp only [right,mem_filter]
      tauto
    rw [children,hl,hr]
    exact ht

theorem single (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hw : ∀ h, C d A Z I J h (X h)) (hb : I.card ∈ B) (hi : At n I)
    (hc : 2 ≤ I.card) (hl : (left I J).card = I.card / 2)
    (hr : (right I J).card = (I.card+1)/2)
    (hs : ∀ j ∈ I, j ∈ right I J ↔ (QueryKey.window n j).1 + I.card / 2 ≤ j.val) :
    Track (Local A Z I) (Fixed A Z) d (A ∪ Z) I n [B] X := by
  by_cases live : A.Nonempty ∧ Z.Nonempty
  · let r : Rect S (Fin a) := ⟨A,Z,I⟩
    rw [Track]
    refine ⟨[(r,right I J)],fun h => [(r,X h)],fun _ => 1,?_,
      hi.single live.1 live.2 hc hl hr hs,?_,by simp⟩
    · intro h
      refine ⟨.cons ⟨rfl,restrict_mask hab (hw h)⟩ .nil,?_,?_⟩
      · refine ⟨⟨?_,by simp⟩,?_,by simp,?_,?_⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨⟨hab,Subset.refl _,Subset.refl _,J,hw h⟩,hb⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨ha,hz⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨live.1.mono subset_union_left,card_pos.mp (show 0 < I.card by omega)⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨live.1,live.2⟩
      · intro g hg
        obtain rfl := List.mem_singleton.mp hg
        exact ⟨rfl,rfl⟩
    · rw [Track]; exact fun _ => rfl
  · have he : X = fun _ => 1 := by
      funext h
      apply empty_C _ (hw h)
      by_contra! h'
      exact live h'
    rw [he]
    exact idle _ _ _ _ _ _ _ (fun _ _ => Local.empty (fun ha hz => (live ⟨ha,hz⟩).elim))

theorem alphabet {t : TwistTree.Tree I} (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hi : At n I) (ho : Ordered t) (hbal : TwistTree.Balanced t)
    (hu : ∀ h, Product d A Z h t (X h)) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    Track (Local A Z I) (Fixed A Z) d (A ∪ Z) I n bs X := by
  induction t generalizing bs X n with
  | leaf hcard =>
    have he : X = fun _ => 1 := by
      funext h
      have hx := hu h
      rwa [Product] at hx
    rw [he]
    exact idle _ _ _ _ _ _ _ (fun _ hm => hi.leaf hcard hm A Z)
  | @branch I J l r il ir =>
    rw [Ordered] at ho
    rw [TwistTree.Balanced] at hbal
    obtain ⟨hord,hol,hor⟩ := ho
    obtain ⟨hc,hlc,hrc,hbl,hbr⟩ := hbal
    obtain ⟨hil,hir,hs⟩ := hi.split hord hlc
    rw [depth] at hn
    simp only [Product] at hu
    choose R L W hR hL hW he using hu
    cases bs with
    | nil => simp at hn
    | cons b bs =>
      rw [List.length_cons,Nat.succ_le_succ_iff,max_le_iff] at hn
      have hw : I.card ∈ b := hb 0 (by simp) (by simp [widths])
      have hb' (i : ℕ) (hi : i < bs.length) : widths l i ∪ widths r i ⊆ bs[i] := by
        have ht := hb (i+1) (by simpa using hi)
        rw [widths] at ht
        exact ht
      have hr := ir hir hor hbr hR bs hn.2 (fun i hi => subset_union_right.trans (hb' i hi))
      have hl := il hil hol hbl hL bs hn.1 (fun i hi => subset_union_left.trans (hb' i hi))
      have hp : Track (Local A Z I) (Fixed A Z) d (A ∪ Z) I (n+1) bs (fun h => R h * L h) :=
        hr.par hl (fun _ _ _ x y => x.combine y) (.inr (disjoint_children I J).symm)
          (fun _ _ _ _ _ p q => .inr ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩)
          (Subset.refl _) (Subset.refl _) (filter_subset _ _) (filter_subset _ _)
      rw [show X = fun h => R h * L h * W h from funext he]
      exact (single hab ha hz hW hw hi hc hlc hrc hs).seq hp

/-- The index resets to zero each time a new site level begins. -/
theorem schedule [Nonempty (Fin a)] (d : S → Bool) (t : TwistTree.Tree (univ : Finset (Fin a)))
    (ho : Ordered t) (hbal : TwistTree.Balanced t) {s : Site S} (hs : s.Valid) (hArms : Arms d s)
    (n : ℕ) (hn : height s ≤ n) :
    Track (fun i => Level (i % depth t)) (fun _ => True) d s.support univ 0 (plan t n)
      (fun h => eval d h t s) := by
  induction s generalizing n with
  | empty | leaf => exact idle _ _ _ _ _ _ _ (fun _ _ => Level.empty _)
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    rw [Arms] at hArms
    rw [height] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_le_succ_iff,max_le_iff] at hn
      have hcut := (alphabet hd hArms.1 hArms.2 (At.root a) ho hbal
        (fun h => cut_product d h t hd) (agenda t)
        (by simp [agenda]) (by intro i hi; simp [agenda])).erase
      have hpar : Track (fun i => Level (i % depth t)) (fun _ => True) d
          (l.support ∪ r.support) univ 0 (plan t n) (fun h => eval d h t r * eval d h t l) :=
        (ir hr (QueryCut.arms_of_solid hArms.2) n hn.2).par
          (il hl (QueryCut.arms_of_solid hArms.1) n hn.1) (fun _ _ _ x y => x.append y)
          (.inl hd.symm) (fun _ _ _ x y _ _ => .inl (hd.symm.mono x.2.1 y.2.1))
          subset_union_right subset_union_left (Subset.refl _) (Subset.refl _)
      rw [Site.support_node,plan,List.replicate_succ,List.flatten_cons]
      refine (hcut.shift (W := fun i => Level (i % depth t)) (m := 0) ?_).seq (hpar.shift ?_)
      · intro i hi xs hw
        have hh : i < depth t := by simpa only [agenda,List.length_map,List.length_range] using hi
        simpa only [Nat.zero_add,Nat.mod_eq_of_lt hh] using hw.level
      · intro i _ xs hw
        simpa only [agenda,List.length_map,List.length_range,Nat.zero_add,Nat.add_mod_left] using hw

end FourierSchur.QueryCutLevel

/-! # Lemma 6.1. Exact placement of all active alphabet intervals -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FourierSchur.QueryCutLevel
open Finset PrefixCoordinates TwistTree
open QueryCapacity (Rect Wire plan plan_length template zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_at (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (List (Rect (Sites k) (Fin d) × Finset (Fin d)))),
      rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ i (hi : i < rows.length), Level (i % Nat.clog 2 d) rows[i]) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by
  obtain ⟨s,rs,hv,ha,he,ht,hn,hr,hs⟩ := template k (univ : Finset (Fin d))
  have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
  have hx := (schedule Prod.fst (canonical d) (TwoGroupsCoherent.tree d).1
    (TwoGroupsCoherent.tree d).2.1 hv ha (Nat.clog 2 k+2) ht).rows
  rw [hu] at hx
  obtain ⟨rows,hlev,hrows⟩ := hx
  simp only [Nat.zero_add,(TwoGroupsCoherent.tree d).2.2] at hlev
  refine ⟨rs,rows,hn,hr,?_,hlev,?_⟩
  · obtain ⟨zs,hm,hb,_⟩ := hrows 0
    rw [hm.length_eq,← hb.length_eq,plan_length,(TwoGroupsCoherent.tree d).2.2]
  · intro h
    obtain ⟨ls,hl,hm⟩ := hs h
    obtain ⟨zs,hz,hb,hp⟩ := hrows h
    refine ⟨ls,zs,hl,hz,hb,?_⟩
    rw [hp,family,TwoGroupsConclusion.S,(op k d).apply_symm_apply]
    exact hm.correct (canonical d) (comb_valid k)

theorem factor (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (List (Rect (Sites k) (Fin d) × Finset (Fin d)))),
      rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by
  obtain ⟨rs,rows,hr,hb,hlen,hlev,hp⟩ := factor_at k d
  refine ⟨rs,rows,hr,hb,hlen,?_,hp⟩
  intro row hrow
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hrow
  have hd : 0 < Nat.clog 2 d := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at hlen
    omega)
  exact ⟨_,(Nat.mod_lt i hd).le,hlev i hi⟩

variable {S : Type*} [DecidableEq S] [Fintype S] {d n : ℕ} {o : S → Bool} {h : ℝ}
  {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ} {row : Row S d}
  {zs : List (Wire S (Fin d))}

section
open QueryKey
variable {r : Entry S d}

omit [Fintype S] in
theorem Level.offset (hl : Level n row) (hr : r ∈ row) (i : Fin d) (hi : i ∈ r.1.I) :
    (window n i).1 + (i.val - (window n i).1) = i.val ∧
    i.val - (window n i).1 < r.1.I.card ∧
    (i ∈ r.2 ↔ r.1.I.card / 2 ≤ i.val - (window n i).1) := by
  have hb := window_bound n i
  rw [hl.split r hr i hi,(hl.cells r hr).2 i hi,interval_card]
  omega

omit [Fintype S] in
/-- Each child prepared at the following depth has the same boundaries
as the half specified by the current cut. -/
theorem Level.child (hl : Level n row) (hr : r ∈ row) (i : Fin d) (hi : i ∈ r.1.I) :
    interval (n+1) i = if i ∈ r.2 then r.2 else TwistSites.left r.1.I r.2 := by
  have hcell := (hl.cells r hr).2
  have hsize : r.1.I.card = (window n i).2 - (window n i).1 := by
    rw [hcell i hi,interval_card]
  have hb := window_bound n i
  have hm (j : Fin d) : j ∈ r.2 ↔ (window n i).1 + r.1.I.card / 2 ≤ j.val ∧ j ∈ r.1.I := by
    by_cases hj : j ∈ r.1.I
    · rw [hl.split r hr j hj,window_eq ((hcell j hj).symm.trans (hcell i hi))]
      simp [hj]
    · exact iff_of_false (fun h => hj ((hl.masks r hr).1 h)) (fun h => hj h.2)
  ext j
  have hj : j ∈ r.1.I ↔ (window n i).1 ≤ j.val ∧ j.val < (window n i).2 := by
    rw [hcell i hi,mem_iff]
  rw [mem_iff,window_step,step]
  by_cases hit : i ∈ r.2
  · rw [if_pos hit,hm j,hj]
    rw [hm] at hit
    split <;> dsimp only <;> omega
  · rw [if_neg hit,TwistSites.left,mem_filter,hm j,hj]
    have miss : ¬ (window n i).1 + r.1.I.card / 2 ≤ i.val :=
      fun hx => hit ((hm i).mpr ⟨hx,hi⟩)
    split <;> dsimp only <;> omega

end

theorem matches_fst (hm : List.Forall₂ (Matches o h) row zs) :
    row.map Prod.fst = zs.map Prod.fst := by
  induction hm with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,h.1,ih]

theorem matches_apart (hm : List.Forall₂ (Matches o h) row zs)
    (hb : QueryCut.Batch o h E I sizes zs) :
    row.Pairwise (fun g z => QueryCapacity.Apart g.1 z.1) := by
  have hp : (zs.map Prod.fst).Pairwise QueryCapacity.Apart :=
    List.pairwise_map.mpr hb.base.2
  rw [← matches_fst hm] at hp
  exact List.pairwise_map.mp hp

/-- Even when the same site occurs in many cuts, an active letter of that site
is sent to exactly one slot. The witness is a position, so repeated entries
cannot satisfy this statement. -/
theorem Level.cover_unique (hl : Level n row) (hm : List.Forall₂ (Matches o h) row zs)
    (hb : QueryCut.Batch o h E I sizes zs) (r : Entry S d) (hr : r ∈ row) (s : S)
    (hs : s ∈ r.1.sites) (j : Fin d) (hj : 2 ≤ (QueryKey.interval n j).card) :
    ∃! i : Fin row.length, s ∈ (row.get i).1.sites ∧ j ∈ (row.get i).1.I := by
  obtain ⟨w,hw,hws,hwj⟩ := hl.cover r hr s hs j hj
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
  refine ⟨i,⟨hws,hwj⟩,?_⟩
  intro u hu
  by_contra hne
  have hp := List.pairwise_iff_get.mp (matches_apart hm hb)
  have hsep : QueryCapacity.Apart (row.get u).1 (row.get i).1 :=
    (lt_or_gt_of_ne hne).elim (hp u i) (fun h => QueryCapacity.Apart.symm (hp i u h))
  exact hsep.elim (fun h => disjoint_left.mp h hu.1 hws) (fun h => disjoint_left.mp h hu.2 hwj)

end FourierSchur.QueryCutLevel

end
end

-- Query Key Correct
section

/-! # Lemma 6.1. Exact fibers of the dynamic query keys -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryKey
open Finset QueryCapacity QueryCutLevel
open scoped Classical
variable {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {row : Layer S d} {r t : Item S d}

def cell (k : ℕ) (I : Finset (Fin d)) :=
  if h : I.Nonempty then window k h.choose else (0,0)

def payload (d : ℕ) (a : ℕ × ℕ) : BitVec (bits d) × BitVec (bits d) :=
  (BitVec.ofNat (bits d) a.1,BitVec.ofNat (bits d) a.2)

def key (e : Fin n ≃ S) (k : ℕ) (r : Item S d) : RoutingRecord.Word (keyBits n d) :=
  RectMark.addr (((true,index e r.1.sites),payload d (cell k r.1.I)) : Raw n d)

def idle (d : ℕ) (i : Fin n) : RoutingRecord.Word (keyBits n d) :=
  RectMark.addr (((false,i.castSucc),0,0) : Raw n d)

theorem live_test (k : ℕ) (j : Fin d) :
    ((registers k j).2.1+1).ult (registers k j).2.2 = true ↔
      2 ≤ (interval k j).card := by
  have hx := capacity d
  have hw := window_bound k j
  change (BitVec.ofNat (bits d) (window k j).1 + BitVec.ofNat (bits d) 1).ult
    (BitVec.ofNat (bits d) (window k j).2) = true ↔ _
  rw [interval_card,BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (window k j).1 < 2^bits d by omega),
      Nat.mod_eq_of_lt (show (window k j).2 < 2^bits d by omega),
      Nat.mod_eq_of_lt (show 1 < 2^bits d by omega),
      Nat.mod_eq_of_lt (show (window k j).1+1 < 2^bits d by omega)]
  omega

theorem idle_injective (d n : ℕ) : Function.Injective (@idle n d) := by
  intro i j h
  have he := congrArg (fun z : Raw n d => z.1.2) (RectMark.addr_inj (B:=Raw n d) h)
  exact Fin.castSucc_injective _ he

omit [Fintype S] in
theorem idle_ne (e : Fin n ≃ S) (k : ℕ) (r : Item S d) (i : Fin n) :
    idle d i ≠ key e k r := by
  intro h
  have : false = true := congrArg (fun z : Raw n d => z.1.1) (RectMark.addr_inj (B:=Raw n d) h)
  contradiction

omit [Fintype S] in
theorem cell_eq (hl : Level k row) (hr : r ∈ row) {j : Fin d} (hj : j ∈ r.1.I) :
    cell k r.1.I = window k j := by
  have hn : r.1.I.Nonempty := ⟨j,hj⟩
  rw [cell,dif_pos hn]
  exact QueryCutLevel.window_eq (((hl.cells r hr).2 _ hn.choose_spec).symm.trans
    ((hl.cells r hr).2 j hj))

theorem unpayload (k : ℕ) (j : Fin d) :
    Prod.map BitVec.toNat BitVec.toNat (payload d (window k j)) = window k j := by
  have hx := capacity d
  have hw := window_bound k j
  apply Prod.ext
  · change (BitVec.ofNat (bits d) (window k j).1).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (BitVec.ofNat (bits d) (window k j).2).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

omit [Fintype S] in
theorem payload_eq (hl : Level k row) (hr : r ∈ row) (ht : t ∈ row)
    (h : payload d (cell k r.1.I) = payload d (cell k t.1.I)) : r.1.I = t.1.I := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < r.1.I.card from lt_of_lt_of_le (by decide) (hl.cells r hr).1)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < t.1.I.card from lt_of_lt_of_le (by decide) (hl.cells t ht).1)
  rw [cell_eq hl hr hi,cell_eq hl ht hj] at h
  have he := congrArg (Prod.map BitVec.toNat BitVec.toNat) h
  rw [unpayload,unpayload] at he
  rw [(hl.cells r hr).2 i hi,(hl.cells t ht).2 j hj]
  simp only [interval,he]

omit [Fintype S] in
theorem mask_eq (hl : Level k row) (hr : r ∈ row) (ht : t ∈ row)
    (hi : r.1.I = t.1.I) : r.2 = t.2 := by
  ext j
  by_cases hj : j ∈ r.1.I
  · have hj' : j ∈ t.1.I := hi ▸ hj
    rw [hl.split r hr j hj,hl.split t ht j hj',hi]
  · have h₁ : j ∉ r.2 := fun h => hj ((hl.masks r hr).1 h)
    have h₂ : j ∉ t.2 := fun h => hj (hi.symm ▸ ((hl.masks t ht).1 h))
    exact iff_of_false h₁ h₂

omit [Fintype S] in
theorem key_injective (e : Fin n ≃ S) (hl : Level k row) (hs : Static row)
    (hr : r ∈ row) (ht : t ∈ row) (he : key e k r = key e k t) : r = t := by
  unfold key at he
  have h₀ := RectMark.addr_inj he
  have h₁ := hs.index_eq e hr ht (congrArg (fun z : Raw n d => z.1.2) h₀)
  have h₂ := payload_eq hl hr ht (congrArg Prod.snd h₀)
  refine Prod.ext ?_ (mask_eq hl hr ht h₂)
  exact (show ∀ u v : Rect S (Fin d), u.A = v.A → u.B = v.B → u.I = v.I → u = v from by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp only [Rect.mk.injEq]
    exact fun ha hb hi => ⟨ha,hb,hi⟩) _ _ h₁.1 h₁.2 h₂

def Hit (e : Fin n ≃ S) (x : Fin n → Fin d) (i : Fin n) (r : Item S d) : Prop :=
  e i ∈ r.1.sites ∧ x i ∈ r.1.I

variable (e : Fin n ≃ S) (x : Fin n → Fin d) (i : Fin n)
theorem encode_live (hl : Level k row) (hs : Static row) (hr : r ∈ row) (hi : Hit e x i r) :
    (encode e row k x i).1 = key e k r := by
  have h₁ : live row (e i) = true := decide_eq_true ⟨r,hr,hi.1⟩
  have hw : 2 ≤ (interval k (x i)).card := by
    rw [← (hl.cells r hr).2 _ hi.2]
    exact (hl.cells r hr).1
  have h₂ := (live_test k (x i)).mpr hw
  simp only [encode,key,codeKey,selectKey,h₁,h₂,Bool.true_and,if_true,
    hs.arms_eq hr hi.1,cell_eq hl hr hi.2]
  rfl

theorem encode_idle (hl : Level k row) (hh : ¬∃ r ∈ row, Hit e x i r) :
    (encode e row k x i).1 = idle d i := by
  have h₁ : ¬(live row (e i) && ((registers k (x i)).2.1 + 1).ult
      (registers k (x i)).2.2) = true := by
    rw [Bool.and_eq_true,live,decide_eq_true_eq,live_test]
    rintro ⟨⟨r,hr,he⟩,hw⟩
    exact hh (hl.cover r hr _ he (x i) hw)
  simp only [encode,idle,codeKey,selectKey,if_neg h₁]
  rfl

theorem encode_iff (hl : Level k row) (hs : Static row) (hr : r ∈ row) :
    (encode e row k x i).1 = key e k r ↔ Hit e x i r := by
  refine ⟨fun he => ?_,encode_live e x i hl hs hr⟩
  by_cases h : ∃ t ∈ row, Hit e x i t
  · obtain ⟨t,ht,hi⟩ := h
    rw [encode_live e x i hl hs ht hi] at he
    exact key_injective e hl hs ht hr he ▸ hi
  · rw [encode_idle e x i hl h] at he
    exact (idle_ne e k r i he).elim

theorem encode_key_iff (j : Fin n) (hl : Level k row) (hs : Static row) :
    (encode e row k x i).1 = (encode e row k x j).1 ↔
      i = j ∨ ∃ r ∈ row, Hit e x i r ∧ Hit e x j r := by
  constructor
  · intro he
    by_cases hi : ∃ r ∈ row, Hit e x i r
    · obtain ⟨r,hr,hi⟩ := hi
      exact Or.inr ⟨r,hr,hi,(encode_iff e x j hl hs hr).mp
        (he.symm.trans (encode_live e x i hl hs hr hi))⟩
    rw [encode_idle e x i hl hi] at he
    by_cases hj : ∃ r ∈ row, Hit e x j r
    · obtain ⟨r,hr,hj⟩ := hj
      rw [encode_live e x j hl hs hr hj] at he
      exact (idle_ne e k r i he).elim
    rw [encode_idle e x j hl hj] at he
    exact Or.inl (idle_injective d n he)
  · rintro (rfl|⟨r,hr,hi,hj⟩)
    · rfl
    · rw [encode_live e x i hl hs hr hi,encode_live e x j hl hs hr hj]

theorem encode_side (k : ℕ) (row : Layer S d) :
    (encode e row k x i).2 = side row (e i) := rfl

theorem encode_false_iff (hl : Level k row) (hs : Static row) (hr : r ∈ row) :
    (encode e row k x i).1 = key e k r ∧ (encode e row k x i).2 = false ↔
      e i ∈ r.1.A ∧ x i ∈ r.1.I := by
  rw [encode_iff e x i hl hs hr,encode_side,Hit,Rect.sites,mem_union]
  constructor
  · rintro ⟨⟨ha|hb,hi⟩,hh⟩
    · exact ⟨ha,hi⟩
    · rw [side_right hr hb] at hh
      contradiction
  · rintro ⟨ha,hi⟩
    exact ⟨⟨Or.inl ha,hi⟩,hs.side_left hr ha⟩

theorem encode_true_iff (hl : Level k row) (hs : Static row) (hr : r ∈ row) :
    (encode e row k x i).1 = key e k r ∧ (encode e row k x i).2 = true ↔
      e i ∈ r.1.B ∧ x i ∈ r.1.I := by
  rw [encode_iff e x i hl hs hr,encode_side,Hit,Rect.sites,mem_union]
  constructor
  · rintro ⟨⟨ha|hb,hi⟩,hh⟩
    · rw [hs.side_left hr ha] at hh
      contradiction
    · exact ⟨hb,hi⟩
  · rintro ⟨hb,hi⟩
    exact ⟨⟨Or.inr hb,hi⟩,side_right hr hb⟩

end FourierSchur.QueryKey

end
end

-- Query Segments Child
section

/-! # Monotonicity of a local width ceiling under arbitrary site restriction -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsWidth
open Finset WordCasimir TransportBlocks BlockWidth SiteWidth

variable {k d w : ℕ} {B C : Finset (Fin k)}

def forget (h : B ⊆ C) (x : Outside B d) : Outside C d :=
  fun i => x ⟨i.val,mem_compl.mpr fun h' => mem_compl.mp i.property (h h')⟩

theorem restrict_twice (h : B ⊆ C) (x : Outside B d) (f : Fin B.card → Fin d → ℂ) :
    restricted B x f = restricted C (forget h x)
      (fun i => restricted B x f (C.orderIsoOfFin rfl i).val) := by
  funext i
  by_cases hi : i ∈ C
  · conv_rhs => rw [restricted,dif_pos hi,OrderIso.apply_symm_apply]
  · have hb : i ∉ B := fun hm => hi (h hm)
    rw [restricted,dif_neg hb,restricted,dif_neg hi]
    rfl

def includeIn (h : B ⊆ C) (i : Fin B.card) : Fin C.card :=
  (C.orderIsoOfFin rfl).symm ⟨(B.orderIsoOfFin rfl i).val,h (B.orderIsoOfFin rfl i).property⟩

theorem included (h : B ⊆ C) (i : Fin B.card) :
    (C.orderIsoOfFin rfl (includeIn h i)).val = (B.orderIsoOfFin rfl i).val := by
  rw [includeIn, OrderIso.apply_symm_apply]

theorem child (h : B ⊆ C) {v : V k d} (hv : Bound C w v) : Bound B w v := by
  intro x
  apply (width_iff _ _).mpr
  intro U y b hy
  let r (p : Fin B.card) := U.val (y p)
  change probe r (subword B v x) = 0
  rw [← probe_subword,restrict_twice h,probe_subword]
  let A := univ.filter fun p => y p = b
  have he : Function.Injective (includeIn h) := by
    intro i j hij
    apply (B.orderIsoOfFin rfl).injective
    apply Subtype.ext
    rw [← included h,← included h,hij]
  apply probe_zero (hv _) U _ (A.image (includeIn h)) b
  · rw [card_image_of_injective _ he]
    exact hy
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [included,restricted_at]
    exact congrArg U.val (mem_filter.mp hi).2

theorem descent (h : B ⊆ C) : localSpace C d w ≤ localSpace B d w :=
  fun _ hv => child h hv

end FourierSchur.QuerySegmentsWidth

end
end

-- Rect Joint
section

/-! # Lemma 5.2. The controlled middle stage, including variable cuts -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RectMiddle
open Tableaux RectRegisters RectSpec RectShift Model NandCompiler
open HodgeCode (ordered reg)
open HodgeData (Config)
open SchurFront (variableWord zeroWord)
open BitCircuit (code width)
variable {N d v K : ℕ} {δ : ℝ}

theorem ordered_rows {k : ℕ} {r : Shape k} (T : SYT r) (hd : height r ≤ d)
    (hv : Tableaux.width r ≤ v) : ordered (cols T hv) (rows T hd) := by
  intro i j hij h
  have hc : col (T.val.symm j) = col (T.val.symm i) := Fin.ext (congrArg (fun a : Fin v => a.val) h.symm)
  change row (T.val.symm i) < row (T.val.symm j)
  by_contra! hji
  have t := T.property.monotone (show T.val.symm j ≤ T.val.symm i from ⟨hji,hc.le⟩)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at t
  exact hij.not_ge t

def cfg (i : Item N d v) : Config N d v where
  k := i.l.val
  n := i.n
  hk := Nat.le_of_lt_succ i.l.isLt
  hn := by have := i.size; omega
  size := i.size
  m := i.ms
  u := i.us
  a := i.a
  b := i.b
  hm := fun _ _ h => i.L.cm h
  hu := i.L.sm
  ha := ordered_rows i.L.C i.hd i.hv
  hb := by
    intro a b h e
    exact ordered_rows i.L.S i.L.hr i.L.wr (Fin.natAdd _ a) (Fin.natAdd _ b)
      (by simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using h) e
  hf := RectImage.perfect i.L

abbrev Row (N d v : ℕ) := Σ i : Item N d v, Word i.l.val d

def slice (i : Item N d v) (x : Word i.l.val d) (z : Word i.n d) :=
  schur i.L.S i.L.hr (Fin.append x z)

def batch (q : Row N d v) : RectBatch.Batch N d v :=
  RectBatch.single (cfg q.1) (slice q.1 q.2)
    (RectDet.tail_alt q.1.P q.1.hd q.1.hv q.1.L q.2)

def spectator (hd : 2 ≤ d) (q : Row N d v) :=
  join q.1.copyQ (variableWord hd q.1.l q.2)

def full (hd : 2 ≤ d) (i : Item N d v) :=
  front i.tag (basis hd i.last ⟨i.L.R,i.top,i.L.S⟩)

def left (hd : 2 ≤ d) (i : Item N d v) :=
  ∑ x, ∑ z, slice i x z • ket (code (RectCut.after hd ⟨i,x,z⟩))

abbrev Pair (N d v : ℕ) := Σ i : Item N d v, Word i.l.val d × Word i.l.val d

def split (hd : 2 ≤ d) (q : Pair N d v) : RectCut.Cut N d v :=
  ((⟨q.1.copyQ⟩,q.1.l,zeroWord hd q.1.l q.2.1),q.1.metaData,q.1.l,zeroWord hd q.1.l q.2.2)

def right (hd : 2 ≤ d) (i : Item N d v) :=
  ∑ x, ∑ y, RectImage.stage i.L x y • ket (code (split hd ⟨i,x,y⟩))

def lower (hd : 2 ≤ d) (i : Item N d v) :=
  front i.tag (∑ x, ∑ y, RectTrace.W1 i.P i.L.C i.hd x y •
    ket (join (variableWord hd i.l x) (variableWord hd i.l y)))

theorem front_sum {s t : ℕ} (b : Bits t) {α : Type} [Fintype α] (u : α → Space s) :
    front b (∑ i, u i) = ∑ i, front b (u i) := by
  simp only [front,map_sum]

theorem front_smul {s t : ℕ} (b : Bits t) (c : ℂ) (u : Space s) :
    front b (c • u) = c • front b u := by
  simp only [front,map_smul]

theorem split_code (hd : 2 ≤ d) (i : Item N d v) (x y : Word i.l.val d) :
    code (split hd ⟨i,x,y⟩) = join (join i.copyQ (variableWord hd i.l x))
      (join (code i.metaData) (variableWord hd i.l y)) := by
  simp only [split,DyadicFlag.code_pair]
  rfl

theorem congr_move {X : Type} {a b : ℕ} {x x' : X → Space a} {y y' : X → Space b}
    {B : ℝ} (h : Move x y B δ) (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i) :
    Move x' y' B δ := by
  rwa [← funext hx,← funext hy]

theorem row_start (hd : 2 ≤ d) (q : Row N d v) :
    RectBatch.start hd (batch q) = ∑ z, slice q.1 q.2 z •
      ket (join (code q.1.metaData) (variableWord hd q.1.short z)) :=
  RectBatch.single_start hd (cfg q.1) (slice q.1 q.2)
    (RectDet.tail_alt q.1.P q.1.hd q.1.hv q.1.L q.2)

theorem row_finish (hd : 2 ≤ d) (q : Row N d v) :
    RectBatch.finish hd (batch q) = ∑ y, RectImage.stage q.1.L q.2 y •
      ket (join (code q.1.metaData) (variableWord hd q.1.l y)) :=
  RectBatch.single_finish hd (cfg q.1) (slice q.1 q.2)
    (RectDet.tail_alt q.1.P q.1.hd q.1.hv q.1.L q.2)

theorem middle (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    Move (left (N:=N) (v:=v) hd) (right hd) K δ := by
  have m := ((RectBatch.lift hd h).reindex batch).left hδ (spectator hd)
  have t := m.superpose (Y:=Item N d v) (J:=fun i => Word i.l.val d)
    (fun i x => ⟨i,x⟩) (fun _ _ => 1)
  refine congr_move t (fun i => ?_) (fun i => ?_)
  · simp only [one_smul,spectator,row_start,front_sum,front_smul,front_ket,left,RectCut.code_after]
  · simp only [one_smul,spectator,row_finish,front_sum,front_smul,front_ket,right,split_code]

def firstBill (N d v : ℕ) :=
  192*(RectSlide.splitBill N d + (2+RectSlide.splitBill N d)) +
    3*(BitCircuit.width (RectCut.Start N d v)+BitCircuit.width (RectCut.Cut N d v))

def lastBill (N d v : ℕ) :=
  3*(BitCircuit.width (RectCut.Cut N d v)+BitCircuit.width (RectCut.Final N d v))

theorem top_expansion (hd : 2 ≤ d) (i : Item N d v) :
    full hd i =
      ∑ x, ∑ z, slice i x z • ket (code (RectCut.before hd ⟨i,x,z⟩)) := by
  change front i.tag (∑ w : Word (i.l.val+i.n) d, schur i.L.S i.L.hr w •
    ket (variableWord hd i.last w)) = _
  rw [← (RectTrace.asPair i.l.val i.n d).sum_comp, Fintype.sum_prod_type]
  simp only [front_sum,front_smul,front_ket,RectCut.code_before]
  rfl

theorem first (hd : 2 ≤ d) :
    Move (full (N:=N) (v:=v) hd) (left hd) (firstBill N d v) 0 := by
  have m := exact_move (Reach.of_from (RectCut.split_from (N:=N) (v:=v) hd)
    (RectCut.join_from hd))
  have t := m.superpose (Y:=Item N d v) (J:=fun i => Word i.l.val d × Word i.n d)
    (fun i x => ⟨i,x⟩) (fun i q => slice i q.1 q.2)
  refine congr_move t (fun i => ?_) (fun i => ?_)
  · simp only [Fintype.sum_prod_type,top_expansion]
  · simp only [Fintype.sum_prod_type,left]

theorem last (hd : 2 ≤ d) :
    Move (right (N:=N) (v:=v) hd) (lower hd) (lastBill N d v) 0 := by
  have m := exact_move (RectCut.switch N d v)
  have t := m.superpose (Y:=Item N d v) (J:=fun i => Word i.l.val d × Word i.l.val d)
    (fun i q => split hd ⟨i,q⟩) (fun i q => RectImage.stage i.L q.1 q.2)
  refine congr_move t (fun i => ?_) (fun i => ?_)
  · simp only [Fintype.sum_prod_type,right]
  · simp only [Fintype.sum_prod_type,split,RectCut.code_flat,lower,RectImage.stage_eq,
      front_sum,front_smul,front_ket]

theorem implement (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    Move (full (N:=N) (v:=v) hd) (lower hd)
      ((firstBill N d v : ℝ)+K+lastBill N d v) δ := by
  simpa only [zero_add,add_zero] using ((first hd).trans (middle hd hδ h)).trans (last hd)

end FourierSchur.RectMiddle

end

/-! # Lemma 5.2. Three Fourier-Jordan calls on the rectangular subspace -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWalk
open Tableaux RectRegisters RectShift Model NandCompiler
open RectMiddle (front_sum front_smul)
open HighestWeight (highest)
open SchurFront (variableWord)
variable {N d v K k : ℕ} {r : Shape k} {B δ : ℝ}

theorem unique (hd : height r ≤ d) (T : SYT r) (ht : Refines (highest r hd) T) :
    T = standardize (highest r hd) := by
  let G := highest r hd
  have e (U : SYT r) (h : Refines G U) (j : Fin k) :
      (row (U.val.symm j)).val = (letters G j).val := by
    have h' := h (U.val.symm j)
    rw [Equiv.apply_symm_apply] at h'
    exact congrArg (fun a : Fin d => a.val) h'.symm
  have es := e _ (standardize_refines G)
  refine RectColumn.same_rows _ _ ?_ ?_
  · intro i j hij
    change (row ((standardize G).val.symm i)).val ≤ (row ((standardize G).val.symm j)).val
    rw [es,es]
    exact (show Monotone (letters G) from Tuple.monotone_sort _) hij
  · intro i
    exact Fin.ext ((e _ ht i).trans (es i).symm)

theorem top_dst (i : Item N d v) :
    image i.last ⟨i.L.R,i.top,i.L.S⟩ = ket i.first := by
  let V := Canonical.vectors i.L.R i.top
  let S := standardize i.top
  have h0 (U : SYT i.L.R) (hu : U ≠ S) : V.coeff U = 0 :=
    V.support U fun hh => hu (unique i.L.hr U hh)
  have h1 : V.coeff S = 1 := by
    have ht := V.norm_sq
    rw [Finset.sum_eq_single S] at ht
    · have hp : 0 < V.coeff S := V.positive _ (standardize_refines i.top)
      nlinarith
    · intro U _ hu
      rw [h0 U hu]
      norm_num
    · simp
  change (∑ U : SYT i.L.R, (V.coeff U : ℂ) • ket
    (fj i.last (SchurBasis.μ i.top).val U i.L.S)) = ket i.first
  rw [Finset.sum_eq_single S]
  · change (V.coeff S : ℂ) • ket i.first = ket i.first
    rw [h1,Complex.ofReal_one,one_smul]
  · intro U _ hu
    rw [h0 U hu,Complex.ofReal_zero,zero_smul]
  · simp

def top (i : Item N d v) : Branch N d v :=
  ⟨⟨i.last,i.L.R,i.top,i.L.S⟩,i.L.wr⟩

def initial (i : Item N d v) := ket (join i.tag i.first)

theorem prepare (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (src (N:=N) (v:=v) hd) dst B δ) :
    Move initial (RectMiddle.full (N:=N) (v:=v) hd) B δ := by
  have t := (h.symm.reindex top).left hδ Item.tag
  simp only [dst,top,top_dst,front_ket] at t
  exact t

abbrev Keys (i : Item N d v) := Word i.l.val d × SSYT i.r d

def amp (i : Item N d v) (a : Keys i) :=
  Canonical.basis ⟨i.r,a.2,i.P⟩ a.1 / (Real.sqrt (Fintype.card (SSYT i.r d)) : ℂ)

def branch (i : Item N d v) (T : SYT i.r) (a : Keys i) : Branch N d v :=
  ⟨⟨i.l,i.r,a.2,T⟩,i.hv⟩

theorem at_src (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) (a : Keys i) :
    src hd (branch i T a) = ∑ y : Word i.l.val d, Canonical.basis ⟨i.r,a.2,T⟩ y •
      ket (variableWord hd i.l y) := rfl

theorem at_dst (i : Item N d v) (T : SYT i.r) (a : Keys i) :
    dst (branch i T a) = ∑ U : SYT i.r, ((Canonical.vectors i.r a.2).coeff U:ℂ) •
      ket (fj i.l (SchurBasis.μ a.2).val U T) := rfl

def columns (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) :=
  ∑ x, ∑ y, RectTrace.W1 i.P T i.hd x y • ket (join
    (variableWord hd i.l x) (variableWord hd i.l y))

theorem expand (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) :
    ∑ a : Keys i, amp i a • front (variableWord hd i.l a.1) (src hd (branch i T a)) =
      columns hd i T := by
  simp only [Keys,Fintype.sum_prod_type,amp,at_src,front_sum,front_smul,front_ket,
    Finset.smul_sum,smul_smul,columns]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RectTrace.W1_formula,Finset.sum_div,Finset.sum_smul]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [RectPhase.basis_amplitude G T y,Complex.star_def,Complex.conj_ofReal,div_mul_eq_mul_div]

def projected (hd : 2 ≤ d) (i : Item N d v) (T : SYT i.r) :=
  ∑ a : Keys i, amp i a • front (variableWord hd i.l a.1) (dst (branch i T a))

theorem project (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (src (N:=N) (v:=v) hd) dst B δ) (T : ∀ i : Item N d v, SYT i.r) :
    Move (fun i => columns hd i (T i)) (fun i => projected hd i (T i)) B δ := by
  let e := fun q : Σ i : Item N d v, Keys i => branch q.1 (T q.1) q.2
  have g := (h.reindex e).left hδ (fun q => variableWord hd q.1.l q.2.1)
  have t := g.superpose (Y:=Item N d v) (J:=Keys) (fun i a => ⟨i,a⟩) amp
  simp only [e,expand] at t
  exact t

def key (i : Item N d v) (a : Keys i × SYT i.r) : RectReplace.Key N d v :=
  ⟨i,a.1.1,(SchurBasis.μ a.1.2).val,a.2⟩

def weight (i : Item N d v) (a : Keys i × SYT i.r) :=
  amp i a.1 * ((Canonical.vectors i.r a.1.2).coeff a.2 : ℂ)

theorem replace (hd : 2 ≤ d)
    (h : Reach (RectReplace.source (N:=N) (v:=v) hd) (RectReplace.target hd) K) :
    Move (fun i : Item N d v => front i.tag (projected hd i i.L.C))
      (fun i => projected hd i i.Q) K 0 := by
  have t := (exact_move h).superpose (Y:=Item N d v) (J:=fun i => Keys i × SYT i.r)
    key weight
  simpa only [Fintype.sum_prod_type,key,weight,RectReplace.source,RectReplace.target,
    projected,at_dst,front_sum,front_smul,front_ket,Finset.smul_sum,smul_smul] using t

theorem change_column (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (src (N:=N) (v:=v) hd) dst B δ)
    (r : Reach (RectReplace.source (N:=N) (v:=v) hd) (RectReplace.target hd) K) :
    Move (RectMiddle.lower (N:=N) (v:=v) hd) (fun i => i.final hd)
      (B+K+B) (δ+δ) := by
  have a := (project hd hδ h (fun i => i.L.C)).left hδ Item.tag
  have b := (project hd hδ h (fun i => i.Q)).symm
  have t := (a.trans (replace hd r)).trans b
  rw [add_zero] at t
  exact t

end FourierSchur.RectWalk

end

/-! # Lemma 5.2. Cost of the physical register conversions -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RectBudget
open RectSlide RectMiddle RectCut BitCircuit
open Tableaux (Word)
variable {N d v : ℕ}

theorem raw (n : ℕ) : width (FisherParallel.Raw n) = n := rfl

theorem registers (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    width (Start N d v) + 2*width (Cut N d v) + width (Final N d v) ≤
      60*N*(Nat.clog 2 (N+1)+1) := by
  let L := Nat.clog 2 (N+1)
  let Q := (N*4+1)*L
  let D := Fintype.card (Fin N)*Nat.clog 2 (d+N)
  let V := Fintype.card (Fin N)*Nat.clog 2 (v+N)
  let M := L + (V + (V + (D + D)))
  let X := L + Fintype.card (Fin N)*Nat.clog 2 d
  change (Q+M+X)+2*((Q+X)+(M+X)) + ((Q+M)+(X+X)) ≤ _
  unfold M X Q D V
  rw [Fintype.card_fin]
  have hl : L+1 ≤ N*(L+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hb : Nat.clog 2 d ≤ L+1 := (Nat.clog_mono_right 2 (by omega : d ≤ N+1)).trans
    (Nat.le_succ _)
  nlinarith only [hl,hN,Nat.mul_le_mul_left N (RectCreate.word_size N d hd),
    Nat.mul_le_mul_left N (RectCreate.word_size N v hv),Nat.mul_le_mul_left N hb,
    Nat.zero_le L,Nat.zero_le (N*L)]

theorem barrel (hN : 2 ≤ N) (hd : d ≤ N) :
    splitBill N d ≤ 40*N*(Nat.clog 2 (N+1)+1)^2 := by
  let L := Nat.clog 2 (N+1)
  have hb : Nat.clog 2 d ≤ L := Nat.clog_mono_right 2 (by omega : d ≤ N+1)
  have hn := Nat.mul_le_mul_left N hb
  simp only [splitBill,maskBill,compareBill,revBill,charge,Word,
    width_function,RectCreate.fin_width,Fintype.card_fin]
  nlinarith only [hN,hn,Nat.mul_le_mul_left L hn,Nat.zero_le (N*L),Nat.zero_le (N*L^2)]

theorem cut (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    firstBill N d v + lastBill N d v ≤ 20000*N*(Nat.clog 2 (N+1)+1)^3 := by
  let L := Nat.clog 2 (N+1)+1
  have he : L^2 ≤ L^3 := Nat.pow_le_pow_right (by unfold L; omega) (by decide)
  have hl : L ≤ L^3 := Nat.le_self_pow (by decide) _
  unfold firstBill lastBill
  nlinarith only [barrel hN hd,registers hN hd hv,Nat.mul_le_mul_left N he,
    Nat.mul_le_mul_left N hl,Nat.le_mul_of_pos_right N (by unfold L; positivity : 0 < L^3),hN]

def static (N d v : ℕ) : ℕ :=
  if d = 1 then RectOne.budget N else
  RectCreate.fee N d v + (firstBill N d v + lastBill N d v) + RectReplace.budget N

theorem static_bound : ∃ C : ℕ, ∀ N d v : ℕ, N = d*v → 1 ≤ d → 1 ≤ v →
    static N d v ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by
  obtain ⟨C₁,h₁⟩ := RectOne.budget_bound
  obtain ⟨C₂,h₂⟩ := RectCreate.fee_bound
  obtain ⟨C₃,h₃⟩ := RectReplace.budget_bound
  refine ⟨C₁+(C₂+20000+C₃),fun N d v he hd hv => ?_⟩
  have hd' := (Nat.le_mul_of_pos_right d hv).trans_eq he.symm
  have hv' := (Nat.le_mul_of_pos_left v hd).trans_eq he.symm
  unfold static
  split
  · exact (h₁ N (hd.trans hd')).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.le_add_right ..)))
  · have hd2 : 2 ≤ d := by omega
    have hn := hd2.trans hd'
    simp only [Nat.add_mul]
    have h := Nat.add_le_add (Nat.add_le_add (h₂ N d v he hd2 hv) (cut hn hd' hv')) (h₃ N hn)
    exact h.trans (Nat.le_add_left _ _)

end FourierSchur.RectBudget

end

/-! # Lemma 5.2. Canonical endpoint registers, including the empty shape -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.RectEncoder
open Tableaux RectRegisters Model NandCompiler RectShift
variable {N d v t : ℕ} {g g' δ δ' : ℝ}

abbrev Label (N d v : ℕ) :=
  {q : GateBounds.Pairs N // height q.2.1 ≤ d ∧ width q.2.1 ≤ v}

def input (q : Label N d v) : Bits (W N) := (FourierCode.code N).output q.val

def output (hd : 1 ≤ d) (q : Label N d v) : Space (A N d + A N d) :=
  ∑ x, ∑ y, RectTrace.W1 q.val.2.2.1 q.val.2.2.2 q.property.1 x y •
    ket (join (RectOne.variableWord hd q.val.1 x) (RectOne.variableWord hd q.val.1 y))

theorem injective : Function.Injective (input (N:=N) (d:=d) (v:=v)) :=
  (FourierCode.code N).output.injective.comp Subtype.val_injective

theorem complete (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v) (q : Label N d v) :
    ∃ i : Item N d v, i.input = input q ∧ RectOne.final hd i = output hd q := by
  obtain ⟨m,hm,⟨L⟩⟩ := RectLayout.build q.val.2.2.1 q.property.1 q.property.2 hd hv
  exact ⟨⟨q.val.1,q.val.2.1,q.property.1,q.property.2,q.val.2.2.1,q.val.2.2.2,
    m,hm.trans he.symm,L⟩,rfl,rfl⟩

theorem restrict (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (h : Move (fun i : Item N d v => ket i.input) (RectOne.final hd) g δ) :
    Move (fun q : Label N d v => ket (input q)) (output hd) g δ := by
  choose i h₁ h₂ using complete he hd hv
  have t := h.reindex i
  simpa only [h₁,h₂] using t

theorem masks (hd : 1 ≤ d)
    (h : Move (fun q : Label N d v => ket (input q)) (output hd) g δ) (hδ : 0 ≤ δ)
    {X : Type} (e : X → Label N d v) (mask : X → Bits t) :
    Move (fun i => ket (join (mask i) (input (e i))))
      (fun i => front (mask i) (output hd (e i))) g δ := by
  simpa only [front_ket] using (h.reindex e).left hδ mask

theorem weaken {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : Move x y g δ) (hg : g ≤ g') (hδ : δ ≤ δ') : Move x y g' δ' := by
  obtain ⟨M,hx,hy,c,hc,hc'⟩ := h.circuit
  exact ⟨h.iso,M,hx,hy,c,hc.trans hg,fun f z =>
    (hc' f z).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))⟩

end FourierSchur.RectEncoder

end

/-! # Lemma 5.2. Joining the three Fourier calls, complement, and exact reversible wiring -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.RectEncoder
open Model NandCompiler RectRegisters RectShift
open SchurFront (wiringBudget)
open GateBounds (narrow)
variable {N d v K : ℕ} {δ g : ℝ}

theorem join_three (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10)
    (f : (narrow Main.data N v).has g δ)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    Move (fun i : Item N d v => ket i.input) (fun i => i.final hd)
      (3*g + ↑(RectBudget.static N d v + (3*wiringBudget N d δ+K))) (7*δ) := by
  have hn := hd.trans ((Nat.le_mul_of_pos_right d hv).trans_eq he.symm)
  have F : Move (src (N:=N) (v:=v) hd) dst ((wiringBudget N d δ:ℝ)+g) (δ+δ) :=
    normalized (RectFJ.norm_src hd) RectFJ.norm_dst (RectFJ.implementation hn hd hδ hδ' hδ.le f)
  have ht := add_nonneg hδ.le hδ.le
  have a := exact_move (RectCreate.reach he hd hv)
  have b := RectWalk.prepare hd ht F
  have c := RectMiddle.implement hd hδ.le h
  have e := RectWalk.change_column hd ht F (RectReplace.physical he hd hv)
  refine weaken (((a.trans b).trans c).trans e) ?_ ?_
  · simp only [RectBudget.static,if_neg (by omega : d ≠ 1),Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

theorem one (he : N = 1*v) (hv : 1 ≤ v) (hδ : 0 ≤ δ)
    (f : (narrow Main.data N v).has g (δ/8)) (K : ℕ) :
    Move (fun i : Label N 1 v => ket (input i)) (output (by decide : 1 ≤ 1))
      (3*g + ↑(RectBudget.static N 1 v + K)) δ := by
  obtain ⟨a,C,hC,_⟩ := f
  have hg := (Nat.cast_nonneg C.length).trans hC
  apply restrict he (by decide) hv
  refine weaken (exact_move (RectOne.reach N v)) ?_ hδ
  simp only [RectBudget.static,if_true,Nat.cast_add]
  linarith [Nat.cast_nonneg (α:=ℝ) K]

end FourierSchur.RectEncoder

end
end

-- Exterior Power Wire Frame
section

/-! The layout of one exterior group for I.1. The r² sites are ordered first
by copy and then by position. The set-1 word and its set-0 mate give the
reference orientation of the signed complement. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec HodgeData HodgeCode
variable {r : ℕ}

def copies (r : ℕ) : Word (r*r) r := fun p => p.divNat
def index (r : ℕ) : Word (r*r) r := fun p => p.modNat
def low (r : ℕ) : Word (r*r) (r+r) := fun p => Fin.castAdd r (index r p)
def high (r : ℕ) : Word (r*r) (r+r) := fun p => Fin.natAdd r (index r p)

theorem sorted (r : ℕ) : Monotone (copies r) := fun _ _ h => Nat.div_le_div_right h

theorem slots (r : ℕ) : ordered (copies r) (index r) := by
  intro p q hpq he
  have hp : (index r p).val + r * (copies r p).val = p.val := Nat.mod_add_div p.val r
  have hq : (index r q).val + r * (copies r q).val = q.val := Nat.mod_add_div q.val r
  rw [he] at hp
  omega

theorem low_ordered (r : ℕ) : ordered (copies r) (low r) :=
  fun i j hij h => slots r i j hij h

theorem high_ordered (r : ℕ) : ordered (copies r) (high r) :=
  fun i j hij h => Nat.add_lt_add_left (slots r i j hij h) _

theorem fill (r : ℕ) : RectHodge.fills (copies r) (copies r) (low r) (high r) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp; ring⟩
  rintro ⟨i,j⟩
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
  · refine ⟨Fin.castAdd (r*r) (finProdFinEquiv (i,j)),?_⟩
    simp only [Fin.append_left]
    have h := finProdFinEquiv.symm_apply_apply (i,j)
    exact congrArg (fun t : Fin r × Fin r => (t.1,Fin.castAdd r t.2)) h
  · refine ⟨Fin.natAdd (r*r) (finProdFinEquiv (i,j)),?_⟩
    simp only [Fin.append_right]
    have h := finProdFinEquiv.symm_apply_apply (i,j)
    exact congrArg (fun t : Fin r × Fin r => (t.1,Fin.natAdd r t.2)) h

abbrev capacity (r : ℕ) := r*r + r*r

def frame (r : ℕ) : Config (capacity r) (r+r) r where
  k := r*r
  n := r*r
  hk := Nat.le_add_right _ _
  hn := Nat.le_add_right _ _
  size := rfl
  m := copies r
  u := copies r
  a := low r
  b := high r
  hm := sorted r
  hu := sorted r
  ha := low_ordered r
  hb := high_ordered r
  hf := fill r

theorem capacity_eq (r : ℕ) : capacity r = (r+r)*r := (Nat.add_mul _ _ _).symm
theorem capacity_ge (hr : 0 < r) : 2 ≤ capacity r := by
  have : 0 < r*r := Nat.mul_pos hr hr
  unfold capacity
  omega

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Insert Iso
section

/-! The insertion construction preserves every isometry whose support
satisfies the required lower interlacing inequality. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

open CutRatioUnique

theorem V_of_A_iso (ht : 1 < t) (k r d : ℕ) (A : Family r d)
    (hs : ∀ m ≤ k, ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (hi : ∀ m ≤ k, (A m)ᴴ * A m = 1) :
    (V_of_A k r d A)ᴴ * V_of_A k r d A = 1 := by
  ext p q
  obtain ⟨m,a,e,ha⟩ := delete_any ht p
  have hm : m ≤ k := by have := delete_size ha; omega
  have h := lift_gram (q := q) ht A (hs m hm) ha (fun _ => 1) (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ => 1) (by
      rw [Matrix.diagonal_one,Matrix.mul_one,Matrix.diagonal_one]
      exact hi m hm)
  rw [Matrix.diagonal_one,Matrix.mul_one] at h
  exact h

end FourierSchur.CutInsert

end
end

-- Append Route Order
section

/-! # Stable sorting implements the original insertion clock

The zero keys are the retained positions followed by the unused padding.
Consequently inverse routing a compact register puts each retained step at
its original time. The two cases also identify the reverse sort keys from
the output, with no need for a copy of the untransformed tableau.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AppendRoute
open Finset HeckeEncoding HeckeSplit CutRatioDelete CutInsert
variable {k m r c d M : ℕ}

theorem stable_slot (lo : Reg M) (e : Fin m → Fin M) (he : StrictMono e)
    (hz : ∀ j, lo (e j) = 0)
    (hfront : ∀ j i, i < e j → lo i = 0 → i ∈ Set.range e) (j : Fin m) :
    ((Tuple.sort lo).symm (e j)).val = j.val := by
  let σ := Tuple.sort lo
  obtain ⟨hs,ht⟩ := Tuple.eq_sort_iff.mp (rfl : σ = Tuple.sort lo)
  let f := fun i => σ.symm (e i)
  have hf : StrictMono f := by
    intro a b hab
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact h
    · exact False.elim (hab.ne (he.injective (σ.symm.injective h)))
    · have q := ht _ _ h (by simp only [f,Equiv.apply_symm_apply,hz])
      simp only [f,Equiv.apply_symm_apply] at q
      exact False.elim ((he hab).not_gt q)
  change (f j).val = j.val
  rw [← Fin.card_Iio,← Fin.card_Iio]
  symm
  refine card_bij (fun i _ => f i) ?_ (fun _ _ _ _ h => hf.injective h) ?_
  · exact fun i hi => mem_Iio.mpr (hf (mem_Iio.mp hi))
  intro i hi
  have h := mem_Iio.mp hi
  have hz' : lo (σ i) = lo (σ (f j)) := by
    refine le_antisymm (hs h.le) ?_
    rw [show σ (f j) = e j from σ.apply_symm_apply _,hz]
    exact Fin.zero_le _
  have hlt := ht _ _ h hz'
  simp only [f,Equiv.apply_symm_apply,hz] at hlt hz'
  obtain ⟨l,hl⟩ := hfront j (σ i) hlt hz'
  exact ⟨l,mem_Iio.mpr (he.lt_iff_lt.mp (by rw [hl]; exact hlt)),by simp [f,hl]⟩

def put (hi lo : Reg M) : Reg M :=
  fun i => if 0 < lo i then lo i else hi ((Tuple.sort lo).symm i)

def bottom (u : Digit M) (v : Reg M) : Reg M :=
  fun i => if u < v i then v i else 0

def middle (u : Digit M) (v : Reg M) : Reg M :=
  fun i => if u < v i then 0 else v i

def recover (u : Digit M) (v : Reg M) : Reg M :=
  middle u v ∘ Tuple.sort (bottom u v)

def Aligned (u : Digit M) (hi lo v : Reg M) : Prop :=
  ∀ i, (lo i = 0 ∧ v i ≤ u ∧ v i = hi ((Tuple.sort lo).symm i)) ∨
    (u < lo i ∧ v i = lo i ∧ hi ((Tuple.sort lo).symm i) = 0)

variable {u : Digit M} {hi lo v : Reg M}

theorem Aligned.put_eq (h : Aligned u hi lo v) : put hi lo = v := by
  funext i
  unfold put
  rcases h i with ⟨hz,_,hv⟩ | ⟨hu,hv,_⟩
  · rw [if_neg (not_lt.mpr hz.le),hv]
  · rw [if_pos ((Fin.zero_le _).trans_lt hu),hv]

theorem Aligned.bottom_eq (h : Aligned u hi lo v) : bottom u v = lo := by
  funext i
  unfold bottom
  rcases h i with ⟨hz,hu,_⟩ | ⟨hu,hv,_⟩
  · rw [if_neg hu.not_gt,hz]
  · rw [hv,if_pos hu]

theorem Aligned.recover_eq (h : Aligned u hi lo v) : recover u v = hi := by
  have he : middle u v = hi ∘ (Tuple.sort lo).symm := by
    funext i
    simp only [middle,Function.comp_apply]
    rcases h i with ⟨_,hu,hv⟩ | ⟨hu,hv,hz⟩
    · rw [if_neg hu.not_gt,hv]
    · rw [hv,if_pos hu,hz]
  funext i
  simp only [recover,he,h.bottom_eq,Function.comp_apply,Equiv.symm_apply_apply]

structure Entry (M r d c : ℕ) where
  k : ℕ
  m : ℕ
  hk : k ≤ M
  p : Labels k (r+c)
  a : Labels m (r+d)
  y : Residual k r c
  z : Residual m r d
  h : Recorded p y a z

def encoded (M : ℕ) (W : Fin k → ℕ) : Reg M :=
  fun i => if h : i.val < k then digit M (W ⟨i.val,h⟩ + 1) else 0

theorem encoded_at (W : Fin k → ℕ) (hW : ∀ i, W i < 2*M) (hk : k ≤ M) (i : Fin k) :
    (encoded M W (Fin.castLE hk i)).val = W i + 1 := by
  simp only [encoded,Fin.val_castLE,dif_pos i.isLt]
  exact digit_val (hW i)

theorem aligned_of_upper {u : ℕ} {p : Labels k c} {a : Labels m u}
    {e : Bool → Fin m → Fin k} (he : Upper p a e) (hk : k ≤ M) (hd : u ≤ c)
    (hc : c ≤ 2*M) (b : Bool) {W : Fin k → ℕ} {Z : Fin m → ℕ}
    (hW : ∀ i, W i < 2*M) (hZ : ∀ i, Z i < u)
    (hz : ∀ i, W (e b i) = Z i) (hl : ∀ i, u ≤ row p b i → W i = row p b i) :
    Aligned (digit M u) (encoded M Z) (sparse M u p b) (encoded M W) := by
  let f := Fin.castLE hk ∘ e b
  let lo := sparse M u p b
  have hf : StrictMono f := fun _ _ hij => he.mono b hij
  have hzero (j : Fin m) : lo (f j) = 0 := by
    apply Fin.ext
    have hh := (he.kept b (e b j)).mp (Set.mem_range_self j)
    exact (sparse_at p u b hk hc _).trans (if_neg hh.not_ge)
  have hfront (j : Fin m) (i : Fin M) (hi : i < f j) (h0 : lo i = 0) : i ∈ Set.range f := by
    let l : Fin k := ⟨i.val,(show i.val < (e b j).val from hi).trans (e b j).isLt⟩
    have hlt : row p b l < u := by
      have h' := sparse_at p u b hk hc l
      change (lo i).val = _ at h'
      rw [h0,Fin.val_zero] at h'
      split at h' <;> omega
    obtain ⟨q,hq⟩ := (he.kept b l).mpr hlt
    exact ⟨q,congrArg (Fin.castLE hk) hq⟩
  have hs := stable_slot lo f hf hzero hfront
  have hpad (i : Fin M) (hx : i ∉ Set.range f) : encoded M Z ((Tuple.sort lo).symm i) = 0 := by
    have hlt : ¬((Tuple.sort lo).symm i).val < m := by
      intro hh
      let l : Fin m := ⟨_,hh⟩
      exact hx ⟨l,(Tuple.sort lo).symm.injective (Fin.ext (hs l))⟩
    simp only [encoded,dif_neg hlt]
  have hcut : (digit M u).val = u := digit_val (by omega)
  intro i
  by_cases hx : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hx
    have ht : (encoded M W (f j)).val = Z j + 1 := by
      rw [show f j = Fin.castLE hk (e b j) from rfl,encoded_at W hW hk]
      rw [hz]
    have hsmall := hZ j
    left
    refine ⟨hzero j,?_,?_⟩
    · change (encoded M W (f j)).val ≤ (digit M u).val
      omega
    · apply Fin.ext
      rw [ht]
      change _ = (encoded M Z ((Tuple.sort lo).symm (f j))).val
      have hm : m ≤ M := by simpa using Fintype.card_le_of_injective f hf.injective
      have hrank : (Tuple.sort lo).symm (f j) = Fin.castLE hm j := Fin.ext (hs j)
      rw [hrank,encoded_at Z (fun l => (hZ l).trans_le (hd.trans hc)) hm]
  by_cases hi : i.val < k
  · let l : Fin k := ⟨i.val,hi⟩
    have hge : u ≤ row p b l := by
      by_contra! hlt
      obtain ⟨q,hq⟩ := (he.kept b l).mpr hlt
      exact hx ⟨q,congrArg (Fin.castLE hk) hq⟩
    have ht := sparse_at p u b hk hc l
    rw [if_pos hge] at ht
    right
    refine ⟨?_,?_,hpad i hx⟩
    · change (digit M u).val < (sparse M u p b (Fin.castLE hk l)).val
      rw [hcut,ht]
      omega
    · apply Fin.ext
      change (encoded M W (Fin.castLE hk l)).val = (sparse M u p b (Fin.castLE hk l)).val
      rw [encoded_at W hW hk,ht]
      rw [hl l hge]
  · have h₀ : lo i = 0 := by simp only [lo,sparse,dif_neg hi]
    have hw : encoded M W i = 0 := by simp only [encoded,dif_neg hi]
    exact Or.inl ⟨h₀,hw.le.trans (Fin.zero_le _),hw.trans (hpad i hx).symm⟩

theorem aligned {p : Labels k (r+c)} {a : Labels m (r+d)}
    {y : Residual k r c} {z : Residual m r d} (h : Recorded p y a z)
    (hk : k ≤ M) (hd : d ≤ c) (hc : r+c ≤ 2*M) (b : Bool) :
    Aligned (digit M (r+d)) (stream M z b) (sparse M (r+d) p b) (stream M y b) := by
  obtain ⟨e,he,hz,hl⟩ := h
  exact aligned_of_upper he hk (by omega) hc b (W := value y b) (Z := value z b)
    (fun i => (value_lt y b i).trans_le hc) (value_lt z b)
    (fun j => by simp only [value,hz]) (fun i hi => by
      simp only [value,hl b i hi,Sum.elim_inr]
      omega)

def path (M : ℕ) (p : Labels k c) (b : Bool) : Reg M :=
  encoded M (row p b)

def paths (M : ℕ) (p : Labels k c) : Reg M × Reg M := (path M p false,path M p true)

theorem aligned_rows {u : ℕ} {p : Labels k c} {a : Labels m u}
    {e : Bool → Fin m → Fin k} (he : Upper p a e) (hk : k ≤ M) (hd : u ≤ c)
    (hc : c ≤ 2*M) (b : Bool) :
    Aligned (digit M u) (path M a b) (sparse M u p b) (path M p b) :=
  aligned_of_upper he hk hd hc b (W := row p b) (Z := row a b)
    (fun i => (row_lt p b i).trans_le hc) (row_lt a b) (he.rows b) (fun _ _ => rfl)

end FourierSchur.AppendRoute

end

/-! # Algorithm 5.2. Clean insertion of the lower rows

The same circuit acts on all valid branches of both tableaux, with
variable numbers of retained steps. Stable routing uses the sparse lower
rows as keys. The backward circuit recomputes these keys by thresholding
the merged stream and sorts the remaining upper records back into time
order. The reversible compiler then clears all temporary registers.
-/
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.AppendRoute
open BitCircuit RoutingCircuit NandCompiler
open LinearOccupationSort (front back)
variable {X A : Type} [Encoding A] {r d c M : ℕ}

theorem branch_gate {x : X → A} {v a b : X → Digit M} (u : Digit M)
    (hv : From x v 0) (ha : From x a 2) (hb : From x b 2) :
    From x (fun i => if u < v i then a i else b i) (branch M) := by
  have hf := (hv.pair (LabelRankBits.const x u)).map
    (show HasCost _ _ from fin_compare (2*M+1))
  have hs := (hf.pair (ha.pair hb)).map (RoutingCircuit.select _)
  simp only [decide_eq_true_eq] at hs
  refine hs.weaken ?_
  change 0+2+(4*size M+5)+(2+2)+size M*3 ≤ _
  unfold branch
  omega

theorem put_gate (hM : 0 < M) (hi lo : X → Reg M) :
    From (fun i => (hi i,lo i)) (fun i => put (hi i) (lo i)) (charge M) := by
  let x := fun i => (hi i ∘ (Tuple.sort (lo i)).symm,lo i)
  have h : From (fun i => (hi i,lo i)) x (front M (size M) (size M) + back M (size M)) :=
    (RefineSort.undo hM (fin_compare _) lo hi).pair (From.self _).snd
  have g : From x (fun i => put (hi i) (lo i)) (M*branch M) := by
    apply From.tab
    intro j
    have f := From.self x
    exact branch_gate 0 (f.snd.get j) ((f.snd.get j).weaken (Nat.zero_le _))
      ((f.fst.get j).weaken (Nat.zero_le _))
  exact (h.trans g).weaken (by have := budget hM; omega)

theorem bottom_gate (u : Digit M) (v : X → Reg M) :
    From v (fun i => bottom u (v i)) (M*branch M) := by
  apply From.tab
  intro j
  have h := (From.self v).get j
  exact branch_gate u h (h.weaken (Nat.zero_le _)) (LabelRankBits.const v 0)

theorem middle_gate (u : Digit M) (v : X → Reg M) :
    From v (fun i => middle u (v i)) (M*branch M) := by
  apply From.tab
  intro j
  have h := (From.self v).get j
  exact branch_gate u h (LabelRankBits.const v 0) (h.weaken (Nat.zero_le _))

theorem recover_gate (hM : 0 < M) (u : Digit M) (v : X → Reg M) :
    From v (fun i => recover u (v i)) (charge M) := by
  have h := (middle_gate u v).pair (bottom_gate u v)
  have g : From (fun i => (middle u (v i),bottom u (v i)))
      (fun i => recover u (v i)) (front M (size M) (size M)) :=
    RefineSort.pass hM (fin_compare _) (fun i => bottom u (v i)) (fun i => middle u (v i))
  exact (h.trans g).weaken (by have := budget hM; omega)

variable {hi lo v : X → Reg M} {u : Digit M}

theorem forward (hM : 0 < M) (h : ∀ i, Aligned u (hi i) (lo i) (v i)) :
    From (fun i => (hi i,lo i)) v (charge M) := by
  have he : (fun i => put (hi i) (lo i)) = v := funext fun i => (h i).put_eq
  exact he ▸ put_gate hM hi lo

theorem backward_hi (hM : 0 < M) (h : ∀ i, Aligned u (hi i) (lo i) (v i)) :
    From v hi (charge M) := by
  have he : (fun i => recover u (v i)) = hi := funext fun i => (h i).recover_eq
  exact he ▸ recover_gate hM u v

theorem backward_lo (hM : 0 < M) (h : ∀ i, Aligned u (hi i) (lo i) (v i)) :
    From v lo (charge M) := by
  have he : (fun i => bottom u (v i)) = lo := funext fun i => (h i).bottom_eq
  rw [← he]
  exact (bottom_gate u v).weaken (by have := budget hM; omega)

theorem reach_pair (hM : 0 < M) {hi lo v : X → Reg M × Reg M}
    (h : ∀ i, Aligned u (hi i).1 (lo i).1 (v i).1)
    (g : ∀ i, Aligned u (hi i).2 (lo i).2 (v i).2) :
    Reach (fun i => ket (code (hi i,lo i))) (fun i => ket (code (v i))) (fee M) := by
  have a := From.self (fun i => (hi i,lo i))
  have f : From (fun i => (hi i,lo i)) v (charge M + charge M) := by
    have fh := (a.fst.fst.pair a.snd.fst).trans (forward hM h)
    have fg := (a.fst.snd.pair a.snd.snd).trans (forward hM g)
    simp only [Nat.zero_add] at fh fg
    exact fh.pair fg
  have b := From.self v
  have inv : From v (fun i => (hi i,lo i)) ((charge M + charge M)+(charge M + charge M)) := by
    have h₁ := b.fst.trans (backward_hi hM h)
    have h₂ := b.snd.trans (backward_hi hM g)
    have h₃ := b.fst.trans (backward_lo hM h)
    have h₄ := b.snd.trans (backward_lo hM g)
    simp only [Nat.zero_add] at h₁ h₂ h₃ h₄
    exact (h₁.pair h₂).pair (h₃.pair h₄)
  refine (Reach.of_from f inv).mono ?_
  simp only [Reg,width_product,width_function,Fintype.card_fin]
  exact bill_le M

theorem reach (hM : 0 < M) (hd : d ≤ c) (hc : r+c ≤ 2*M) :
    Reach (fun i : Entry M r d c => ket (code (residual M i.z,lower M (r+d) i.p)))
      (fun i => ket (code (residual M i.y))) (fee M) := by
  exact reach_pair (u := digit M (r+d)) (hi := fun i : Entry M r d c => residual M i.z)
    (lo := fun i => lower M (r+d) i.p) (v := fun i => residual M i.y) hM
    (fun i => aligned i.h i.hk hd hc false) (fun i => aligned i.h i.hk hd hc true)

open HeckeEncoding
open CutInsert (Upper)

structure Split (M u c : ℕ) where
  k : ℕ
  m : ℕ
  hk : k ≤ M
  p : Labels k c
  a : Labels m u
  e : Bool → Fin m → Fin k
  h : Upper p a e

theorem split_rows {a : ℕ} (hM : 0 < M) (ha : a ≤ c) (hc : c ≤ 2*M) :
    Reach (fun i : Split M a c => ket (code (paths M i.p)))
      (fun i => ket (code (paths M i.a,lower M a i.p))) (fee M) := by
  exact (reach_pair (u := digit M a) (hi := fun i : Split M a c => paths M i.a)
    (lo := fun i => lower M a i.p) (v := fun i => paths M i.p) hM
    (fun i => aligned_rows i.h i.hk ha hc false)
    (fun i => aligned_rows i.h i.hk ha hc true)).symm

theorem split_entry (hM : 0 < M) (hd : d ≤ c) (hc : r+c ≤ 2*M) :
    Reach (fun i : Entry M r d c => ket (code (paths M i.p)))
      (fun i => ket (code (paths M i.a,lower M (r+d) i.p))) (fee M) := by
  exact (split_rows hM (Nat.add_le_add_left hd r) hc).reindex
    (fun i : Entry M r d c => ⟨i.k,i.m,i.hk,i.p,i.a,i.h.choose,i.h.choose_spec.1⟩)

end FourierSchur.AppendRoute

end
end

-- Cut Law Layers
section

/-! # Iterating deletion, splitting and reinsertion on the coherent length register -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeFactor (U)
open AlphabetMask (low)
open CutInsert (Family V V_of_A)
variable {k r d Δ M : ℕ} {t : ℝ}

/-- Append h lower rows to a split leaving d residual upper rows.
Each step removes its own bottom row, preserves both position sets and
inserts at exactly those positions. -/
def append (t : ℝ) (r d : ℕ) : (h : ℕ) → Family r (d+h)
  | 0 => fun k => U (low r d) k t
  | h+1 => fun k => V_of_A k r (d+h) (append t r d h)

theorem append_step (t : ℝ) (r d h k : ℕ) :
    append t r d (h+1) k = V_of_A k r (d+h) (append t r d h) := rfl

theorem append_entry {h m : ℕ}
    {p : HeckeEncoding.Labels k (r+(d+h)+1)} {y : HeckeSplit.Residual k r (d+h+1)}
    {a : HeckeEncoding.Labels m (r+(d+h))} {z : HeckeSplit.Residual m r (d+h)}
    (hins : CutRatioDelete.Inserts p y a z) :
    append t r d (h+1) k y p = append t r d h m z a :=
  CutInsert.V_of_A_apply (append t r d h) hins

/-- A uniform estimate for each new row, across every input length. -/
def Uniform (t : ℝ) (r Δ M : ℕ) : Prop :=
  ∀ d k, 2*Δ ≤ d → r+d ≤ 2*M → k ≤ M →
    ‖act (U (low r (d+1)) k t) - act (V k r d t)‖ ≤ (cost M:ℝ) * scale t Δ

set_option maxHeartbeats 800000 in
theorem iterate_bound (hs : Uniform t r Δ M) (hd : 2*Δ ≤ d) (h : ℕ)
    (hh : r+(d+h) ≤ 2*M) (hk : k ≤ M) :
    ‖act (U (low r (d+h)) k t) - act (append t r d h k)‖ ≤
      (h:ℝ) * ((cost M:ℝ) * scale t Δ) := by
  induction h generalizing k with
  | zero => simp [append]
  | succ h ih =>
    rw [append_step]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (act (V k r (d+h) t)) _).trans
    have he (z : ℝ) : ((h+1:ℕ):ℝ) * z = z + (h:ℝ)*z := by push_cast; ring
    rw [he]
    apply add_le_add (hs (d+h) k (by omega) (by omega) hk)
    rw [← act_sub]
    apply CutInsert.norm_sub k r (d+h) (fun m => U (low r (d+h)) m t) (append t r d h)
    intro m hm
    change ‖act (U (low r (d+h)) m t - append t r d h m)‖ ≤ _
    rw [act_sub]
    exact ih (by omega) (hm.trans hk)

def full (M w r d h : ℕ) (t : ℝ) :=
  act (boundedInput M w (r:=r) (d:=d+h) (fun k => U (low r (d+h)) k t))

def inserted (M w r d h : ℕ) (t : ℝ) :=
  act (boundedInput M w (append t r d h))

theorem inserted_error (ht : 1 < t) (hs : Uniform t r Δ M) (hd : 2*Δ ≤ d)
    (h : ℕ) (hh : r+(d+h) ≤ 2*M) (w : ℕ) :
    ‖full M w r d h t - inserted M w r d h t‖ ≤
      (2*(M:ℝ)) * ((cost M:ℝ) * scale t Δ) := by
  have hn := scale_nonneg ht Δ
  unfold full inserted
  refine boundedInput_bound _ _ _ (by positivity) ?_
  intro m hm
  exact (iterate_bound hs hd h hh hm).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h ≤ 2*M)) (by positivity))

theorem component_bound (ht : 1 < t) (hΔ : 1 ≤ Δ)
    (hu : 8*Δ ≤ r + 2*Δ) (M w : ℕ) :
    ‖CutWidth.component (low r (2*Δ)) M w t‖ ≤ ((M:ℝ)+1) * scale t Δ := by
  have hq := q_lt ht
  have he := CutWidth.width_squared _ (low_order r (2*Δ)) ht (by omega) (by omega) M w
  have h : (t⁻¹^2)^((r+2*Δ+3)/4) ≤ (t⁻¹^2)^Δ / (1-t⁻¹^2) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    exact (mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _)
      (sub_le_self _ (sq_nonneg _))).trans
      (pow_le_pow_of_le_one (sq_nonneg _) hq.le (by omega))
  unfold scale
  rw [← RowCut.row_exponent ht]
  apply RowCut.coarse_root M
  · exact he.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  · exact div_nonneg (pow_nonneg (sq_nonneg _) _) (sub_nonneg.mpr hq.le)

def polynomial (M : ℕ) : ℕ := 2*M*cost M + M + 1

theorem combine (ht : 1 < t) (hs : Uniform t r Δ M) (hΔ : 1 ≤ Δ)
    (hu : 8*Δ ≤ r+2*Δ) (h : ℕ) (hh : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    ‖full M w r (2*Δ) h t - inserted M w r (2*Δ) h t‖ +
      ‖CutWidth.component (low r (2*Δ)) M w t‖ ≤
      (polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) := by
  apply (add_le_add (inserted_error ht hs le_rfl h hh w) (component_bound ht hΔ hu M w)).trans_eq
  unfold scale polynomial
  push_cast
  ring

end FourierSchur.CutLaw

end
end

-- Init Array
section

/-! # Algorithm 5.3. Computing the live digit bounds and stripping the workspace -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitArray
open Model BitCircuit RoutingCircuit NandCompiler InitLayout InitPacking InitUniform
open RoutingRecord (Word)
open GateBounds (bits)
open SchurFront (from_const from_congr)

variable {M d b : ℕ} {X A : Type} [Encoding A] {u : X → A}

def lineCost (M d : ℕ) := 4*bits (M+1)+20+3*w d

theorem set_bound {k : X → Fin (M+1)} (hk : From u k 0) (d : ℕ) (i : Fin M)
    {y : X → Word (w d)} (hy : From u y 2) (b : ℕ) :
    From u (fun x => row (m b) (boundDigit d (k x) i) (y x)) (lineCost M d) := by
  have htest := (hk.pair (from_const u i.castSucc)).map
    (show HasCost _ _ from fin_compare (M+1))
  have hb := (htest.pair ((from_const u (Fin.ofNat (2^w d) (d-1))).pair
    (from_const u (0 : Word (w d))))).map (RoutingCircuit.select (Word (w d)))
  have hc := (hb.pair hy).map (row_cost (w d) (m b))
  rw [SortedJoin.width_word] at hc
  refine from_congr (hc.weaken (by unfold lineCost bits; omega)) ?_
  intro x
  simp only [boundDigit,decide_eq_true_eq]
  rfl

abbrev Carrier (M d b : ℕ) := Data M × Digits M d b
abbrev Values (M d : ℕ) := Data M × (Fin M → Word (w d))

def first (d b : ℕ) (z : Index M) : Carrier M d b := (data z,start d b z.1)
def last (b : ℕ) (z : Sample M d) : Carrier M d b := (data z.1,dest b z.1.1 z.2)
def digits (z : Sample M d) : Values M d := (data z.1,value z.1.1 z.2)

theorem batch {k : X → Fin (M+1)} (hk : From u k 0) (d b : ℕ)
    {y : X → Fin M → Word (w d)} (hy : From u y 2) :
    From u (fun x i => row (m b) (boundDigit d (k x) i) (y x i)) (M*lineCost M d) :=
  From.tab (fun i => set_bound hk d i (hy.get i) b)

theorem attach {L R : Type} [Encoding L] [Encoding R] {x : X → L} {y : X → R} {s : ℕ}
    (hx : From u x 0) (hy : From u y s) : From u (fun z => (x z,y z)) s := by
  simpa only [Nat.zero_add] using hx.pair hy

theorem enter (M d b : ℕ) :
    From (@data M) (first d b) (M * lineCost M d) := by
  have hu := From.self (@data M)
  have hh := batch hu.fst d b (from_const (@data M) (fun _ : Fin M => (0 : Word (w d))))
  have h := attach hu hh
  exact from_congr h (fun _ => rfl)

theorem exit (M d b : ℕ) :
    From (last (M:=M) (d:=d) b) digits 0 := by
  have hu := From.self (last (M:=M) (d:=d) b)
  refine hu.fst.pair (From.wires fun i => ?_)
  have hh := ((hu.snd.get i).map (Fisher.unroll_cost (w d) (m b))).snd
  refine from_congr hh ?_
  intro x
  simp only [last,dest,unroll_row]

theorem restore (M d b : ℕ) :
    From (@digits M d) (last b) (M * lineCost M d) := by
  have hu := From.self (@digits M d)
  have hh := batch hu.fst.fst d b (hu.snd.weaken (by decide))
  have h := attach hu.fst hh
  exact from_congr h (fun _ => rfl)

def cost (M d b : ℕ) :=
  192*(M*lineCost M d) + 3*(width (Carrier M d b)+width (Values M d))

theorem prepare (M d b : ℕ) :
    Reach (fun z : Index M => ket (code (data z)))
      (fun z => ket (join (code (data z)) (code (start d b z.1))))
      (cost M d b) := by
  have h := Reach.of_from (enter M d b)
    (show From (first (M:=M) d b) data 0 from (From.self _).fst)
  simp only [first,GridFlagAux.code_pair] at h
  refine h.mono ?_
  have hw : width (Values M d) = width (Data M) + width (Fin M → Word (w d)) := rfl
  change 192*(M*lineCost M d + 0)+3*(width (Data M)+width (Carrier M d b)) ≤ _
  unfold cost
  omega

theorem unroll (M d b : ℕ) :
    Reach (fun z : Sample M d => ket (join (code (data z.1)) (code (dest b z.1.1 z.2))))
      (fun z => ket (code (digits z))) (cost M d b) := by
  have h := Reach.of_from (exit M d b) (restore M d b)
  simp only [last,GridFlagAux.code_pair,Nat.zero_add] at h
  exact h

end FourierSchur.InitArray

end
end

-- Init Flatten
section

/-! # Lemma 5.3. Removing both auxiliary alphabets

The length, flag and collision witness are retained exactly. All inactive
word coordinates become zero, including in the collision branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.InitFlatten
open Model NandCompiler BitCircuit RoutingCircuit SchurFront
open Tableaux (Word)
open FisherParallel (Raw)
open GateBounds (bits)
open InitPacking (Out)
variable {M d : ℕ}

abbrev Output (M d : ℕ) :=
  Fin (M+1) × Word M d × Word M d × Bool × CosetRoute.V M

def words (hd : 2 ≤ d) (i : Fin (M+1)) :
    InitFlag.Register i.val d → Word M d × Word M d × Bool × CosetRoute.V M
  | .inl (y,x) => (zeroWord hd i y,zeroWord hd i x,false,fun _ => 0)
  | .inr (g,y,x) => (zeroWord hd i y,zeroWord hd i x,true,
      CosetCode.images (CosetPad.perm (Nat.le_of_lt_succ i.isLt) g))

def frame (hd : 2 ≤ d) (z : Out M d) : Output M d := (z.1,words hd z.1 z.2)

def firstWord (z : Out M d) : VarWord M d :=
  ⟨z.1,z.2.elim Prod.fst (fun t => t.2.1)⟩

def secondWord (z : Out M d) : VarWord M d :=
  ⟨z.1,z.2.elim Prod.snd (fun t => t.2.2)⟩

abbrev Fields (M d : ℕ) := Fin M → Raw (bits d)
abbrev Pack (M d : ℕ) := Fin (M+1) × Fields M d × Fields M d × Bool × CosetRoute.V M

def expand (z : Out M d) : Pack M (d+M) :=
  (z.1,(tailRow (firstWord z)).2,(tailRow (secondWord z)).2,(InitPacking.frame z).2.2.2)

def compact (hd : 2 ≤ d) (z : Out M d) : Pack M d :=
  (z.1,(zerosRow hd (firstWord z)).2,(zerosRow hd (secondWord z)).2,(InitPacking.frame z).2.2.2)

theorem expand_code (z : Out M d) :
    code (expand z) = code (InitPacking.frame z) := by
  rcases z with ⟨i,(⟨y,x⟩|⟨g,y,x⟩)⟩ <;> rfl

theorem compact_code (hd : 2 ≤ d) (z : Out M d) :
    code (compact hd z) = code (frame hd z) := by
  rcases z with ⟨i,(⟨y,x⟩|⟨g,y,x⟩)⟩ <;> rfl

def cost (M d : ℕ) := M*recordCost M (bits d) + M*recordCost M (bits d)

theorem forward (M d : ℕ) (hd : 2 ≤ d) :
    From (@expand M d) (compact hd) (cost M d) := by
  have h := From.self (@expand M d)
  have h₁ := (h.fst.pair h.snd.fst).trans ((erase_tail M d hd).restrict firstWord)
  have h₂ := (h.fst.pair h.snd.snd.fst).trans ((erase_tail M d hd).restrict secondWord)
  exact (h.fst.pair (h₁.snd.pair (h₂.snd.pair h.snd.snd.snd))).weaken (by unfold cost; omega)

theorem backward (M d : ℕ) (hd : 2 ≤ d) :
    From (@compact M d hd) expand (cost M (d+M)) := by
  have h := From.self (@compact M d hd)
  have h₁ := (h.fst.pair h.snd.fst).trans ((insert_tail M d hd).restrict firstWord)
  have h₂ := (h.fst.pair h.snd.snd.fst).trans ((insert_tail M d hd).restrict secondWord)
  exact (h.fst.pair (h₁.snd.pair (h₂.snd.pair h.snd.snd.snd))).weaken (by unfold cost; omega)

theorem frame_injective (hd : 2 ≤ d) : Function.Injective (@frame M d hd) := by
  obtain ⟨f,_,hf⟩ := backward M d hd
  intro z w h
  have he : compact hd z = compact hd w := Encoding.inj (by
    change code (compact hd z) = code (compact hd w)
    rw [compact_code,compact_code,h])
  apply InitPacking.frame_injective
  apply Encoding.inj
  change code (InitPacking.frame z) = code (InitPacking.frame w)
  rw [← expand_code,← expand_code,← hf z,← hf w,he]

def encoding (M d : ℕ) (hd : 2 ≤ d) :
    Out M d ↪ Bits (width (Fin (M+1) × Word M d × Word M d × Bool × CosetRoute.V M)) :=
  ⟨fun z => code (frame hd z),fun _ _ e => frame_injective hd (Encoding.inj e)⟩

theorem pack_width (M d : ℕ) :
    width (Pack M d) = bits (M+1)+(M*bits d+(M*bits d+(1+CosetCode.m M))) := by
  have he : width (Fields M d) = M*bits d := by
    rw [width_function,Fintype.card_fin]
    rfl
  rw [width_product,width_product,width_product,width_product,he]
  rfl

def budget (M d : ℕ) :=
  192*(cost M d + cost M (d+M)) + 3*(width (Pack M (d+M)) + width (Pack M d))

theorem convert (M d : ℕ) (_hm : 2 ≤ M) (hd : 2 ≤ d) :
    Reach (fun z => ket (InitPacking.enc M d z))
      (fun z => ket (encoding M d hd z)) (budget M d) := by
  have h := Reach.of_from (forward M d hd) (backward M d hd)
  simp only [expand_code,compact_code] at h
  exact h

theorem bounded (M d : ℕ) (hm : 2 ≤ M) (hd : 2 ≤ d) :
    budget M d ≤ 1000000*M*(Nat.clog 2 (d+M)+1) := by
  have h₁ : bits (M+1) ≤ bits (d+M) := Nat.clog_mono_right 2 (by omega)
  have h₂ : bits d ≤ bits (d+M) := Nat.clog_mono_right 2 (by omega)
  have h₃ := Nat.mul_le_mul_left M h₁
  have h₄ := Nat.mul_le_mul_left M h₂
  have h₅ : bits (M+1) ≤ M*bits (M+1) := Nat.le_mul_of_pos_left _ (by omega)
  have h₆ := CosetFrame.source_width M
  rw [budget,pack_width,pack_width]
  unfold cost recordCost
  change _ ≤ 1000000*M*(bits (d+M)+1)
  nlinarith only [hm,h₃,h₄,h₅,h₆,Nat.zero_le (M*bits (d+M))]

end FourierSchur.InitFlatten

end
end

-- Init Promise
section

/-! # Lemma 5.3. Common coefficients at every alphabet on the Fourier support -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitPromise
open Tableaux Matrix InitLayout HeckePermutation
open InitCoherent (Inputs Length)
open HeckeEncoding (Labels)
open GateBounds (qft)
open YoungForm (young)

variable {M k d r v j B : ℕ} {L : ℝ}

def support (r v : ℕ) (x : Input M) : Prop :=
  ∀ l : GateBounds.Pairs M, (r < height l.2.1 ∨ v < width l.2.1) → qft young x.val l = 0

def restrict (M r : ℕ) : Matrix (Inputs M r) (Index M) ℂ :=
  blockDiagonal' fun i : Length M => Q i.val r

def coeff (r : ℕ) (x : Input M) := restrict M r *ᵥ x.val

theorem rows (M r : ℕ) : restrict M r * (restrict M r)ᴴ = 1 := by
  rw [restrict,blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
  simp_rw [Q_rows]
  exact blockDiagonal'_one

theorem value (x : Input M) (l : Inputs M r) :
    coeff r x l = qft young x.val ⟨l.1,includeLabel l.2⟩ := by
  obtain ⟨i,p⟩ := l
  rw [coeff,restrict,Coherent.block_action,← Coherent.transform_apply,
    Coherent.transform,Coherent.block_action]
  rfl

theorem narrow {x : Input M} (h : support r v x) (l : Inputs M r)
    (hw : v < width l.2.1.val) : coeff r x l = 0 :=
  (value x l).trans (h _ (Or.inr hw))

theorem recover {x : Input M} (h : support r v x) :
    (restrict M r)ᴴ *ᵥ coeff r x = x.val := by
  have e := Coherent.inverse_qft x.val
  rw [← Coherent.adjoint_apply] at e
  refine Eq.trans ?_ e
  funext ⟨i,g⟩
  rw [restrict,blockDiagonal'_conjTranspose,Coherent.block_action,
    Coherent.transform,blockDiagonal'_conjTranspose,Coherent.block_action]
  refine Fintype.sum_of_injective includeLabel include_injective _ _ ?_ ?_
  · intro p hp
    have hh : r < height p.1 := lt_of_not_ge (fun hu => hp ⟨⟨⟨p.1,hu⟩,p.2⟩,rfl⟩)
    rw [h _ (Or.inl hh),mul_zero]
  · intro l
    rw [value]
    rfl

theorem norm {x : Input M} (h : support r v x) :
    ‖WithLp.toLp 2 (coeff r x)‖ = 1 := by
  have he := Orthogonality.norm_mulVec (restrict M r)ᴴ
    (by rw [conjTranspose_conjTranspose,rows]) (coeff r x)
  rw [recover h,x.property] at he
  exact he.symm

theorem common (k : ℕ) (hd : r ≤ d) :
    V k d * (Q k r)ᴴ = InitHalving.block hd 1 := by
  ext i l
  exact congrArg (fun A => A i (InitHalving.jump hd l)) (V_Fourier k d)

def clean (M : ℕ) (hd : r ≤ d) : Matrix (InitPacking.Out M d) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => InitFlag.clean (InitHalving.block (k:=i.val) hd 1)

theorem coefficients {x : Input M} (h : support r v x) (hd : r ≤ d) :
    InitCoherent.target M d *ᵥ x.val = clean M hd *ᵥ coeff r x := by
  have he : InitCoherent.target M d * (restrict M r)ᴴ = clean M hd := by
    rw [InitCoherent.target,restrict,blockDiagonal'_conjTranspose,← blockDiagonal'_mul,clean]
    exact congrArg blockDiagonal' (funext fun i : Length M => by
      rw [← InitFlag.clean_mul, common i.val hd])
  rw [← he,← Matrix.mulVec_mulVec,recover h]

theorem halving {x : Input M} (h : support r v x) (hb : 1 ≤ B) (hj : 0 < j)
    (hr : r + Encoding.up r B ≤ j) (hl : 0 < L) :
    let hd : r ≤ j := by omega
    let D := InitCoherent.nextStage M hd -
      InitCoherent.halve M hd (InitDecay.parameter B j L)
    ‖WithLp.toLp 2 (D *ᵥ coeff r x)‖^2 ≤ 2 * (M * Real.exp (-2*Real.pi*L^2)) := by
  intro hd D
  have he := D.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 (coeff r x))
  rw [norm h,mul_one] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (InitCoherent.halving M hb hj hr hl)

end FourierSchur.InitPromise

end
end

-- Init Scatter
section

/-! # Algorithm 5.3. The image list, flag and two physical letter registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitScatter
open Model NandCompiler BitCircuit RoutingCircuit InitLayout InitPacking
open Tableaux (Word Perm)

variable {M d : ℕ}

def live (q : Sample M d) : Perm M × Word M (d+M) :=
  (CosetPad.perm (Nat.le_of_lt_succ q.1.1.isLt) q.1.2,(padded q).2)

theorem payload_eq (q : Sample M d) :
    InitRoute.payload (live q).1 (live q).2 = (frame (addr q)).2 := by
  obtain ⟨⟨i,g⟩,x⟩ := q
  let h := Nat.le_of_lt_succ i.isLt
  have he : CosetPad.pad h x ∘ ((CosetPad.perm h g)⁻¹ : Perm M) =
      CosetPad.pad h (InitSlots.move g x) := CosetPad.pad_move h x g
  by_cases hx : Function.Injective x
  · simp only [InitRoute.payload,live,padded,frame,addr,InitFlag.label,
      collision,he,hx,if_true,not_true_eq_false,decide_false,words]
  · simp only [InitRoute.payload,live,padded,frame,addr,InitFlag.label,
      collision,he,hx,if_false,not_false_eq_true,decide_true,words]

def finish (q : Sample M d) : Output M d := frame (addr q)

theorem forward (hm : 2 ≤ M) (hd : 2 ≤ d) :
    From (@padded M d) finish (InitRoute.budget M (d+M)) := by
  have hu := From.self (@padded M d)
  have h := (hu.fst.snd.pair hu.snd).trans
    ((InitRoute.forward hm (show 2 ≤ d+M by omega)).restrict live)
  refine SparseLookup.from_eq ((hu.fst.fst.pair h).weaken (by omega)) ?_
  intro q
  exact Prod.ext rfl (payload_eq q)

theorem backward (hm : 2 ≤ M) (hd : 2 ≤ d) :
    From (@finish M d) padded (InitRoute.budget M (d+M)) := by
  have hu := From.self (@finish M d)
  have hf : From (@finish M d)
      (fun q => InitRoute.payload (live q).1 (live q).2) 0 :=
    SparseLookup.from_eq hu.snd (fun q => (payload_eq q).symm)
  have hv := hf.trans ((InitRoute.backward hm (show 2 ≤ d+M by omega)).restrict live)
  have hh := From.self (fun q : Sample M d =>
    (q.1.1,CosetCode.images (live q).1,(live q).2))
  have hp := (hu.fst.pair hv).trans ((hh.fst.pair hh.snd.fst).pair hh.snd.snd)
  exact hp.weaken (by omega)

def cost (M d : ℕ) := 192 * (InitRoute.budget M (d+M) + InitRoute.budget M (d+M)) +
  3*(width (Wide M d) + width (Output M d))

theorem scatter (hm : 2 ≤ M) (hd : 2 ≤ d) :
    Reach (fun q : Sample M d => ket (code (padded q)))
      (fun q => ket (code (frame (addr q)))) (cost M d) :=
  Reach.of_from (forward hm hd) (backward hm hd)

end FourierSchur.InitScatter

end
end

-- Interaction Layer Width Bits
section

/-! The mask tests are shift, parity and end-of-word comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset PrefixCoordinates QueryRotation QueryCapacity DyadicPrefix
open InteractionLayerLedger.Comb (Dyadic)
variable {k n t : ℕ} {r : Row (Sites k)} (h : Dyadic r t) (hl : r.n ≤ 2^n)

/-- The quotient giving a chunk index before pairing. -/
def ix (t : ℕ) (a : Sites k) := a.2.val / 2^t

def live (t : ℕ) (b : Bool) (a : Sites k) :=
  a.1 = b ∧ (2*(ix t a / 2)+1)*2^t < k

theorem mem_blocks (P : Fin (2^n) → Sites k → ℂ) (j : Fin (2^n)) (a : Sites k) :
    a ∈ blocks P j ↔ P j a ≠ 0 :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem active_iff {m : ℕ} (A : Fin m → Finset (Sites k)) (a : Sites k) :
    active A a ≠ 0 ↔ ∃ i, a ∈ A i := by
  unfold active
  split <;> simp_all

theorem nz (p : Prop) [Decidable p] (a : ℂ) :
    (if p then a else 0) ≠ 0 ↔ p ∧ a ≠ 0 := by
  split <;> simp_all

include h
theorem live_a (a : Sites k) : (∃ i, a ∈ r.A i) ↔ live t r.b a ∧ ix t a % 2 = 0 := by
  unfold live
  rw [← h.1]
  unfold ix
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hb,he⟩ := (h.2 i a).1.mp hi
    exact ⟨⟨hb,by omega⟩,by omega⟩
  · rintro ⟨⟨hb,hq⟩,hp⟩
    exact ⟨⟨_,hq⟩,(h.2 _ a).1.mpr ⟨hb,by dsimp; omega⟩⟩

theorem live_b (a : Sites k) : (∃ i, a ∈ r.B i) ↔ live t r.b a ∧ ix t a % 2 = 1 := by
  unfold live
  rw [← h.1]
  unfold ix
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hb,he⟩ := (h.2 i a).2.mp hi
    exact ⟨⟨hb,by omega⟩,by omega⟩
  · rintro ⟨⟨hb,hq⟩,hp⟩
    exact ⟨⟨_,hq⟩,(h.2 _ a).2.mpr ⟨hb,by dsimp; omega⟩⟩

theorem live_iff (a : Sites k) : (∃ i, a ∈ r.A i ∪ r.B i) ↔ live t r.b a := by
  simp only [mem_union,exists_or,live_a h,live_b h]
  by_cases h₁ : live t r.b a
  · simp only [h₁,true_and,iff_true]
    omega
  · simp [h₁]

theorem live_address (a : Sites k) (ha : live t r.b a) :
    (label hl (fun i => r.A i ∪ r.B i) a).val = ix t a / 2 := by
  rw [h.address hl a ((live_iff h a).mpr ha),pow_succ,← Nat.div_div_eq_div_mul]
  rfl

theorem sibling_addresses (j : Fin (2^n)) (a : Sites k) :
    (a ∈ left hl r.A r.B 0 j ↔ live t r.b a ∧ ix t a = 2*j.val) ∧
    (a ∈ right hl r.A r.B 0 j ↔ live t r.b a ∧ ix t a = 2*j.val+1) := by
  simp only [left,right,mem_blocks,family,Fin.cases_zero,oneBlock,
    nz,active_iff,live_a h,live_b h]
  by_cases ha : live t r.b a
  · simp only [← Fin.val_inj,live_address h hl a ha,ha,true_and]
    omega
  · simp [ha]

theorem interval_addresses (l : Fin n) (j : Fin (2^n)) (a : Sites k) :
    (a ∈ left hl r.A r.B l.succ j ↔ live t r.b a ∧ ix t a / 2 / 2^l.val = 2*j.val) ∧
    (a ∈ right hl r.A r.B l.succ j ↔
      live t r.b a ∧ ix t a % 2 = 0 ∧ ix t a / 2 / 2^l.val = 2*j.val+1) := by
  simp only [left,right,mem_blocks,family,Fin.cases_succ,leftHalf,
    rightHalf,FourierSchur.Dyadic.p,FourierSchur.Dyadic.q,mul_ne_zero_iff,nz,active_iff,live_iff h,live_a h]
  by_cases ha : live t r.b a
  · simp [ha,live_address h hl a ha,and_comm]
  · simp [ha]

end FourierSchur.InteractionLayerAddress

end
end

-- Tensor Action Pad
section

/-! # Lemma 3.3. Restriction to active rows of the padded counts -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAction
open Tableaux TensorPad TensorCall Finset
open scoped Classical
variable {l a : ℕ}

def active (ha : 2 ≤ a) (t : T l a) : Word t.val.1.val a :=
  rows ha t.val ∘ Fin.castLE (fits t.val)

theorem count_pad [NeZero a] (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a)
    (i j : Fin a) :
    (tagcount (fits t.val) (active ha t) z).val (Sum.inl (i,j)) =
      #{b : Fin l | (tag ha t).val b = i.castSucc ∧ pad t z b = j} := by
  rw [count_apply]
  refine card_bij (fun b _ => Fin.castLE (fits t.val) b) ?_ ?_ ?_
  · intro b hb
    have h := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [tag_active ha t _ b.isLt,pad_at]
    exact ⟨congrArg Fin.castSucc h.1,h.2⟩
  · intro b _ c _ h
    exact Fin.ext (congrArg (@Fin.val l) h)
  · intro b hb
    have h := (mem_filter.mp hb).2
    have ht : b.val < t.val.1.val :=
      (tag_lt ha t b).mp (by rw [h.1]; exact i.isLt)
    let c : Fin t.val.1.val := ⟨b.val,ht⟩
    refine ⟨c,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
    · have he := h.1
      rw [tag_active ha t b ht] at he
      exact Fin.ext (congrArg (@Fin.val (a+1)) he)
    · rw [← pad_at t z c]
      exact h.2

end FourierSchur.TensorAction

end
end

-- Tensor Action Polynomial
section

/-! # Lemma 3.3. Gaussian polynomial for an arbitrary joint tensor

For each tagged word the normalizing factor separates into one factorial
per row and one per occupied mode. The substitution rule follows by
expanding a product of sums over letters without assuming row symmetry.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorAction
open Matrix Finset Tableaux ShearGatesFactors ShearEndAction ShearEndUnitary
open scoped Classical
variable {k l a : ℕ}

theorem row_total (hk : k ≤ l) (r z : Word k a) (i : Fin a) :
    ∑ j, (tagcount hk r z).val (Sum.inl (i,j)) = Shears.counts r i := by
  simp_rw [count_apply]
  have h : ((univ.filter fun b => r b = i) : Set (Fin k)).MapsTo z
      (↑(univ : Finset (Fin a))) := fun _ _ => mem_univ _
  simpa only [Shears.counts,Fintype.card_subtype,filter_filter] using
    (card_eq_sum_card_fiberwise h).symm

def factor (r : Word k a) : ℂ := Real.sqrt (∏ i, (Shears.counts r i).factorial : ℕ)

theorem factor_eq (hk : k ≤ l) (r z : Word k a) :
    factor r = (Real.sqrt (∏ j, (Shears.counts (fun b => (r b,z b)) j).factorial : ℕ) : ℂ) *
      weight hk r z := by
  let c : Fin a → Fin a → ℕ := fun i j => (tagcount hk r z).val (Sum.inl (i,j))
  have hc : (∏ i, (Shears.counts r i).factorial) =
      (∏ j, (Shears.counts (fun b => (r b,z b)) j).factorial) *
        ∏ i, Nat.multinomial univ (c i) := by
    rw [Fintype.prod_prod_type,← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    change (Shears.counts r i).factorial =
      (∏ j, (c i j).factorial) * Nat.multinomial univ (c i)
    rw [Nat.multinomial_spec,← row_total hk r z i]
  unfold factor
  rw [hc,Nat.cast_mul,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
  congr 1
  rw [Nat.cast_prod,Real.sqrt_prod _ (by intros; exact Nat.cast_nonneg _),Complex.ofReal_prod]
  rfl

def polynomial (r : Word k a) (f : Word k a → ℂ) (z : Field a) : ℂ :=
  ∑ t : Word k a, (∏ b, z (r b,t b)) * f t

theorem polynomial_action (r : Word k a) (f : Word k a → ℂ)
    (U : Matrix (Fin a) (Fin a) ℂ) (z : Field a) :
    polynomial r (SlotBlocks.tensor k U f) z = polynomial r f (FiniteShears.rows Uᵀ z) := by
  change (∑ s : Word k a, (∏ b, z (r b,s b)) *
    ∑ t : Word k a, (∏ b, U (s b) (t b)) * f t) =
    ∑ t : Word k a, (∏ b, ∑ i, U i (t b) * z (r b,i)) * f t
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum (fun b i => U i (t b) * z (r b,i)),Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem occupied_eq (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ) (z : Field a) :
    occupied (cutoff a l) (coefs a l (compress hk r f)) z =
      Shears.vacuum z * polynomial r f z / factor r := by
  unfold occupied
  rw [← Finset.sum_coe_sort]
  simp_rw [coefs_on]
  have hs := sum_compress hk r f (fun u => Shears.array (u.val ∘ Sum.inl) z)
  simp only [smul_eq_mul] at hs
  rw [hs,polynomial,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  change (f t / weight hk r t) * Shears.array (Shears.counts (fun b => (r b,t b))) z = _
  rw [Shears.array_formula,← Shears.word_monomial,factor_eq hk r t]
  ring

theorem vacuum_rows {U : Matrix (Fin a) (Fin a) ℂ}
    (hU : U ∈ unitaryGroup (Fin a) ℂ) (z : Field a) :
    Shears.vacuum (FiniteShears.rows Uᵀ z) = Shears.vacuum z := by
  have h := FiniteShears.rows_unitary (transpose_mem_unitaryGroup_iff.mpr hU) z
  unfold ShearCells.size at h
  rw [Shears.vacuum_formula,Shears.vacuum_formula,h]

theorem occupied_injective {x y : Occupation a l}
    (h : ∀ z, occupied (cutoff a l) (coefs a l x) z =
      occupied (cutoff a l) (coefs a l y) z) : x = y := by
  have he : FiniteShears.input (cutoff a l) (coefs a l x) =
      FiniteShears.input (cutoff a l) (coefs a l y) := by
    funext z
    rw [input_factor (aux a l),input_factor (aux a l),h]
  apply PiLp.ext
  intro i
  rw [← coefs_on x i,← coefs_on y i]
  exact ShearEndAction.unique he i.val i.property

theorem intertwine (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ)
    {U : Matrix (Fin a) (Fin a) ℂ} (hU : U ∈ unitaryGroup (Fin a) ℂ) :
    extended l U (compress hk r f) = compress hk r (SlotBlocks.tensor k U f) := by
  apply occupied_injective
  intro z
  rw [ShearEndJoint.substitution hU,occupied_eq,occupied_eq,polynomial_action,vacuum_rows hU]

theorem operator_apply {R : Type} [Fintype R] {p : ℕ} (hk : k ≤ l)
    (r : Word k a) (f : Word k a → ℂ)
    {U : ShearGatesWords.Block a p → Matrix (Fin a) (Fin a) ℂ}
    (x : ShearEndJoint.State R a p l) (s : R) (h : ShearGatesWords.Block a p)
    (hU : U h ∈ unitaryGroup (Fin a) ℂ) (hx : x s h = compress hk r f) :
    ShearEndJoint.operator U x s h = compress hk r (SlotBlocks.tensor k (U h) f) := by
  change extended l (U h) (x s h) = _
  rw [hx,intertwine hk r f hU]

end FourierSchur.TensorAction

end
end

-- Tensor Shear Base
section

/-! # Lemma 3.3. The externally visible Hamiltonian, tableau, and count registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control NandCompiler BitCircuit
open ShearGatesWords (Block)
open ShearEndWires (controlWidth)
open ShearEndAction (cutoff)
open ShearGatesTensor (Joint)
open ShearEndJoint (State)
open TensorCall (Header header store tag)
open TensorPad (T)
open GridFlagAux (turn)
open ShuffleLift (slot slot_block)
open LinearOccupationParallel (Labels)

variable {a l p m : ℕ} [NeZero l]

abbrev widthOut (l a p : ℕ) :=
  controlWidth a p + (width (Header l) + width (Labels (a*a)))

def encode (v : State (T l a) a p l) : Space (widthOut l a p) :=
  ∑ h : Block a p, ∑ r : T l a, ∑ u : ↥(cutoff a l),
    v r h u • ket (join (code h) (join (code (header r.val)) (code (label u))))

def embed (v : Joint (T l a) m) : Space (width (Header l) + m) :=
  ∑ r : T l a, store r.val (v r)

theorem embed_norm (v : Joint (T l a) m) : ‖embed v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [embed,UniformDigit.pythagoras]
  · simp only [LinearIsometry.norm_map,PiLp.norm_sq_eq_of_L2]
  intro i j hij
  let e := turn (flat (width (Header l)) m)
  rw [← (split e).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  change ⟪split e (slot e (tag i.val) (v i)) k,
    split e (slot e (tag j.val) (v j)) k⟫_ℂ = _
  rw [slot_block,slot_block]
  by_cases hk : k = tag i.val
  · have hne : tag i.val ≠ tag j.val := TensorCall.tag_injective.ne (fun h => hij (Subtype.ext h))
    simp [hk,hne]
  simp [hk]

theorem embed_sub (x y : Joint (T l a) m) : embed (x-y) = embed x - embed y := by
  simp only [embed,PiLp.sub_apply,map_sub,Finset.sum_sub_distrib]

theorem embed_run (c : Circuit m) (v : Joint (T l a) m) :
    run (place (turn (flat (width (Header l)) m)) c) (embed v) =
      embed (ShearGatesDecode.lift c v) := by
  rw [embed,map_sum,embed]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact ShuffleLift.slot_run _ _ _ _

end FourierSchur.TensorShear

end
end

-- Tensor Shear Labels Cost
section

/-! Section 8. Static data/auxiliary reindexing and the exact zero
extension and truncation of the two occupation widths. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TensorShear
open LabelConversion LinearOccupationParallel LinearOccupationSort
open ShearEndWires (modes order)
open RoutingCircuit BitCircuit Finset
variable {l a : ℕ}

theorem label_nat (ha : 2 ≤ a) (hl : l ≤ a^2)
    (u : ↥(ShearEndAction.cutoff a l)) (j r : Fin a) :
    (label u (slot j r)).toNat = u.val (Sum.inl (r,j)) := by
  rw [label_slot,BitVec.toNat_ofNat]
  have hu := ShearEndAction.degree _ u.property
  have hh := (single_le_sum (f:=u.val) (fun _ _ => Nat.zero_le _)
    (mem_univ (Sum.inl (r,j)))).trans (hu.trans hl)
  rw [sq] at hh
  exact Nat.mod_eq_of_lt (hh.trans_lt (TensorRows.fits _ (by positivity)))

theorem label_injective (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Function.Injective (label (a:=a) (l:=l)) := by
  intro u v h
  apply Subtype.ext
  funext i
  rcases i with ⟨r,j⟩|i
  · rw [← label_nat ha hl,← label_nat ha hl,h]
  · exact ((ShearEndAction.mem.mp u.property).2 i).trans
      ((ShearEndAction.mem.mp v.property).2 i).symm

theorem bits_le (a : ℕ) : bits (a*a) ≤ bits (modes a) := by
  apply Nat.clog_mono_right
  unfold modes
  rw [sq]
  omega

theorem forward (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a) := by
  let src := label (a:=a) (l:=l)
  unfold fee
  apply From.tab
  intro i
  cases e : order a i with
  | inl z =>
    obtain ⟨r,j⟩ := z
    have h := ((From.self src).get (slot j r)).map (ElementaryBits.zero_extend _ (bits (modes a)))
    have he (u : ↥(ShearEndAction.cutoff a l)) :
        (src u (slot j r)).setWidth (bits (modes a)) = ShearEndWires.label u.val i := by
      apply BitVec.eq_of_toNat_eq
      unfold src
      rw [BitVec.toNat_setWidth,label_nat ha hl,ShearEndWires.label,e,BitVec.toNat_ofNat]
    simp only [he] at h
    exact h.weaken (by omega)
  | inr z =>
    have he (u : ↥(ShearEndAction.cutoff a l)) :
        ShearEndWires.label u.val i = BitVec.ofNat _ 0 := by
      rw [ShearEndWires.label,e,(ShearEndAction.mem.mp u.property).2]
    simp only [he]
    exact (fixed _ _).weaken (by omega)

theorem backward (ha : 2 ≤ a) (hl : l ≤ a^2) :
    From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val)
      (label (a:=a) (l:=l)) (fee a) := by
  let src := fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val
  have h₁ : a*a ≤ modes a := by unfold modes; rw [sq]; omega
  have h₂ : bits (a*a)*2 ≤ bits (modes a)*2+2 := by have := bits_le a; omega
  refine From.weaken (From.tab ?_) (Nat.mul_le_mul h₁ h₂)
  intro i
  let j := (order a).symm (Sum.inl ((coord i).2,(coord i).1))
  have h := ((From.self src).get j).map (ElementaryBits.zero_extend _ (bits (a*a)))
  have he (u : ↥(ShearEndAction.cutoff a l)) :
      (src u j).setWidth (bits (a*a)) = label u i := by
    apply BitVec.eq_of_toNat_eq
    unfold src j
    rw [BitVec.toNat_setWidth,ShearEndWires.label_nat (by omega)
      _ ((ShearEndAction.degree _ u.property).trans hl),Equiv.apply_symm_apply,label,
      BitVec.toNat_ofNat]
  simp only [he,Nat.zero_add] at h
  exact h

theorem fee_bound : ∃ C : ℕ, ∀ a, 2 ≤ a → fee a ≤ C*a^2*(Nat.clog 2 (a+1)+1) := by
  refine ⟨12,fun a _ => ?_⟩
  have h : bits (modes a) ≤ (Nat.clog 2 (a+1)+1)*2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul,pow_succ 2 (Nat.clog 2 (a+1))]
    have ha : a ≤ 2^Nat.clog 2 (a+1) := (LabelConversion.fits a).le
    unfold modes
    nlinarith only [Nat.pow_le_pow_left ha 2]
  have h₁ : bits (modes a)*2+2 ≤ 6*(Nat.clog 2 (a+1)+1) := by omega
  exact (Nat.mul_le_mul_left (modes a) h₁).trans (by unfold modes; exact le_of_eq (by ring))

end FourierSchur.TensorShear

end
end

-- Query Pulse Threshold
section

/-! # Lemma 6.1. The doubled site count and actual generator counts -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.QueryPulseThreshold

open QuerySegmentsFlow QuerySegments QueryPhysical QuerySegmentsBank

variable {k L d r w M t b G R f : ℕ} {A C D h δ : ℝ}

theorem data (hA : 1 ≤ A) (hC : 1 ≤ C) (hL : threshold A C r ≤ L)
    (hD : 1 ≤ D) (hk : (k:ℝ) ≤ D^2) (hd : (d:ℝ) ≤ D) (hw : (w:ℝ) ≤ D)
    (hD' : D ≤ Real.exp (C*L)) (hk' : (k:ℝ) ≤ Real.exp (C*L))
    (h₀ : -1 ≤ h) (h₁ : h ≤ 0) (hs : D*|h| ≤ (L:ℝ)^r) :
    Data (2*k) d w L 2 r (C+1) D (A+1) h ∧
    ((Nat.clog 2 k + 1:ℕ):ℝ) ≤ (L:ℝ)^2 ∧ (3:ℝ) ≤ (L:ℝ)^2 := by
  have hl := (base hL).1
  have hb : D ≤ Real.exp ((C+1)*L) := hD'.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  refine ⟨⟨params hA hC hL,by linarith,hD,hd,hw,?_,hb,doubled (by omega) hk',
    abs_le.mpr ⟨h₀,by linarith⟩,?_⟩,?_,?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left hk (by norm_num)
  · rwa [abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ D by linarith)]
  · exact_mod_cast (digits hL hk').1
  · exact_mod_cast (show 3 ≤ L^2 from le_trans (by omega : 3 ≤ L) (Nat.le_self_pow (by decide) _))

def pulseDegree (A C : ℝ) (r : ℕ) :=
  lengthExponent 2 9 r (A+1) (5*(C+1)+1)

def callBits (L : ℕ) (A C : ℝ) (r : ℕ) :=
  bits L A C (pulseDegree A C r)

def callExponent (A C : ℝ) (r : ℕ) :=
  A + 1 + pulseDegree A C r + 2*C + 6

theorem precision {D : ℕ} (hL : threshold A C r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hd : (d:ℝ) ≤ Real.exp (C*L)) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent A C r * L)) :
    accuracy (callBits L A C r) M d D δ ≤
      Real.exp (-(A+1+lengthExponent 2 9 r (A+1) (5*(C+1)+1))*L) := by
  exact call_accuracy (by have := (base hL).1; omega) hM hd hD (pulseDegree A C r) hδ

theorem gate_cost (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t) (hf : f ≤ M*L^t) :
    L^lengthExponent 2 9 r (A+1) (5*(C+1)+1) * price M b G R f ≤
      M * L^(pulseDegree A C r + 4*t+12) :=
  total_cost hL hM ht hb hG hR hf _

end FourierSchur.QueryPulseThreshold

end
end

-- Query Segments Program
section

/-! # Reusing the forward transport at every retained parameter of the phase script -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsFlags
open PrefixCoordinates QueryPhysical QueryPulse Model
open PhaseLogCalls PhaseLogRetained

variable {k d n B : ℕ} {X J : Type} {δ : ℝ}
  (h : J → ℝ) (S : ℝ → Mat k d)

def branch (q : Query) (j : J) := scale (-(h j)) q

def next (q : Query) (v : X → J → U k d) : X → J → U k d :=
  fun x j => op k d (gate S (branch h q j)) (v x j)

def source (q : Query) (v : X → J → U k d) : X → J → U k d :=
  fun x j => start (branch h q j) S (v x j)

/-- The promise is checked on the forward input, also in inverse and
conjugate positions of the chronological script. -/
def Ready (domain : Query → (X → J → U k d) → Prop) :
    List Query → (X → J → U k d) → Prop
  | [], _ => True
  | q::l,v => domain q (source h S q v) ∧ Ready domain l (next h S q v)

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

theorem program (hP : RealEncoding P) (l : List Query)
    (hs : ∀ q ∈ l, ∀ j, S (branch h q j).parameter ∈ unitary (Mat k d))
    {domain : Query → (X → J → U k d) → Prop}
    (hc : ∀ q ∈ l, ∀ v, domain q v →
      TwoWay (fun x => pack P (v x)) (fun x => pack P (fun j =>
        op k d (S (branch h q j).parameter) (v x j))) B δ)
    (v : X → J → U k d) (hr : Ready h S domain l v) :
    TwoWay (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.run S (l.map (scale (-(h j))))) (v x j)))
      (l.length * B) (l.length * δ) := by
  induction l generalizing v with
  | nil =>
    apply both
    simpa [PhaseLogCalls.run] using! (Reach.refl (fun x => pack P (v x))).close
  | cons q l ih =>
    rw [Ready] at hr
    have h₁ := oriented P hP q.conjugate q.inverse (branch h q)
      (fun _ => rfl) (fun _ => rfl) S (hs q (by simp)) v (hc q (by simp) _ hr.1)
    have h₂ := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      (fun z hz => hc z (List.mem_cons_of_mem _ hz)) (next h S q v) hr.2
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,
      PhaseLogCalls.run,map_mul,mul_apply_eq_comp]
    rw [Nat.add_comm,add_comm ((l.length:ℝ)*_)]
    exact both ((QuerySegmentsBank.two_way h₁).trans (QuerySegmentsBank.two_way h₂))

end FourierSchur.QuerySegmentsFlags

end
end

-- Interaction Layer Layout Idle
section

/-! Every unoccupied address in a static bank executes the genuine
zero-time query. Both physical masks are empty, so the two width promises
hold independently of the size of the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical BitCircuit QueryPrecision ElementaryFixed
open NandCompiler (ket zeros join clean_ket expand)
variable {p K j D n m b : ℕ} {X : Type} {x y : X → Space n}

local instance finiteWords (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

def off (p K : ℕ) : Controls p K := (0,false,zeros K,zeros K)

def firstWord (K : ℕ) (hj : 0 < j) : Tableaux.Word (K+K) j := fun _ => ⟨0,hj⟩

theorem zero_bits (K : ℕ) : code (zeros K) = zeros (width (Bits K)) := by
  funext i
  obtain ⟨⟨k,l⟩,rfl⟩ := (loc (Fin K) (width Bool)).surjective i
  rw [code_loc]
  rfl

theorem first_code (K : ℕ) (hj : 0 < j) :
    code (firstWord K hj) = zeros (width (Tableaux.Word (K+K) j)) := by
  funext i
  obtain ⟨⟨k,l⟩,rfl⟩ := (loc (Fin (K+K)) (width (Fin j))).surjective i
  rw [code_loc,LabelRankBits.code_fin]
  simp [firstWord,zeros]

theorem idle_code (p K : ℕ) (hj : 0 < j) :
    code (off p K,firstWord K hj) = zeros (wiresCount p K j) := by
  have ht : code (0 : W p) = zeros (width (W p)) := by
    funext i
    change (0 : BitVec (2*p+4)).getLsbD i.val = false
    simp
  have hf : code false = zeros (width Bool) := rfl
  simp only [off,GridFlagAux.code_pair,first_code,hf,ht,zero_bits,width_product,
    GridFlagAux.pack_zero]

theorem fits_empty (D : ℕ) (v : Words K j) : fits D ∅ v := by
  intro z l h
  have hl := RefinementPad.width_le l.1
  exact False.elim (Nat.not_lt_zero D (h.trans_le (hl.trans_eq Finset.card_empty)))

def idleSection (p K : ℕ) (hj : 0 < j) (a : ℂ) : Sections p K j :=
  fun c => if c = off p K then EuclideanSpace.single (firstWord K hj) a else 0

theorem idle_state (p K : ℕ) (hj : 0 < j) (a : ℂ) :
    state (idleSection p K hj a) = a • ket (zeros (wiresCount p K j)) := by
  rw [state,Fintype.sum_prod_type,Finset.sum_eq_single (off p K)]
  · rw [Finset.sum_eq_single (firstWord K hj)]
    · simp [idleSection,idle_code]
    · intro w _ hw
      simp [idleSection,hw]
    · simp
  · intro c _ hc
    simp [idleSection,hc]
  · simp

theorem idle_ideal (p K D : ℕ) (hj : 0 < j) (a : ℂ) :
    idealStep p K j D (a • ket (zeros (wiresCount p K j))) (a • ket (zeros (wiresCount p K j))) := by
  have he (c : Controls p K) (h : idleSection p K hj a c ≠ 0) : c = off p K := by
    by_contra h'
    exact h (if_neg h')
  refine ⟨idleSection p K hj a,fun _ => 0,?_,?_,(idle_state p K hj a).symm,?_⟩
  · intro c hc
    rw [he c hc]
    have hl : left (off p K) = ∅ := by simp [left,off,zeros]
    have hr : right (off p K) = ∅ := by simp [right,off,zeros]
    rw [hl,hr]
    exact ⟨by simp [off,val],fits_empty _ _,fits_empty _ _⟩
  · intro c hc
    rw [he c hc]
    simp [quant,off]
  · have hi : pulse D (fun _ => 0) (idleSection p K hj a) = idleSection p K hj a := by
      funext c
      simp [pulse,evolution,ModeDecomposition.rotation]
    rw [hi,idle_state]

end FourierSchur.InteractionLayerLayout

end
end

-- Interaction Layer Layout Pulse
section

/-! A time word, sign and two independent masks on a physical pulse.
The register of reference labels is coherent. The control appearing in
the pre- and post-layouts is the same, including on a zero-amplitude
branch. No measurement of the support or width is used. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical BitCircuit QueryPrecision ElementaryFixed
open RoutingCircuit ShuffleLift
open GridFlagAux (turn)
open NandCompiler (ket join)
variable {p K j D n t B : ℕ} {X J : Type} [Fintype J]
local instance finiteControls (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

def sectionAt (c : Controls p K) (v : Words K j) : Sections p K j :=
  fun a => if a = c then v else 0

theorem section_state (c : Controls p K) (v : Words K j) :
    state (sectionAt c v) = ∑ w, v w • ket (code (c,w)) := by
  rw [state,Fintype.sum_prod_type,Finset.sum_eq_single c]
  · simp [sectionAt]
  · intro a _ ha
    simp [sectionAt,ha]
  · simp

def act (D : ℕ) (c : Controls p K) (s : ℝ) (v : Words K j) :=
  evolution (interaction j (left c) (right c) c.2.1) D s v

theorem section_ideal (c : Controls p K) (v : Words K j) (s : ℝ)
    (hs : |s| ≤ 1) (hq : quant p s = c.1)
    (hv : fits D (left c) v ∧ fits D (right c) v) :
    idealStep p K j D (state (sectionAt c v)) (state (sectionAt c (act D c s v))) := by
  have live (a : Controls p K) (ha : sectionAt c v a ≠ 0) : a = c := by
    by_contra h
    exact ha (if_neg h)
  refine ⟨sectionAt c v,fun _ => s,?_,?_,rfl,?_⟩
  · intro a ha
    rw [live a ha,sectionAt,if_pos rfl,← hq]
    exact ⟨time_bound p hs,hv⟩
  · intro a ha
    rw [live a ha]
    exact ⟨hs,hq⟩
  · congr 1
    funext a
    by_cases h : a = c
    · subst a
      simp [sectionAt,pulse,act]
    · simp [sectionAt,pulse,h]

def loaded (τ : J → Bits t) (v : J → EuclideanSpace ℂ (Tableaux.Word n j)) :=
  ∑ z : J × Tableaux.Word n j, v z.1 z.2 • ket (join (τ z.1) (code z.2))

def prepared (τ : J → Bits t) (c : J → Controls p K) (v : J → Words K j) :=
  ∑ z : J × Tableaux.Word (K+K) j, v z.1 z.2 • ket (join (τ z.1) (code (c z.1,z.2)))

theorem prepared_eq (τ : J → Bits t) (c : J → Controls p K) (v : J → Words K j) :
    prepared τ c v =
      ∑ i, slot (turn (flat t (wiresCount p K j))) (τ i) (state (sectionAt (c i) (v i))) := by
  rw [prepared,Fintype.sum_prod_type]
  simp only [section_state,map_sum,map_smul,slot_ket,GridFlagAux.pack_turn]
  rfl

theorem prepared_split (τ : J → Bits t) (c : J → Controls p K) (v : J → Words K j)
    (z : Bits t) :
    split (turn (flat t (wiresCount p K j))) (prepared τ c v) z =
      ∑ i, if z = τ i then state (sectionAt (c i) (v i)) else 0 := by
  rw [prepared_eq,map_sum]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,slot_block]

theorem prepared_step {τ : J → Bits t} (hτ : Function.Injective τ)
    (c : J → Controls p K) (s : J → ℝ) (v : X → J → Words K j)
    (hs : ∀ a, |s a| ≤ 1) (hq : ∀ a, quant p (s a) = (c a).1)
    (hv : ∀ i a, fits D (left (c a)) (v i a) ∧ fits D (right (c a)) (v i a)) :
    Step p K j D (fun i => prepared τ c (v i))
      (fun i => prepared τ c (fun a => act D (c a) (s a) (v i a))) := by
  refine ⟨t,turn (flat t _),?_⟩
  intro i z
  rw [prepared_split,prepared_split]
  by_cases h : z ∈ Set.range τ
  · obtain ⟨a,rfl⟩ := h
    simp only [hτ.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact section_ideal _ _ _ (hs a) (hq a) (hv i a)
  · have he (a : J) : z ≠ τ a := fun e => h ⟨a,e.symm⟩
    simp only [he,if_false,Finset.sum_const_zero]
    exact zero_pair _ _ _ _

def writeCost (t p K j B : ℕ) :=
  192*B + 3*((t+width (Tableaux.Word (K+K) j))+(t+wiresCount p K j))

theorem prepare {τ : J → Bits t} {c : J → Controls p K}
    (hc : From (fun a => FisherParallel.Raw.mk (τ a)) c B) (v : X → J → Words K j) :
    Reach (fun i => loaded τ (v i)) (fun i => prepared τ c (v i)) (writeCost t p K j B) := by
  let src := fun z : J × Tableaux.Word (K+K) j => (FisherParallel.Raw.mk (τ z.1),z.2)
  let dst := fun z : J × Tableaux.Word (K+K) j => (FisherParallel.Raw.mk (τ z.1),c z.1,z.2)
  have a := From.self src
  have b := From.self dst
  have f : From src dst B := by
    simpa only [zero_add,add_zero] using! a.fst.pair
      ((a.fst.trans (hc.restrict Prod.fst)).pair a.snd)
  have g : From dst src 0 := b.fst.pair b.snd.snd
  obtain ⟨N,hx,hy,hn,hm,u,hu,he⟩ := Reach.of_from f g
  refine ⟨N,hx,hy,hn,hm,u,hu,?_⟩
  intro i
  simp only [loaded,prepared,map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := he z
  dsimp only [src,dst] at h
  rw [GridFlagAux.code_pair,GridFlagAux.code_pair] at h
  exact congrArg ((v i z.1 z.2) • ·) h

end FourierSchur.InteractionLayerLayout

end
end

-- Row Halving Scale Paid
section

/-! From a charged circuit for the unit sphere of coefficients to a
charged coherent move. Repeated input labels are added first, so the
relative error is measured against the norm after all cancellations. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical InteractionLayerPrice
open RectShift (UnitVec group)
variable {X : Type} [Fintype X] {n m B F : ℕ} {H δ : ℝ}
  {lib : Library} {x : X → Space n} {y : X → Space m}

def vec (x : X → Space n) (a : X → ℂ) := ∑ q, a q • x q

def Iso (x : X → Space n) : Prop :=
  ∀ a : X → ℂ, ‖vec x a‖^2 = ∑ q, ‖a q‖^2

theorem paid_move (hx : Iso x) (hy : Iso y)
    (hp : Paid lib (fun a : UnitVec X => vec x a.val) (fun a => vec y a.val) B F H δ) :
    ∃ l, squares l ≤ F ∧ (∀ b ∈ l, (b:ℝ) ≤ H) ∧ TracedMove lib x y B δ l := by
  unfold Iso vec at hx hy
  have hi {I : Type} [Fintype I] (f : I → X) (a : I → ℂ) :
      ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖ := by
    rw [← group f a x,← group f a y]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hx _).trans (hy _).symm)
  obtain ⟨N,hn,hm,_,_,c,g,hg,l,hl,hd,hb,he⟩ := hp
  refine ⟨l,hl,hd,hi,N,hn,hm,c,g,Nat.cast_le.mpr hg,hb,?_⟩
  intro I _ f a
  refine RectShift.scale hn hm c (hi f a) ?_
  intro z hz
  let b := fun j => ∑ i, if j = f i then z * a i else 0
  have hf {k : ℕ} (v : X → Space k) : ∑ j, b j • v j = z • ∑ i, a i • v (f i) := by
    simp only [b,group,Finset.smul_sum,smul_smul]
  have hq : ∑ i, ‖b i‖^2 = 1 := by rw [← hx,hf,hz,one_pow]
  rw [← hf,← hf]
  exact he ⟨b,hq⟩

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Price Schedule
section

/-! Charge the actual slot placements of a digital pulse. The external
denominator D stays unchanged even when the local alphabet is very small. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open Model QueryPhysical Control
open QuerySegmentsBank (Bank Layout price)
open QueryCapacity (requests requests_mem requests_bill bucket_spec bucket_pos)
variable {X : Type} {n p M d D G R K j b f : ℕ} {δ : ℝ} {lib : QueryPhysical.Library}
    {x y : X → Space n}

def peak (M D G : ℕ) : ℝ := max 1 ((M:ℝ)/D)*G

theorem slot (hB : Bank lib p M d D G R δ)
    (hK : 0 < K) (hk : K ≤ M) (hj : 0 < j) (hd : j ≤ d)
    (hs : Step p K j D x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid lib x y (K*G) (K*G) (peak M D G) (δ + roundoff p M d D) := by
  have hD : 0 < D := hB.letters.trans_le hB.scale
  obtain ⟨t,e,he⟩ := hs
  obtain ⟨a,ha,c,g,hg,l,hl,hm,hc,h⟩ := real_times hD (hB.compiles K j hK hk hj hd)
  refine ⟨n+a,Nat.le_add_right ..,Nat.le_add_right ..,by omega,by omega,
    place (wires e a) c,g,hg,l,hl,?_,hc.extend.place _,?_⟩
  · intro i hi
    exact (hm i hi).trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))) (by positivity))
  · intro i
    rw [ReachPad_add]
    have hδ := hB.tolerance
    have hu : 0 ≤ δ + roundoff p K j D := by unfold roundoff; positivity
    exact (lift_bound e _ _ c hu (fun z => h _ _ (he i z))).trans
      ((mul_le_of_le_one_right hu (hx i)).trans
        (add_le_add le_rfl (roundoff_mono p D hk hd)))

theorem assemble (hB : Bank lib p M d D G R δ) {q : List (ℕ × ℕ)}
    (hq : Suitable M d q) (hs : Schedule p D q x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid lib x y (work q*G) (work q*G) (peak M D G)
      (q.length * (δ + roundoff p M d D)) := by
  induction q generalizing x with
  | nil =>
    change x = y at hs
    subst y
    simpa [work] using Paid.ordinary (lib:=lib) (H:=peak M D G) (Reach.refl x).close
  | cons a q ih =>
    obtain ⟨K,j⟩ := a
    obtain ⟨hk,hK,hj,hd⟩ := hq K j List.mem_cons_self
    obtain ⟨z,hz,hs⟩ := hs
    have a := slot hB hk hK hj hd hz hx
    have t := ih (fun i j h => hq i j (List.mem_cons_of_mem _ h)) hs
      (fun i => (hz.norm i).trans_le (hx i))
    have ew : work ((K,j)::q) = K + work q := by simp [work]
    rw [ew,add_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (δ+_)]
    exact a.trans t

theorem pulse (hB : Bank lib p M d D G R δ)
    (hl : QuerySegmentsBank.Layout p M d D b f x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Paid lib x y (price M b G 0 f) (capBill M*G) (peak M D G) (accuracy p M d D δ) := by
  obtain ⟨I,inst,t,sizes,v,w,β,γ,hs,hj,hv,hw,hc⟩ := hl
  have hp : 0 < 2*M := Nat.mul_pos (by decide) hB.sites
  have hv' := hv.trans (QueryPhysical.coherent hp v β)
  have hw' := hw.trans (QueryPhysical.coherent hp w γ)
  have hq : Suitable M d (requests M sizes) := by
    intro K j h
    obtain ⟨hK,hj'⟩ := requests_mem h
    exact ⟨bucket_pos hB.sites hK,(bucket_spec hK).1,hj j hj'⟩
  have ha := assemble hB hq hc (fun i => (QuerySegmentsBank.reach_norm hv' i).trans_le (hx i))
  have t₁ := (Paid.ordinary hv'.close).trans ha
  have t₂ := t₁.trans (Paid.ordinary hw'.close.symm)
  have hl : work (requests M sizes) ≤ capBill M := requests_bill M hs
  have hz := Nat.mul_le_mul_right G hl
  have hh := hB.tolerance
  exact t₂.mono (by unfold price QueryPhysical.fee; rw [add_zero,mul_one]; omega)
    (by omega) le_rfl (by
      rw [zero_add,add_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((count_le _ hq).trans hl))
        (by unfold roundoff; positivity))

theorem pulse_close (hB : Bank lib p M d D G R δ)
    (hl : QuerySegmentsBank.Layout p M d D b f x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Close x y (price M b G R f) (accuracy p M d D δ) := by
  have hi := (pulse hB hl hx).close hB.prices
  exact hi.mono (by unfold price QueryPhysical.fee; exact le_of_eq (by ring)) le_rfl

end FourierSchur.InteractionLayerPrice

end
end

-- Query Pulse Whole
section

/-! # Lemma 6.1. Circuit composition and accumulated error on the retained sector -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryPulse
open Model ElementaryFixed Duhamel QuerySegments

variable {E U K κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [Fintype κ] [Nonempty κ]
  {q L p m r n N : ℕ} {Y : Fin q → End E} {A Z : ℝ}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K)

theorem retained_circuit (F : Flow Y) (hL : 4 ≤ L)
    (call : Fin q → W (segmentBits L p m r (A+1) Z) → K → K)
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (T : κ → U →L[ℂ] U) (hu : ∀ i, Compiled e F L p m r n (A+1) Z (T i))
    (b : Bool) :
    ∃ z : κ → RegisterWord q (segmentBits L p m r (A+1) Z),
      (∀ i, (z i).map Prod.fst =
          orientedPattern b L p q (n * meshSize L p m r (A+1) Z) ∧
        (z i).length ≤ L^lengthExponent p m r (A+1) Z ∧ (∀ a ∈ z i, |val a.2| ≤ 1)) ∧
      ∀ (P : PiLp 2 (fun _ : κ => K) →ₗᵢ[ℂ] Space N) (G : ℕ), Priced P call z G →
        ∃ c : Circuit N, c.length ≤ L^lengthExponent p m r (A+1) Z * G ∧
          ∀ v : κ → E, ‖run c (pack P (fun i => j (e (v i)))) -
            pack P (fun i => j (target b (T i) (e (v i))))‖ ≤
              Real.exp (-A*L) * Real.sqrt (square v) := by
  obtain ⟨z,hz,he⟩ := retained_registers e j F hL call hc hε T hu b
  refine ⟨z,hz,fun P G hp => ?_⟩
  obtain ⟨c,hl,hr⟩ := schedule_circuit P call _ z (fun i => (hz i).1) (fun i => (hz i).2.2) hp
  refine ⟨c,hl.trans (Nat.mul_le_mul_right _ ?_),fun v => ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty κ›
    rw [← (hz i).1,List.length_map]
    exact (hz i).2.1
  · rw [hr,pack_error]
    exact (he id v (hasSum_fintype _).summable).2

end FourierSchur.QueryPulse

end
end

-- Refine
section

/-! # Theorem 4.2. Preparing and erasing standard refinements

Two runs of the key algorithm are compared on the same set of wires.
The second run uses consecutive contents and is reversed. This clears
the sorted keys up to the collision error and the two arithmetic errors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Classical
namespace FourierSchur.Refine
open RefineCode RefineRepeat Model BitCircuit Polynomial
open DecodePhysical (Decoded)
variable {n d L : ℕ}

theorem physical (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Prepared n d (prepCost n d L) (2*(n:ℝ)/((2:ℝ)^L)^2) := by
  obtain ⟨⟨f,hf,ef⟩,⟨g,hg,eg⟩⟩ := build hn hd hN
  have he : 0 ≤ error n L := mul_nonneg (by positivity) (COne.epsilon_nonneg _ _)
  exact RefineBridge.weaken (RefineBridge.finish (RefineEnd.forward f hf)
    (RefineEnd.backward g hg) _ (RefineMatch.coherent L f g _ he ef eg)) le_rfl
    (error_bound hn hN)

theorem prepare (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Prepared n d (n*Nat.clog 2 d*tariff.eval L) (2*(n:ℝ)/((2:ℝ)^L)^2) := by
  refine RefineBridge.weaken (physical hn hd hN) ?_ le_rfl
  rw [tariff_eval]
  have := front_le hn hd hN
  omega

theorem decode (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Decoded n d (n*Nat.clog 2 d*tariff.eval L) (2*(n:ℝ)/((2:ℝ)^L)^2) := by
  refine larger (DecodePhysical.decode hn hd
    (show 0 ≤ 2*(n:ℝ)/((2:ℝ)^L)^2 by positivity) (physical hn hd hN)) ?_ le_rfl
  rw [tariff_eval]
  have hv : Nat.clog 2 n ≤ L := Nat.clog_le_of_le_pow (by omega)
  exact (DecodePhysical.budget_le n hd _).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) 3))
    (Nat.mul_le_mul_left _ (front_le hn hd hN)))

/-- The two physical maps in (4.1), with a common polynomial and the
least admissible binary precision as in Algorithm 4.2. -/
theorem at_precision (hn : 2 ≤ n) (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) :
    Prepared n d (price n d ε) ε ∧ Decoded n d (price n d ε) ε := by
  have hN := precision_size n he he'
  exact ⟨RefineBridge.weaken (prepare hn hd hN) le_rfl (Coset.keyBits_error n he),
    larger (decode hn hd hN) le_rfl (Coset.keyBits_error n he)⟩

theorem theorem_4_2 :
    ∃ c : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      (price n d ε : ℝ) ≤ n * (Nat.clog 2 d:ℝ) * Real.log (2*n/ε)^c ∧
      Prepared n d (price n d ε) ε ∧ Decoded n d (price n d ε) ε := by
  obtain ⟨c,hc⟩ := gate_bound
  exact ⟨c,fun n d ε hn hd he he' => ⟨hc n d ε hn hd he he',at_precision hn hd he he'⟩⟩

end FourierSchur.Refine

end
end

-- Small Batch Digit
section

/-! A.7. Range test for the binary digit and the cycle's flag. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallBatch
open BitCircuit Model NandCompiler SmallReflection RoutingCircuit Control SmallLayer
open SmallCycleControl (Digit bits registers off)
open scoped Classical
variable {k m : ℕ}

theorem all_bits (m : ℕ) :
    Function.Surjective (code (A:=BitVec m) : BitVec m → Bits m) := by
  let e : BitVec m ≃ Fin (2^m) := {
    toFun x := x.toFin
    invFun x := BitVec.ofFin x
    left_inv _ := rfl
    right_inv _ := rfl }
  let _ : Fintype (BitVec m) := Fintype.ofEquiv _ e.symm
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj,?_⟩).surjective
  rw [Fintype.card_congr e]
  change _ = Fintype.card (Fin m → Bool)
  simp

def good (k : ℕ) (x : BitVec (bits k)) : Bool :=
  !((toBits (Fin.last k)).ult x)

theorem good_cost (k : ℕ) : HasCost (good k) (4*bits k+10) := by
  have h := (unsigned (bits k)).comp
    ((HasCost.id (BitVec (bits k))).pair (HasCost.const _ (toBits (Fin.last k))))
  exact (BitArithmetic.gate (fun b _ => !b) h (HasCost.const _ false)).mono (by omega)

theorem good_iff (x : BitVec (bits k)) :
    good k x = isWord (code (A:=Digit k)) (code (A:=BitVec (bits k)) x) := by
  apply Bool.eq_iff_iff.mpr
  rw [word_iff,good,BitVec.ult_eq_decide,toBits_val]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,Fin.val_last]
  constructor
  · intro h
    let d : Digit k := ⟨x.toNat, by omega⟩
    have e : toBits d = x := BitVec.eq_of_toNat_eq (toBits_val d)
    exact ⟨d,congrArg (code (A:=BitVec (bits k))) e⟩
  · rintro ⟨d,hd⟩
    have e : toBits d = x := Encoding.inj hd
    rw [← e,toBits_val]
    omega

theorem digit_test (k : ℕ) : Realizes (isWord (code (A:=Digit k)))
    (16*(4*bits k+10)) (192*(4*bits k+10)+1) := by
  apply (of_cost (good_cost k)).read (fun i => i)
  intro z
  obtain ⟨x,rfl⟩ := all_bits (bits k) z
  exact ⟨x,rfl,good_iff x⟩

def digitRoom (k : ℕ) := room (16*(4*bits k+10)) 64
def digitPrice (k : ℕ) := price (192*(4*bits k+10)+1) 769

theorem off_test (k : ℕ) : Realizes (isWord (@off k)) (digitRoom k) (digitPrice k) := by
  have h := pair_test (digit_test k) (zero_test (zeros 1) rfl)
  convert h using 1 <;> try rfl
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [word_iff,word_iff]
  simp only [Prod.exists,off,GridFlagAux.code_pair,exists_const]
  rfl

theorem blank_test (k : ℕ) :
    Realizes (isWord (fun _ : Unit => SmallErase.blank k))
      (16*(2*registers k+2)) (192*(2*registers k+2)+1) := by
  apply zero_test
  exact GridFlagAux.pack_zero (flat (bits k) 1)

end FourierSchur.SmallBatch

end
end

-- Small Rows Render
section

/-! A.7. The generated entries are exactly those of the two mathematical
corner lists, including the shifted index of each addable corner. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup
open LabelConversion (idx digits idx_val Index)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ}

theorem narrow_row (s : Shape k) (j : Fin (k+1)) :
    narrow (idx k (lengths s j.val)) = SmallCornersBits.rows s j :=
  Fin.ext (narrow_idx _ (SmallCorner.length_le _ _))

theorem narrow_next (i : Fin k) :
    narrow (idx k (i.val+1)) = i.succ :=
  Fin.ext (narrow_idx _ i.isLt)

theorem read_entry (hk : 0 < k) (s : Shape k) (i : Fin (cap k)) (b : Bool) :
    unpack (packet hk (profile s)) b i = entry s b i.val := by
  have e : (packet hk (profile s)) (if b then 2 else 1) =
      get hk (some b) (profile s) := by cases b <;> rfl
  have e₀ : (packet hk (profile s)) 0 = get hk none (profile s) := rfl
  rw [unpack,e,e₀,get_correct,get_correct]
  by_cases h : i.val < count s
  · let j := (ordered s ⟨i.val,h⟩).val
    have hj : 0 < idx k (j.val+1) := by
      rw [Fin.lt_def,idx_val (show j.val+1 ≤ k from j.isLt)]
      exact Nat.succ_pos _
    simp only [lookupValue,dif_pos h,field,read_profile,entry]
    change (decide (0 < idx k (j.val+1)),
      narrow (idx k (lengths s (if b then j.val+1 else j.val))), narrow (idx k (j.val+1))) =
      (true,SmallCornersBits.rows s (if b then j.succ else j.castSucc),j.succ)
    rw [narrow_next,decide_eq_true hj]
    cases b
    · exact congrArg (fun v => (true,v,j.succ)) (narrow_row s j.castSucc)
    · exact congrArg (fun v => (true,v,j.succ)) (narrow_row s j.succ)
  · have he : narrow (0 : Index k) = 0 := by
      unfold narrow
      split <;> rfl
    simp only [lookupValue,dif_neg h,entry,blank,lt_self_iff_false,decide_false,he]

theorem render_profile (hk : 0 < k) (s : Shape k) :
    render (packet hk (profile s)) = book s := by
  apply Prod.ext
  · funext i
    change (if i.val = 0 then (true,narrow (profile s ⟨0,hk⟩),0)
      else unpack (packet hk (profile s)) true (prev i)) = _
    rw [read_entry]
    have h : narrow (profile s ⟨0,hk⟩) = SmallCornersBits.rows s 0 :=
      narrow_row s 0
    rw [h]
    rfl
  · exact funext (fun i => read_entry hk s i false)

def diagram (hk : 0 < k) (x : SmallValid.Path k) := render (packet hk (lengthsOf hk x))

theorem diagram_path (hk : 0 < k) {s : Shape k} (T : SYT s) :
    diagram hk (SmallValid.path T) = book s := by
  rw [diagram,lengthsOf_path,render_profile]

end FourierSchur.SmallRows

end
end

-- Small Digits One
section

/-! At length one the normalized Young coefficient is positive one.
Both encodings have no wires, hence no phase correction is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.SmallDigits
open Tableaux Model NandCompiler BitCircuit
open SmallLayer (Vec)
open scoped Classical

theorem at_one (l : FourierLabel 1) (g : Perm 1) :
    fourier (YoungForm.young 1) l g = 1 := by
  have h : Subsingleton (SYT l.1) :=
    ⟨fun a b => Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _)⟩
  have he : g = 1 := Subsingleton.elim _ _
  have hh : l.2.1 = l.2.2 := Subsingleton.elim _ _
  simp [Tableaux.fourier,he,hh,Fintype.card_eq_one_iff.mpr ⟨l.2.1,fun _ => Subsingleton.elim _ _⟩]

theorem one (x : Vec 1) : input x = SmallLayer.fourier 1 x := by
  have h : Fintype.card (FourierLabel 1) = 1 := by
    rw [YoungComplete.label_count]
    exact Fintype.card_eq_one_iff.mpr ⟨1,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨L,hL⟩ := Fintype.card_eq_one_iff.mp h
  have hs : code (SmallValid.label L) = digits 1 (1 : Perm 1) := by
    funext i
    exact Fin.elim0 i
  rw [input,SmallLayer.fourier_eq,SmallYoung.input,Finset.sum_eq_single_of_mem (1 : Perm 1)
    (Finset.mem_univ _),Finset.sum_eq_single_of_mem L (Finset.mem_univ _)]
  · rw [SmallFourier.transform,Finset.sum_eq_single_of_mem (1 : Perm 1) (Finset.mem_univ _)]
    · rw [at_one,Complex.ofReal_one,one_mul,hs]
      rfl
    · exact fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  · exact fun l _ h => False.elim (h (hL l))
  · exact fun _ _ h => False.elim (h (Subsingleton.elim _ _))

end FourierSchur.SmallDigits

end
end

-- TM Uniform
section

/-! # Uniform, phase-sensitive finite-gate synthesis with effective library access -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace FourierSchur.TMUniform
open Computability Model Generation Library EffectiveLibrary EffectiveLibraryTime
open EffectiveLibraryLoop EffectiveLibraryBits SKCompiler SKInput TMPiece TMPrint
variable {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
  {C : ∀ i, Circuit (width i)} {G : Alphabet} {B : SKCompiler.Data G} {Y : Access}

def output (B : SKCompiler.Data G) (Y : Access) (L : ∀ i, List (Slot (width i)))
    (t : ι × ℕ) := SKComplete.render B Y (L t.1) t.2

theorem size_error (hc : Closed G) (B : SKCompiler.Data G) (hy : Reliable G Y)
    (L : ∀ i, List (Slot (width i))) (hL : ∀ i, (L i).map Slot.g = C i) (t : ι × ℕ) :
    Witness G (B.b+2) 26 t.2 (C t.1) (output B Y L t) := by
  rw [← hL]
  exact SKComplete.correct hc B hy _ _

theorem machine (hc : Closed G) (B : SKCompiler.Data G) (hy : Reliable G Y)
    (hp : Supplied G Y) (L : ∀ i, List (Slot (width i))) (hL : ∀ i, (L i).map Slot.g = C i)
    (hu : Writes (charge params C) (query params) (fun t => description (L t.1) t.2)) :
    Generation.Uniform (requests params) (fun t => width t.1 + 1) (output B Y L) := by
  obtain ⟨T⟩ := books B
  let D := output B Y L
  let w := charge (requests params) D
  let x := query (requests params)
  have hb := size_error hc B hy L hL
  have hd (t : ι × ℕ) : (C t.1).length ≤ (D t).length := (hb t).2.1
  let j (t : (ι × ℕ) × ℕ) := Nat.log 2 ((C t.1.1).length * (t.1.2+3))
  let f (t : (ι × ℕ) × ℕ) := L t.1.1
  have ho : Writes w x (fun t => description (f t) 0) := by
    have hx := TMRequest.original params D
    have h₀ : Writes w x (fun _ => unary 0) := hx.then_apply (Poly.const _)
    refine TMRequestTable.row (w:=w) (x:=x) (params:=params) (C:=C) (i := fun t : (ι × ℕ) × ℕ => t.1.1) (p := fun _ => 0) L hu hx h₀ ?_
    intro t
    exact (hd t.1).trans (le_trans (Nat.le_add_right _ t.2) (Nat.le_add_right _ _))
  have hn := TMTranspose.arity_writes (N:=fun t : (ι × ℕ) × ℕ => width t.1.1) f (fun _ => 0) ho
  obtain ⟨hk,ht⟩ := TMRequestTable.table (D := D) L hL hu hd
  have hj := job (N:=fun t : (ι × ℕ) × ℕ => width t.1.1) f j Prod.snd hn hk (TMRequest.precision params D) ht
  have hw := (TMPrint.fast hc Y hy hp T).apply
    (u := fun t : (ι × ℕ) × ℕ => request (f t) (j t) t.2) hj
  apply (uniform_iff (requests params) D).mpr
  refine ⟨_,hw,?_⟩
  intro t
  have he : (C t.1.1).length = (f t).length := by rw [← hL,List.length_map]
  change describes D t (TMPrint.write hc Y T (request (f t) (j t) t.2))
  unfold j
  rw [he,write_eq]
  exact TMPlace.describes D hy t (hb t.1).1

/-- One machine for the target family handles all synthesis requests
and all output precisions. -/
theorem uniform (hG : Good G) :
    ∃ c : ℕ, ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
      (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1 + 1),
      Generation.Uniform (requests params) (fun t => width t.1 + 1) D ∧
      ∀ t, Witness G c 26 t.2 (C t.1) (D t) := by
  obtain ⟨B⟩ := fixed_data hG.2.2.1 hG.2.1
  obtain ⟨Y,hy,hp⟩ := supply hG
  refine ⟨B.b+2,?_⟩
  intro ι params width C hu
  obtain ⟨L,hL,hout⟩ := SKInput.input C hu
  exact ⟨output B Y L,machine hG.2.1 B hy hp L hL hout,size_error hG.2.1 B hy L hL⟩

theorem lemma_A_6 : EffectiveLibrary.Claim := by
  intro G hG
  obtain ⟨c,hc⟩ := uniform hG
  exact ⟨c,26,hc⟩

end FourierSchur.TMUniform

end
end
