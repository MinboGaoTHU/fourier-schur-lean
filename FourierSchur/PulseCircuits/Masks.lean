import FourierSchur.PulseCircuits.Run
import FourierSchur.RowOperations.LastRow
import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.SparsePulses.Resources
import FourierSchur.SparsePulses.PlaceProgram

-- Pulse Slot Masks
section

/-! Extract a pair of disjoint active subwords in increasing site order,
keeping every inactive site as a spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.PulseSlot.Masked
open Tableaux SiteWidth WordCasimir HaarPair
open scoped Classical
variable {n j D : ℕ} {s t : Finset (Fin n)}

abbrev Register (n j : ℕ) := EuclideanSpace ℂ (Word n j)
abbrev Rest (s t : Finset (Fin n)) (j : ℕ) := Outside (s ∪ t) j

def other (s t : Finset (Fin n)) (z : Rest s t j) (y : Word t.card j) : Outside s j :=
  fun a => if h : a.val ∈ t then y ((t.orderIsoOfFin rfl).symm ⟨a.val,h⟩)
    else z ⟨a.val,Finset.mem_compl.mpr (fun h' =>
      (Finset.mem_union.mp h').elim (Finset.mem_compl.mp a.property) h)⟩

def reverseRest (z : Rest s t j) : Rest t s j :=
  fun a => z ⟨a.val,by rw [Finset.union_comm]; exact a.property⟩

def merge (s t : Finset (Fin n)) (z : Rest s t j)
    (x : Word s.card j) (y : Word t.card j) : Word n j :=
  (wordEquiv s).symm (other s t z y,x)

theorem merge_swap (hst : Disjoint s t) (z : Rest s t j)
    (x : Word s.card j) (y : Word t.card j) :
    merge s t z x y = merge t s (reverseRest z) y x := by
  funext a
  simp only [merge,wordEquiv,Equiv.coe_fn_symm_mk,other,reverseRest]
  by_cases hs : a ∈ s
  · have ht : a ∉ t := fun h => Finset.disjoint_left.mp hst hs h
    simp only [dif_pos hs,dif_neg ht]
  · by_cases ht : a ∈ t
    · simp only [dif_neg hs,dif_pos ht]
    · simp only [dif_neg hs,dif_neg ht]

def extract (s t : Finset (Fin n)) (w : Word n j) :
    Rest s t j × Word s.card j × Word t.card j :=
  ((wordEquiv (s ∪ t) w).1,(wordEquiv s w).2,(wordEquiv t w).2)

theorem extract_merge (hst : Disjoint s t) (z : Rest s t j)
    (x : Word s.card j) (y : Word t.card j) :
    extract s t (merge s t z x y) = (z,x,y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a
    obtain ⟨hs,ht⟩ := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_compl.mp a.property))
    change merge s t z x y a.val = z a
    simp only [merge,wordEquiv,Equiv.coe_fn_symm_mk,other,dif_neg hs,dif_neg ht]
  · exact congrArg Prod.snd ((wordEquiv s).apply_symm_apply (other s t z y,x))
  · change (wordEquiv t (merge s t z x y)).2 = y
    rw [merge_swap hst]
    exact congrArg Prod.snd ((wordEquiv t).apply_symm_apply (other t s (reverseRest z) x,y))

theorem merge_extract (s t : Finset (Fin n)) (w : Word n j) :
    merge s t (extract s t w).1 (extract s t w).2.1 (extract s t w).2.2 = w := by
  funext a
  simp only [merge,extract,wordEquiv,Equiv.coe_fn_symm_mk,Equiv.coe_fn_mk,other]
  split
  · rw [OrderIso.apply_symm_apply]
  · split
    · rw [OrderIso.apply_symm_apply]
    · rfl

def partition (hst : Disjoint s t) (j : ℕ) :
    Word n j ≃ Rest s t j × Word s.card j × Word t.card j where
  toFun := extract s t
  invFun b := merge s t b.1 b.2.1 b.2.2
  left_inv := merge_extract s t
  right_inv b := extract_merge hst b.1 b.2.1 b.2.2

def slice (s t : Finset (Fin n)) (z : Rest s t j) :
    Register n j →L[ℂ] Joint s.card t.card j :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (fun b => v (merge s t z b.1 b.2))
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

theorem slice_norm (hst : Disjoint s t) (v : Register n j) :
    ∑ z : Rest s t j, ‖slice s t z v‖^2 = ‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (partition hst j).symm _ _ (fun _ => rfl)

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Variable Group
section

/-! Reserve one group for inactive positions. Ordinary groups never select a blank. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

abbrev CharAt (p w : ℕ) := Symbol (2^p) (2^w)

def lit (v : CharAt p w) : CharAt (p+1) w :=
  letters (2^w) (key (outer v)) (inner v)

def blank (p w : ℕ) : CharAt (p+1) w := letters (2^w) (stop p) 0

theorem lit_inj : Function.Injective (lit (p:=p) (w:=w)) := by
  intro u v h
  have he := congrArg outer h
  have hf := congrArg inner h
  rw [lit,lit,outer_letters,outer_letters] at he
  rw [lit,lit,inner_letters,inner_letters] at hf
  exact (letters_recover u).symm.trans (by rw [key_inj he,hf,letters_recover])

def tag (s : Bits K) (x : Source p w K) : Source (p+1) w K :=
  fun i => if s i then lit (x i) else blank p w

def slots (q : Requests p m) : Requests (p+1) m := fun i => (q i).map key

theorem slots_unique {q : Requests p m} (hu : Unique q) : Unique (slots q) := by
  intro i j a hi hj
  unfold slots at hi hj
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨y,hy,he⟩ := Option.map_eq_some_iff.mp hj
  rw [key_inj he] at hy
  exact hu i j x hx hy

def Tracks (e : Fin k ↪o Fin K) (x : Source p w k) (y : Source (p+1) w K) :=
  (∀ i, y (e i) = lit (x i)) ∧ (∀ i, i ∉ Set.range e → y i = blank p w)

def occupied (s : Bits K) : Finset (Fin K) := Finset.univ.filter (fun i => s i)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Mask
section

/-! Read the selected indices in increasing order, including the empty mask. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

theorem tracked (s : Bits K) (x : Source p w K) :
    let e := (occupied s).orderEmbOfFin rfl
    Tracks e (x ∘ e) (tag s x) := by
  intro e
  have em (i : Fin (occupied s).card) : s (e i) = true :=
    (Finset.mem_filter.mp (((occupied s).orderIsoOfFin rfl) i).property).2
  constructor
  · intro i
    rw [tag,if_pos (em i)]
    rfl
  · intro i hi
    rw [tag,if_neg]
    intro hs
    let t : occupied s := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hs⟩⟩
    exact hi ⟨((occupied s).orderIsoOfFin rfl).symm t,congrArg Subtype.val
      (((occupied s).orderIsoOfFin rfl).apply_symm_apply t)⟩

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}

theorem Tracks.selected (h : Tracks e x y) (a : Word p) :
    (packed (key a) y).1 = (packed a x).1.image e := by
  ext i
  rw [packed_mem,Finset.mem_image]
  by_cases hr : i ∈ Set.range e
  · obtain ⟨u,rfl⟩ := hr
    rw [mask,h.1,lit,outer_letters,key_inj.eq_iff]
    simp only [packed_mem,e.injective.eq_iff,exists_eq_right]
    rfl
  · rw [mask,h.2 _ hr,blank,outer_letters]
    exact iff_of_false (key_lt a).ne' (fun ⟨u,_,hu⟩ => hr ⟨u,hu⟩)

theorem Tracks.size (h : Tracks e x y) (a : Word p) :
    (packed (key a) y).1.card = (packed a x).1.card := by
  rw [h.selected,Finset.card_image_of_injective _ e.injective]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Rank
section

/-! The map from selected positions to physical positions preserves
each group's complete ordered letter list. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

theorem rank_image {S : Finset (Fin k)} {T : Finset (Fin K)}
    (h : T = S.image e) (hc : T.card = S.card)
    (i : Fin S.card) (j : Fin T.card) (he : i.val = j.val) :
    e (S.orderIsoOfFin rfl i).val = (T.orderIsoOfFin rfl j).val := by
  have h₁ : (fun u => e (S.orderIsoOfFin rfl u).val) = T.orderEmbOfFin hc := by
    refine Finset.orderEmbOfFin_unique hc ?_ (e.strictMono.comp (S.orderEmbOfFin rfl).strictMono)
    intro u
    rw [h]
    exact Finset.mem_image.mpr ⟨_,(S.orderIsoOfFin rfl u).property,rfl⟩
  have h₂ : (fun u : Fin T.card => T.orderEmbOfFin hc (Fin.cast hc u)) =
      T.orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl ?_ ?_
    · exact fun u => (T.orderIsoOfFin hc (Fin.cast hc u)).property
    · exact (T.orderEmbOfFin hc).strictMono.comp (fun i j h => h)
  rw [show i = Fin.cast hc j from Fin.ext he]
  exact (congrFun h₁ _).trans (congrFun h₂ _)

theorem Tracks.letter (h : Tracks e x y) (a : Word p)
    (i : Fin (packed a x).1.card) (j : Fin (packed (key a) y).1.card) (he : i.val = j.val) :
    (packed (key a) y).2.2 j = (packed a x).2.2 i := by
  have hr := rank_image (h.selected a) (h.size a) i j he
  have hz := packed_at (key a) y j
  rw [← hr,h.1,packed_at a x i,lit,outer_letters,inner_letters] at hz
  exact (letters (2^w) (key a)).injective hz.symm

theorem Tracks.position_eq (h : Tracks e x y) (q : Requests p m) (i : Fin k) :
    (position (slots q) y (e i)).val = (position q x i).val := by
  let a := mask x i
  obtain ⟨j,hj,hv⟩ := within q x i a rfl
  let u := Fin.cast (h.size a).symm j
  have he := rank_image (h.selected a) (h.size a) j u rfl
  rw [hj] at he
  rw [he,position_at,hv]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Row
section

/-! Equality of the entire group payload. Overflow and unused addresses
are handled by the same lookup on the fixed-capacity physical word. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

theorem Tracks.mask_eq (h : Tracks e x y) (i : Fin k) :
    mask y (e i) = key (mask x i) := by
  rw [mask,h.1,lit,outer_letters]
  rfl

theorem Tracks.request (h : Tracks e x y) (q : Requests p m) (t : Fin m) (i : Fin k) :
    slots q t = some (mask y (e i)) ↔ q t = some (mask x i) := by
  rw [slots,h.mask_eq]
  cases q t <;> simp [key_inj.eq_iff]

theorem Tracks.rowLength (h : Tracks e x y) (hu : Unique q) (t : Fin m) :
    (PulseRoute.length (slots q) y t).val = (PulseRoute.length q x t).val := by
  cases ht : q t with
  | none =>
    have ht' : slots q t = none := by rw [slots,ht]; rfl
    rw [length_zero _ _ _ ht',length_zero _ _ _ ht]
    rfl
  | some v =>
    have ht' : slots q t = some (key v) := by rw [slots,ht]; rfl
    rw [length_exact _ (slots_unique hu) _ _ _ ht',length_exact _ hu _ _ _ ht,h.size]

theorem Tracks.payload_eq (h : Tracks e x y) (hu : Unique q) (t : Fin m) (j : Fin B) :
    ((bank B (slots q) y).2 t).2 j = ((bank B q x).2 t).2 j := by
  cases ht : q t with
  | none =>
    have ht' : slots q t = none := by rw [slots,ht]; rfl
    rw [bank_none _ _ _ ht',bank_none _ _ _ ht]
  | some v =>
    have ht' : slots q t = some (key v) := by rw [slots,ht]; rfl
    apply Fin.ext
    rw [bank_some _ (slots_unique hu) _ _ _ ht',bank_some _ hu _ _ _ ht]
    have hs := h.size v
    split_ifs with ha hb
    · exact congrArg Fin.val (h.letter v _ _ rfl)
    · omega
    · omega
    · rfl

theorem Tracks.fit_eq (h : Tracks e x y) (hu : Unique q) (t : Fin m) (B : ℕ) :
    fit B (slots q) y t = fit B q x t := by
  apply Bool.eq_iff_iff.mpr
  rw [fit_iff,fit_iff,h.rowLength hu]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Spill
section

/-! The inverse routing flag and the whole overflow register coincide
on every live site. No selected letter can disappear on overflow. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

theorem Tracks.dest_eq (h : Tracks e x y) (hu : Unique q) (i : Fin k)
    (t : Fin m) (j : Fin B) :
    index (slots q) y (e i) = destination (slots q) y t j ↔
    index q x i = destination q x t j := by
  rw [destination_iff,destination_iff,h.request,h.rowLength hu,h.position_eq]

theorem Tracks.hit_eq (h : Tracks e x y) (hu : Unique q) (i : Fin k) (B : ℕ) :
    (back B (slots q) y (e i)).1 = (back B q x i).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff,flag_iff]
  apply exists_congr
  intro j
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [cells_at,cells_at,eq_comm,h.dest_eq hu i s t,eq_comm]

theorem Tracks.spill_eq (h : Tracks e x y) (hu : Unique q) (i : Fin k) (B : ℕ) :
    spill B (slots q) y (e i) = spill B q x i := by
  rw [spill,spill,h.hit_eq hu,h.1,lit,body_eq]
  rfl

theorem Tracks.idle (h : Tracks e x y) (q : Requests p m) (i : Fin K)
    (hi : i ∉ Set.range e) (B : ℕ) :
    (back B (slots q) y i).1 = false ∧ spill B (slots q) y i = 0 := by
  have hn : (back B (slots q) y i).1 ≠ true := by
    intro he
    obtain ⟨u,hu⟩ := (flag_iff _ _ _ _).mp he
    obtain ⟨⟨v,t⟩,rfl⟩ := finProdFinEquiv.surjective u
    rw [cells_at] at hu
    have hs := ((destination_iff _ _ _ _ _).mp hu.symm).1
    rw [slots,mask,h.2 _ hi,blank,outer_letters] at hs
    obtain ⟨a,_,ha⟩ := Option.map_eq_some_iff.mp hs
    exact (key_lt a).ne ha
  refine ⟨Bool.eq_false_iff.mpr hn,?_⟩
  rw [spill,if_neg hn,h.2 _ hi,blank,body_eq]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Code
section

/-! Linear Boolean preprocessing of occupied and inactive letters. The
complement of the mask is stored verbatim and the selected sites are cleared. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

open BitCircuit RoutingCircuit
def unlit (v : CharAt (p+1) w) : CharAt p w :=
  letters (2^w) (low (outer v)) (inner v)

theorem unlit_lit (u : CharAt p w) : unlit (lit u) = u := by
  rw [unlit,lit,outer_letters,inner_letters,low_key,letters_recover]

theorem low_cost (p : ℕ) : HasCost (low (p:=p)) 0 := by
  let e : Fin (width (Word p)) → Fin (width (Word (p+1))) := fun i =>
    ⟨i.val,by exact ((i.isLt.trans_eq (SortedJoin.width_word p)).trans (Nat.lt_succ_self p)).trans_eq (SortedJoin.width_word _).symm⟩
  apply HasCost.rewire e
  intro v
  funext i
  have hi : i.val < p := i.isLt.trans_eq (SortedJoin.width_word p)
  simp only [Function.comp_apply,SortedJoin.code_word,low,e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem lit_cost (p w : ℕ) : HasCost (lit (p:=p) (w:=w)) ((p+1)*2) := by
  have h := decode_cost p w
  have hd := (key_cost p).comp ((HasCost.fst _ _).comp h)
  have he := (encode_cost (p+1) w).comp (hd.pair ((HasCost.snd _ _).comp h))
  exact he.mono (by omega)

theorem unlit_cost (p w : ℕ) : HasCost (unlit (p:=p) (w:=w)) 0 := by
  have h := decode_cost (p+1) w
  have hd := (low_cost p).comp ((HasCost.fst _ _).comp h)
  have hh := (encode_cost p w).comp (hd.pair ((HasCost.snd _ _).comp h))
  exact hh.mono (by omega)

abbrev Initial (p w K : ℕ) := Bits K × Source p w K
abbrev Ready (p w K : ℕ) := Initial p w K × Source (p+1) w K

def keep (s : Bits K) (x : Source p w K) : Source p w K :=
  fun i => if s i then 0 else x i

def separate (z : Initial p w K) : Ready p w K :=
  ((z.1,keep z.1 z.2),tag z.1 z.2)

def combine (z : Ready p w K) : Initial p w K :=
  (z.1.1,fun i => if z.1.1 i then unlit (z.2 i) else z.1.2 i)

theorem recover (z : Initial p w K) : combine (separate z) = z := by
  refine Prod.ext rfl ?_
  funext i
  simp only [combine,separate,keep,tag]
  split_ifs <;> simp only [unlit_lit]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Separate
section

/-! Forward and backward Boolean networks for the entire mask, with
a gate cost linear in capacity and in register width. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

open BitCircuit RoutingCircuit
def preCost (p w K : ℕ) := K * (3*width (CharAt p w)+2) +
  K * (3*width (CharAt (p+1) w)+2+(p+1)*2)
def postCost (p w K : ℕ) := K * (3*width (CharAt p w))

theorem pre (p w K : ℕ) :
    From (fun z : Initial p w K => z) separate (preCost p w K) := by
  have h := From.self (fun z : Initial p w K => z)
  have ha : From (fun z : Initial p w K => z) (fun z => keep z.1 z.2)
      (K*(3*width (CharAt p w)+2)) := by
    apply From.tab
    intro i
    have hm := h.fst.get i
    have hv := h.snd.get i
    have hc := h.map (HasCost.const _ (0 : CharAt p w))
    exact ((hm.pair (hc.pair hv)).map (RoutingCircuit.select _)).weaken (by omega)
  have hb : From (fun z : Initial p w K => z) (fun z => tag z.1 z.2)
      (K*(3*width (CharAt (p+1) w)+2+(p+1)*2)) := by
    apply From.tab
    intro i
    have hm := h.fst.get i
    have hv := (h.snd.get i).map (lit_cost p w)
    have hc := h.map (HasCost.const _ (blank p w))
    exact ((hm.pair (hv.pair hc)).map (RoutingCircuit.select _)).weaken (by omega)
  exact ((h.fst.pair ha).pair hb).weaken (by unfold preCost; omega)

theorem post (p w K : ℕ) :
    From (separate (p:=p) (w:=w) (K:=K)) (fun z => z) (postCost p w K) := by
  have h := From.self (fun z : Ready p w K => z)
  have hc : From (fun z : Ready p w K => z) (fun z => (combine z).2)
      (K*(3*width (CharAt p w))) := by
    apply From.tab
    intro i
    exact ((h.fst.fst.get i).select ((h.snd.get i).map (unlit_cost p w))
      (h.fst.snd.get i)).weaken (by omega)
  have hh : From (fun z : Ready p w K => z) combine (postCost p w K) :=
    (h.fst.fst.pair hc).weaken (by unfold postCost; omega)
  obtain ⟨f,hf,hg⟩ := hh
  exact ⟨f,hf,fun z => (hg _).trans (recover z)⟩

theorem separate_injective : Function.Injective (separate (p:=p) (w:=w) (K:=K)) :=
  Function.LeftInverse.injective (g:=combine) recover

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Route
section

/-! One reversible group bank covers all length choices, including
coherent masks, arbitrary spare letters and coherent sparse addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

open BitCircuit RoutingCircuit
open NandCompiler (ket)
open PulseSparse (codeQ)

abbrev Job (p w K m : ℕ) := Requests p m × Initial p w K
abbrev Raw (p w K m : ℕ) := (Fin m → Word (p+1+1)) × Initial p w K
abbrev Out (p w K m B : ℕ) := Initial p w K × PulseRoute.Layout (p+1) w K m B

def start (z : Job p w K m) : Raw p w K m := (codeQ (slots z.1),z.2)

def finish (B : ℕ) (z : Job p w K m) : Out p w K m B :=
  ((separate z.2).1,bank B (slots z.1) (separate z.2).2)

def line (z : Job p w K m) := (slots z.1,(separate z.2).2)

theorem send (p w K m B : ℕ) :
    From (start (p:=p) (w:=w) (K:=K) (m:=m)) (finish B)
      (preCost p w K + forwardCost (p+1) w K m B) := by
  let step := fun z : Job p w K m => ((start z).1,separate z.2)
  have h := From.self (start (p:=p) (w:=w) (K:=K) (m:=m))
  have h₁ : From start step (preCost p w K) :=
    (h.fst.pair (h.snd.trans ((pre p w K).restrict Prod.snd))).weaken (by omega)
  have g := From.self step
  have h₂ := (PulseRoute.forward (p+1) w K m B).restrict (line (p:=p) (w:=w) (K:=K) (m:=m))
  exact h₁.trans ((g.snd.fst.pair ((g.fst.pair g.snd.snd).trans h₂)).weaken (by omega))

theorem retrieve (p w K m B : ℕ) :
    From (finish (p:=p) (w:=w) (K:=K) (m:=m) B) start
      (reverseCost (p+1) w K m B + postCost p w K) := by
  let step := fun z : Job p w K m => ((separate z.2).1,raw (line z))
  have h := From.self (finish (p:=p) (w:=w) (K:=K) (m:=m) B)
  have h₁ := (PulseRoute.backward (p+1) w K m B).restrict (line (p:=p) (w:=w) (K:=K) (m:=m))
  have h₂ : From (finish B) step (reverseCost (p+1) w K m B) :=
    (h.fst.pair (h.snd.trans h₁)).weaken (by omega)
  have g := From.self step
  have h₃ := (post p w K).restrict (fun z : Job p w K m => z.2)
  exact h₂.trans ((g.snd.fst.pair ((g.fst.pair g.snd.snd).trans h₃)).weaken (by omega))

def fee (p w K m B : ℕ) := 192*(preCost p w K + forwardCost (p+1) w K m B +
  (reverseCost (p+1) w K m B + postCost p w K)) + 3*(width (Raw p w K m)+width (Out p w K m B))

theorem physical (p w K m B : ℕ) :
    Reach (fun z : Job p w K m => ket (code (start z)))
      (fun z => ket (code (finish B z))) (fee p w K m B) :=
  Reach.of_from (send p w K m B) (retrieve p w K m B)

theorem finish_inj (B : ℕ) : Function.Injective (finish (p:=p) (w:=w) (K:=K) (m:=m) B) := by
  obtain ⟨f,_,hf⟩ := retrieve p w K m B
  intro z v h
  have hh := (hf z).symm.trans ((congrArg f h).trans (hf v))
  have ht : (start z).2 = (start v).2 := congrArg Prod.snd hh
  refine Prod.ext ?_ ht
  funext i
  have hi : slots z.1 i = slots v.1 i :=
    PulseSparse.addr_inj (congrFun (congrArg Prod.fst hh) i)
  unfold slots at hi
  cases hz : z.1 i <;> cases hv : v.1 i <;>
    simp only [hz,hv,Option.map_some,Option.map_none,Option.some.injEq,key_inj.eq_iff] at hi <;>
    simp_all

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Live
section

/-! Interpret any physical word as a subword on the occupied sites
with an arbitrary assignment to the complementary sites. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

open SiteWidth (wordEquiv Outside)
abbrev Spare (p w : ℕ) (s : Bits K) := Outside (occupied s) (2*(2^p*2^w))

def live (s : Bits K) (z : Spare p w s) (v : Source p w (occupied s).card) : Source p w K :=
  (wordEquiv (occupied s)).symm (z,v)

theorem live_at (s : Bits K) (z : Spare p w s) (v : Source p w (occupied s).card) :
    live s z v ∘ (occupied s).orderEmbOfFin rfl = v :=
  congrArg Prod.snd ((wordEquiv (occupied s)).apply_symm_apply (z,v))

theorem live_tracks (s : Bits K) (z : Spare p w s) (v : Source p w (occupied s).card) :
    Tracks ((occupied s).orderEmbOfFin rfl) v (tag s (live s z v)) := by
  have h := tracked s (live s z v)
  dsimp only at h
  rw [live_at] at h
  exact h

theorem live_keep (s : Bits K) (z : Spare p w s)
    (u v : Source p w (occupied s).card) :
    keep s (live s z u) = keep s (live s z v) := by
  funext i
  by_cases hs : s i = true
  · simp only [keep,hs,if_true]
  have hn : i ∉ occupied s := fun hi => hs (Finset.mem_filter.mp hi).2
  simp only [keep,hs,live,wordEquiv,Equiv.coe_fn_symm_mk,dif_neg hn]

def sendLive (q : Requests p m) (s : Bits K) (z : Spare p w s)
    (v : Source p w (occupied s).card) : Job p w K m := (q,s,live s z v)

theorem injectLive (q : Requests p m) (s : Bits K) (z : Spare p w s) :
    Function.Injective (sendLive q s z) := by
  intro u v he
  have h : live s z u = live s z v :=
    congrArg (fun x : Job p w K m => x.2.2) he
  exact (live_at s z u).symm.trans ((congrArg (· ∘ (occupied s).orderEmbOfFin rfl) h).trans
    (live_at s z v))

theorem live_cell (hu : Unique q) (s : Bits K) (z : Spare p w s)
    (v : Source p w (occupied s).card) (t : Fin m) (B : ℕ) :
    let out := (finish B (sendLive q s z v)).2.2 t
    let row := (bank B q v).2 t
    out.1.val = row.1.val ∧ out.2 = row.2 := by
  have h := live_tracks s z v
  exact ⟨h.rowLength hu t,funext (h.payload_eq hu t)⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Stay
section

/-! No mask, spectator, inactive letter, other row or occupancy count
depends on the contents of a non-overflowing row. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

theorem Tracks.congr {x' : Source p w k} {y' : Source (p+1) w K}
    (h : Tracks e x y) (h' : Tracks e x' y')
    (hm : mask x = mask x') (ho : ∀ i, mask x i ≠ a → x i = x' i) :
    mask y = mask y' ∧ ∀ i, mask y i ≠ key a → y i = y' i := by
  constructor
  · funext i
    by_cases hr : i ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hr
      rw [h.mask_eq,hm,h'.mask_eq]
    · rw [mask,mask,h.2 _ hr,h'.2 _ hr]
  · intro i hi
    by_cases hr : i ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hr
      rw [h.mask_eq,key_inj.ne_iff] at hi
      rw [h.1,h'.1,ho _ hi]
    · rw [h.2 _ hr,h'.2 _ hr]

def untouched (t : Fin m) (u v : Out p w K m B) :=
  u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (∀ j, j ≠ t → u.2.2 j = v.2.2 j) ∧
    (u.2.2 t).1 = (v.2.2 t).1

theorem preserves (hu : Unique q) (ht : q t = some a) (s : Bits K) (z : Spare p w s)
    {u v : Source p w (occupied s).card}
    (hm : mask u = mask v) (hs : (packed a u).1.card ≤ B)
    (ho : ∀ i, mask u i ≠ a → u i = v i) :
    untouched t (finish B (sendLive q s z u)) (finish B (sendLive q s z v)) := by
  have h := live_tracks s z u
  obtain ⟨hf,hg⟩ := h.congr (live_tracks s z v) hm ho
  have hq : slots q t = some (key a) := by rw [slots,ht]; rfl
  exact ⟨Prod.ext rfl (live_keep s z u v),
    meta_congr _ (slots_unique hu) t (key a) hq hf ((h.size a).trans_le hs) hg,
    other_congr _ _ (slots_unique hu) t (key a) hq hf hg,
    congrFun (mask_congr B _ hf).2.1 t⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Fiber
section

/-! Once the active sites and their complement have been fixed, a
single routed row carries exactly the original compact subword.
Its complement is unchanged upon varying the short input. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

open SiteWidth (Outside)
open PulseCompact (OutsideOnly)
open BitCircuit
open scoped Classical
variable (s : Bits K) (z : Spare p w s) (a : Word p)
  (S : Finset (Fin (occupied s).card)) (v : Outside S (2*(2^p*2^w)))
  (hv : OutsideOnly (letters (2^w) a) S v)

def fiber (q : Requests p m) (u : Tableaux.Word S.card (2*2^w)) :=
  sendLive q s z (family a S v u)

include hv in
theorem row_exact (hu : Unique q) (ht : q t = some a)
    (u : Tableaux.Word S.card (2*2^w)) (B : ℕ) :
    let out := finish B (fiber s z a S v q u)
    ((out.2.2 t).1.val = S.card) ∧
      ∀ j : Fin B, ((out.2.2 t).2 j).val =
        if h : S.card ≤ B ∧ j.val < S.card then (u ⟨j.val,h.2⟩).val else 0 := by
  intro out
  obtain ⟨hl,hp⟩ := live_cell hu s z (family a S v u) t B
  refine ⟨hl.trans ((length_exact _ hu _ _ _ ht).trans (congrArg Finset.card
    (family_size _ _ _ hv u))),?_⟩
  intro j
  unfold out fiber
  rw [hp,bank_some _ hu _ _ _ ht,packed_family _ _ _ hv u]

include hv in
theorem change_row (hu : Unique q) (ht : q t = some a) (hs : S.card ≤ B)
    (u u' : Tableaux.Word S.card (2*2^w)) :
    untouched t (finish B (fiber s z a S v q u)) (finish B (fiber s z a S v q u')) := by
  obtain ⟨hm,ho⟩ := family_invariant a S v hv u u'
  exact preserves hu ht s z hm (by rw [family_size _ _ _ hv u]; exact hs) ho

include hv in
theorem row_overflow (hu : Unique q) (ht : q t = some a) (hs : B < S.card)
    (u : Tableaux.Word S.card (2*2^w)) :
    let out := finish B (fiber s z a S v q u)
    (∀ j, (out.2.2 t).2 j = 0) ∧
    ∀ i ∈ S, (out.2.1.2 ((occupied s).orderEmbOfFin rfl i)).2.2 =
      PulseRoute.body (family a S v u i) := by
  intro out
  have he := row_exact s z a S v hv hu ht u B
  constructor
  · intro i
    apply Fin.ext
    exact (he.2 i).trans (dif_neg (fun h => hs.not_ge h.1))
  intro i hi
  have h := live_tracks s z (family a S v u)
  exact (h.spill_eq hu i B).trans (overflow_spill q hu _ i (by
    rw [(family_mask _ _ _ hv u i).mpr hi,family_size _ _ _ hv u]
    exact hs))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Cost
section

/-! The address tag and all retained complement wires are charged.
Neither gate count nor auxiliary width uses the number of possible masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

open BitCircuit
variable {N : ℕ}

theorem letter_width (p w : ℕ) : width (CharAt p w) = p+w+1 := by
  change Nat.clog 2 (2*(2^p*2^w)) = _
  rw [← pow_add,← pow_succ',Nat.clog_pow _ _ (by decide)]

theorem initial_width (p w K : ℕ) :
    width (Initial p w K) = K*1+K*(p+w+1) := by
  unfold Initial
  rw [width_product,source_width]
  unfold Bits
  rw [width_function,Fintype.card_fin]
  rfl

theorem fee_diff (p w K m B : ℕ) :
    fee p w K m B ≤ PulseRoute.price (p+1) w K m B +
      K*(3000*(p+w+3)) := by
  unfold fee preCost postCost Raw Out PulseRoute.price inputWidth
  rw [letter_width,letter_width,width_product,width_product (Initial p w K) _,initial_width,output_width,
    width_function,Fintype.card_fin,SortedJoin.width_word]
  ring_nf
  omega

theorem fee_bound (p w K : ℕ) (hm : 0 < m) (hB : 0 < B) (hn : K+m*B ≤ N) :
    fee p w K m B ≤ 603000*mass (p+1) w N := by
  have hN : 0 < N := (Nat.lt_add_left K (Nat.mul_pos hm hB)).trans_le hn
  have ht := mass_bound (c:=3000) (p:=p+1) (w:=w) (t:=3000*(p+w+3)) hN
    (show K ≤ N by omega) (by unfold span; omega)
  exact (fee_diff p w K m B).trans
    ((Nat.add_le_add (price_bound (p+1) w K hm hB hn) ht).trans_eq (by ring))

theorem reversible (p w K : ℕ) (hm : 0 < m) (hB : 0 < B) (hn : K+m*B ≤ N) :
    PhysicalRouting.Reversible (start (p:=p) (w:=w) (K:=K) (m:=m)) (finish B)
      (603000*mass (p+1) w N) := by
  apply PhysicalRouting.realize (send _ _ _ _ _) (retrieve _ _ _ _ _)
  refine le_trans ?_ (fee_bound _ _ _ hm hB hn)
  unfold fee
  omega

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Port
section

/-! A fixed Count (K+m) port for every effective word length.
The output bits of the common sorting network feed the row circuit directly. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute
open PulseSparse (Requests key stop key_lt key_inj)
open PulseCompact (letters)
variable {p w k K m : ℕ}

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}
variable {B : ℕ} {q : Requests p m} {a : Word p} {t : Fin m}

open PulseCompact (mask_le OutsideOnly)
open SiteWidth (Outside)
variable {κ τ b : ℕ}
variable (s : Bits K) (z : Spare p w s) (a : Word p)
  (S : Finset (Fin (occupied s).card)) (v : Outside S (2*(2^p*2^w)))
  (hv : OutsideOnly (letters (2^w) a) S v)

theorem capacity (S : Finset (Fin (occupied s).card)) : S.card ≤ K :=
  (mask_le le_rfl S).trans (mask_le le_rfl (occupied s))

def member (m : ℕ) (u : Tableaux.Word S.card (2*2^w))
    (f : DigitalPulse.Arithmetic.Input (2^w) κ τ) :
    Row K (2^widthN (K+m)) (2^w) κ τ :=
  ⟨S.card,capacity s S,(capacity s S).trans_lt (cap_count K m),u,f⟩

include hv in
theorem port (hu : Unique q) (ht : q t = some a) (b : ℕ)
    (u : Tableaux.Word S.card (2*2^w)) (f : DigitalPulse.Arithmetic.Input (2^w) κ τ) :
    (member s S m u f).src b (cap_letters w) (by positivity) =
      (f,(finish (b^2) (fiber s z a S v q u)).2.2 t) := by
  have he := row_exact s z a S v hv hu ht u (b^2)
  refine Prod.ext rfl (Prod.ext (Fin.ext he.1.symm) ?_)
  funext i
  apply Fin.ext
  exact ((member s S m u f).digits_val b (cap_letters w)
    (by positivity) i).trans (he.2 i).symm

theorem row_src (hu : Unique q) (ht : q t = some a) (b : ℕ)
    (u : Source p w (occupied s).card) (f : DigitalPulse.Arithmetic.Input (2^w) κ τ) :
    let x := packed a u
    (member s x.1 m x.2.2 f).src b (cap_letters w) (by positivity) =
      (f,(finish (b^2) (sendLive q s z u)).2.2 t) := by
  intro x
  have hh := port s z a x.1 x.2.1.val x.2.1.property hu ht b x.2.2 f
  have he : family a x.1 x.2.1.val x.2.2 = u := packed_insert a u
  unfold fiber at hh
  rw [he] at hh
  exact hh

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Physical
section

/-! A common address network for dense and sparse rows. The physical
inverse restores masks, addresses and all complementary letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model RoutingRecord PulseRoute BitCircuit
open PulseSparse (Requests)
open PulseCompact (letters OutsideOnly)
open SiteWidth (Outside)

variable {m b N : ℕ}

theorem all_masks (p w K κ τ : ℕ) (hm : 0 < m) (hb : 0 < b) (hn : K+m*b^2 ≤ N) :
    let B := b^2
    let G := 603000*mass (p+1) w N
    PhysicalRouting.Reversible (start (p:=p) (w:=w) (K:=K) (m:=m)) (finish B) G ∧
    Function.Injective (finish (p:=p) (w:=w) (K:=K) (m:=m) B) ∧
    ∀ (q : Requests p m), Unique q → ∀ (t : Fin m) (a : Word p), q t = some a →
      ∀ (s : Bits K) (z : Spare p w s) (S : Finset (Fin (occupied s).card))
      (v : Outside S (2*(2^p*2^w))), OutsideOnly (letters (2^w) a) S v →
      ∀ (u : Tableaux.Word S.card (2*2^w)) (f : DigitalPulse.Arithmetic.Input (2^w) κ τ),
        let out := finish B (fiber s z a S v q u)
        (member s S m u f).src b (cap_letters w) (by positivity) = (f,out.2.2 t) ∧
        (out.2.2 t).1.val = S.card ∧
        (S.card ≤ B → ∀ u', untouched t out (finish B (fiber s z a S v q u'))) ∧
        (B < S.card → (∀ j, (out.2.2 t).2 j = 0) ∧
          ∀ i ∈ S, (out.2.1.2 ((occupied s).orderEmbOfFin rfl i)).2.2 =
            PulseRoute.body (family a S v u i)) := by
  refine ⟨reversible p w K hm (pow_pos hb _) hn,finish_inj _,?_⟩
  intro q hu t a ht s z S v hv u f
  exact ⟨port s z a S v hv hu ht b u f,(row_exact s z a S v hv hu ht u _).1,
    fun h u' => change_row s z a S v hv hu ht h u u',fun h => row_overflow s z a S v hv hu ht h u⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Frame
section

/-! The mask and unused letters index a summand. They are data on the
common physical wires, including for the unoccupied summand. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open scoped Classical
variable {K k l p w m B : ℕ} {a : Word p}

inductive Frame (p w K : ℕ) : ℕ → Type
  | sites (s : Bits K) (z : Spare p w s) : Frame p w K (occupied s).card

namespace Frame

def fill : {k : ℕ} → Frame p w K k → Source p w k → Initial p w K
  | _, .sites s z, u => (s, live s z u)

theorem le (c : Frame p w K k) : k ≤ K := by
  cases c with
  | sites s z => exact mask_le le_rfl (occupied s)

theorem inj (c : Frame p w K k) : Function.Injective c.fill := by
  cases c with
  | sites s z =>
    intro u v h
    exact injectLive (m:=0) (fun _ => none) s z (congrArg (fun x => ((fun _ => none),x)) h)

def out (c : Frame p w K k) (q : Requests p m) (B : ℕ) (x : Source p w k) :=
  finish B (q,c.fill x)

theorem cell (c : Frame p w K k) (q : Requests p m) (hu : Unique q)
    (x : Source p w k) (t : Fin m) (B : ℕ) :
    ((c.out q B x).2.2 t).2 = ((bank B q x).2 t).2 := by
  cases c with
  | sites s z => exact (live_cell hu s z x t B).2

def rest (c : Frame p w K k) (q : Requests p m) (t : Fin m) (B : ℕ) (x : Source p w k) :=
  let o := c.out q B x
  ((o.1,o.2.1),fun j : {j : Fin m // j ≠ t} => o.2.2 j.val)

theorem rest_eq (c : Frame p w K k) (q : Requests p m) (t : Fin m) {x y : Source p w k}
    (h : c.rest q t B x = c.rest q t B y)
    (hv : ((c.out q B x).2.2 t).2 = ((c.out q B y).2.2 t).2) : x = y := by
  have he := congrArg Prod.fst h
  have hd : (c.out q B x).2.1 = (c.out q B y).2.1 := congrArg Prod.snd he
  have hm : mask (separate (c.fill x)).2 = mask (separate (c.fill y)).2 := by
    funext i
    have hi := congrArg Prod.fst (congrFun (congrArg Prod.snd hd) i)
    exact hi
  apply c.inj
  suffices (q,c.fill x) = (q,c.fill y) from congrArg Prod.snd this
  apply finish_inj B
  have h₁ := congrArg Prod.fst he
  refine Prod.ext h₁ (Prod.ext hd ?_)
  funext j
  by_cases hj : j = t
  · subst j
    exact Prod.ext (congrFun (mask_congr B (slots q) hm).2.1 t) hv
  exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩

end Frame

end FourierSchur.PulseSlot.Variable

end
end
