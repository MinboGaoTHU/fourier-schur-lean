import Reference.PulseCircuits.Run
import Reference.RowOperations.LastRow
import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.SparsePulses.Resources
import Reference.SparsePulses.PlaceProgram

-- Pulse Slot Masks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    merge s t z x y = merge t s (reverseRest z) y x := by sorry

def extract (s t : Finset (Fin n)) (w : Word n j) :
    Rest s t j × Word s.card j × Word t.card j :=
  ((wordEquiv (s ∪ t) w).1,(wordEquiv s w).2,(wordEquiv t w).2)

theorem extract_merge (hst : Disjoint s t) (z : Rest s t j)
    (x : Word s.card j) (y : Word t.card j) :
    extract s t (merge s t z x y) = (z,x,y) := by sorry

theorem merge_extract (s t : Finset (Fin n)) (w : Word n j) :
    merge s t (extract s t w).1 (extract s t w).2.1 (extract s t w).2.2 = w := by sorry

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
    ∑ z : Rest s t j, ‖slice s t z v‖^2 = ‖v‖^2 := by sorry

end FourierSchur.PulseSlot.Masked

end
end

-- Pulse Slot Variable Group
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem lit_inj : Function.Injective (lit (p:=p) (w:=w)) := by sorry

def tag (s : Bits K) (x : Source p w K) : Source (p+1) w K :=
  fun i => if s i then lit (x i) else blank p w

def slots (q : Requests p m) : Requests (p+1) m := fun i => (q i).map key

theorem slots_unique {q : Requests p m} (hu : Unique q) : Unique (slots q) := by sorry

def Tracks (e : Fin k ↪o Fin K) (x : Source p w k) (y : Source (p+1) w K) :=
  (∀ i, y (e i) = lit (x i)) ∧ (∀ i, i ∉ Set.range e → y i = blank p w)

def occupied (s : Bits K) : Finset (Fin K) := Finset.univ.filter (fun i => s i)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Tracks e (x ∘ e) (tag s x) := by sorry

variable {e : Fin k ↪o Fin K} {x : Source p w k} {y : Source (p+1) w K}

theorem Tracks.selected (h : Tracks e x y) (a : Word p) :
    (packed (key a) y).1 = (packed a x).1.image e := by sorry

theorem Tracks.size (h : Tracks e x y) (a : Word p) :
    (packed (key a) y).1.card = (packed a x).1.card := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    e (S.orderIsoOfFin rfl i).val = (T.orderIsoOfFin rfl j).val := by sorry

theorem Tracks.letter (h : Tracks e x y) (a : Word p)
    (i : Fin (packed a x).1.card) (j : Fin (packed (key a) y).1.card) (he : i.val = j.val) :
    (packed (key a) y).2.2 j = (packed a x).2.2 i := by sorry

theorem Tracks.position_eq (h : Tracks e x y) (q : Requests p m) (i : Fin k) :
    (position (slots q) y (e i)).val = (position q x i).val := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    mask y (e i) = key (mask x i) := by sorry

theorem Tracks.request (h : Tracks e x y) (q : Requests p m) (t : Fin m) (i : Fin k) :
    slots q t = some (mask y (e i)) ↔ q t = some (mask x i) := by sorry

theorem Tracks.rowLength (h : Tracks e x y) (hu : Unique q) (t : Fin m) :
    (PulseRoute.length (slots q) y t).val = (PulseRoute.length q x t).val := by sorry

theorem Tracks.payload_eq (h : Tracks e x y) (hu : Unique q) (t : Fin m) (j : Fin B) :
    ((bank B (slots q) y).2 t).2 j = ((bank B q x).2 t).2 j := by sorry

theorem Tracks.fit_eq (h : Tracks e x y) (hu : Unique q) (t : Fin m) (B : ℕ) :
    fit B (slots q) y t = fit B q x t := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Spill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    index q x i = destination q x t j := by sorry

theorem Tracks.hit_eq (h : Tracks e x y) (hu : Unique q) (i : Fin k) (B : ℕ) :
    (back B (slots q) y (e i)).1 = (back B q x i).1 := by sorry

theorem Tracks.spill_eq (h : Tracks e x y) (hu : Unique q) (i : Fin k) (B : ℕ) :
    spill B (slots q) y (e i) = spill B q x i := by sorry

theorem Tracks.idle (h : Tracks e x y) (q : Requests p m) (i : Fin K)
    (hi : i ∉ Set.range e) (B : ℕ) :
    (back B (slots q) y i).1 = false ∧ spill B (slots q) y i = 0 := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem unlit_lit (u : CharAt p w) : unlit (lit u) = u := by sorry

theorem low_cost (p : ℕ) : HasCost (low (p:=p)) 0 := by sorry

theorem lit_cost (p w : ℕ) : HasCost (lit (p:=p) (w:=w)) ((p+1)*2) := by sorry

theorem unlit_cost (p w : ℕ) : HasCost (unlit (p:=p) (w:=w)) 0 := by sorry

abbrev Initial (p w K : ℕ) := Bits K × Source p w K
abbrev Ready (p w K : ℕ) := Initial p w K × Source (p+1) w K

def keep (s : Bits K) (x : Source p w K) : Source p w K :=
  fun i => if s i then 0 else x i

def separate (z : Initial p w K) : Ready p w K :=
  ((z.1,keep z.1 z.2),tag z.1 z.2)

def combine (z : Ready p w K) : Initial p w K :=
  (z.1.1,fun i => if z.1.1 i then unlit (z.2 i) else z.1.2 i)

theorem recover (z : Initial p w K) : combine (separate z) = z := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Separate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From (fun z : Initial p w K => z) separate (preCost p w K) := by sorry

theorem post (p w K : ℕ) :
    From (separate (p:=p) (w:=w) (K:=K)) (fun z => z) (postCost p w K) := by sorry

theorem separate_injective : Function.Injective (separate (p:=p) (w:=w) (K:=K)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (preCost p w K + forwardCost (p+1) w K m B) := by sorry

theorem retrieve (p w K m B : ℕ) :
    From (finish (p:=p) (w:=w) (K:=K) (m:=m) B) start
      (reverseCost (p+1) w K m B + postCost p w K) := by sorry

def fee (p w K m B : ℕ) := 192*(preCost p w K + forwardCost (p+1) w K m B +
  (reverseCost (p+1) w K m B + postCost p w K)) + 3*(width (Raw p w K m)+width (Out p w K m B))

theorem physical (p w K m B : ℕ) :
    Reach (fun z : Job p w K m => ket (code (start z)))
      (fun z => ket (code (finish B z))) (fee p w K m B) := by sorry

theorem finish_inj (B : ℕ) : Function.Injective (finish (p:=p) (w:=w) (K:=K) (m:=m) B) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Live
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    live s z v ∘ (occupied s).orderEmbOfFin rfl = v := by sorry

theorem live_tracks (s : Bits K) (z : Spare p w s) (v : Source p w (occupied s).card) :
    Tracks ((occupied s).orderEmbOfFin rfl) v (tag s (live s z v)) := by sorry

theorem live_keep (s : Bits K) (z : Spare p w s)
    (u v : Source p w (occupied s).card) :
    keep s (live s z u) = keep s (live s z v) := by sorry

def sendLive (q : Requests p m) (s : Bits K) (z : Spare p w s)
    (v : Source p w (occupied s).card) : Job p w K m := (q,s,live s z v)

theorem injectLive (q : Requests p m) (s : Bits K) (z : Spare p w s) :
    Function.Injective (sendLive q s z) := by sorry

theorem live_cell (hu : Unique q) (s : Bits K) (z : Spare p w s)
    (v : Source p w (occupied s).card) (t : Fin m) (B : ℕ) :
    let out := (finish B (sendLive q s z v)).2.2 t
    let row := (bank B q v).2 t
    out.1.val = row.1.val ∧ out.2 = row.2 := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Stay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    mask y = mask y' ∧ ∀ i, mask y i ≠ key a → y i = y' i := by sorry

def untouched (t : Fin m) (u v : Out p w K m B) :=
  u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (∀ j, j ≠ t → u.2.2 j = v.2.2 j) ∧
    (u.2.2 t).1 = (v.2.2 t).1

theorem preserves (hu : Unique q) (ht : q t = some a) (s : Bits K) (z : Spare p w s)
    {u v : Source p w (occupied s).card}
    (hm : mask u = mask v) (hs : (packed a u).1.card ≤ B)
    (ho : ∀ i, mask u i ≠ a → u i = v i) :
    untouched t (finish B (sendLive q s z u)) (finish B (sendLive q s z v)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        if h : S.card ≤ B ∧ j.val < S.card then (u ⟨j.val,h.2⟩).val else 0 := by sorry

include hv in
theorem change_row (hu : Unique q) (ht : q t = some a) (hs : S.card ≤ B)
    (u u' : Tableaux.Word S.card (2*2^w)) :
    untouched t (finish B (fiber s z a S v q u)) (finish B (fiber s z a S v q u')) := by sorry

include hv in
theorem row_overflow (hu : Unique q) (ht : q t = some a) (hs : B < S.card)
    (u : Tableaux.Word S.card (2*2^w)) :
    let out := finish B (fiber s z a S v q u)
    (∀ j, (out.2.2 t).2 j = 0) ∧
    ∀ i ∈ S, (out.2.1.2 ((occupied s).orderEmbOfFin rfl i)).2.2 =
      PulseRoute.body (family a S v u i) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem letter_width (p w : ℕ) : width (CharAt p w) = p+w+1 := by sorry

theorem initial_width (p w K : ℕ) :
    width (Initial p w K) = K*1+K*(p+w+1) := by sorry

theorem fee_diff (p w K m B : ℕ) :
    fee p w K m B ≤ PulseRoute.price (p+1) w K m B +
      K*(3000*(p+w+3)) := by sorry

theorem fee_bound (p w K : ℕ) (hm : 0 < m) (hB : 0 < B) (hn : K+m*B ≤ N) :
    fee p w K m B ≤ 603000*mass (p+1) w N := by sorry

theorem reversible (p w K : ℕ) (hm : 0 < m) (hB : 0 < B) (hn : K+m*B ≤ N) :
    PhysicalRouting.Reversible (start (p:=p) (w:=w) (K:=K) (m:=m)) (finish B)
      (603000*mass (p+1) w N) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem capacity (S : Finset (Fin (occupied s).card)) : S.card ≤ K := by sorry

def member (m : ℕ) (u : Tableaux.Word S.card (2*2^w))
    (f : DigitalPulse.Arithmetic.Input (2^w) κ τ) :
    Row K (2^widthN (K+m)) (2^w) κ τ :=
  ⟨S.card,capacity s S,(capacity s S).trans_lt (cap_count K m),u,f⟩

include hv in
theorem port (hu : Unique q) (ht : q t = some a) (b : ℕ)
    (u : Tableaux.Word S.card (2*2^w)) (f : DigitalPulse.Arithmetic.Input (2^w) κ τ) :
    (member s S m u f).src b (cap_letters w) (by positivity) =
      (f,(finish (b^2) (fiber s z a S v q u)).2.2 t) := by sorry

theorem row_src (hu : Unique q) (ht : q t = some a) (b : ℕ)
    (u : Source p w (occupied s).card) (f : DigitalPulse.Arithmetic.Input (2^w) κ τ) :
    let x := packed a u
    (member s x.1 m x.2.2 f).src b (cap_letters w) (by positivity) =
      (f,(finish (b^2) (sendLive q s z u)).2.2 t) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            PulseRoute.body (family a S v u i)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem le (c : Frame p w K k) : k ≤ K := by sorry

theorem inj (c : Frame p w K k) : Function.Injective c.fill := by sorry

def out (c : Frame p w K k) (q : Requests p m) (B : ℕ) (x : Source p w k) :=
  finish B (q,c.fill x)

theorem cell (c : Frame p w K k) (q : Requests p m) (hu : Unique q)
    (x : Source p w k) (t : Fin m) (B : ℕ) :
    ((c.out q B x).2.2 t).2 = ((bank B q x).2 t).2 := by sorry

def rest (c : Frame p w K k) (q : Requests p m) (t : Fin m) (B : ℕ) (x : Source p w k) :=
  let o := c.out q B x
  ((o.1,o.2.1),fun j : {j : Fin m // j ≠ t} => o.2.2 j.val)

theorem rest_eq (c : Frame p w K k) (q : Requests p m) (t : Fin m) {x y : Source p w k}
    (h : c.rest q t B x = c.rest q t B y)
    (hv : ((c.out q B x).2.2 t).2 = ((c.out q B y).2.2 t).2) : x = y := by sorry

end Frame

end FourierSchur.PulseSlot.Variable

end
end
