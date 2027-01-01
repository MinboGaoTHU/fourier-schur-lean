import Reference.Interactions.PriceChecked
import Reference.Interactions.LedgerNarrow
import Reference.Interactions.LedgerChosen
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Interactions.LayoutReady
import Reference.SchurTransform.TrimmingCost
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.RowOperations.RowRecursionPathRead

-- Interaction Layer Share Boxes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At length zero the physical two-word code is all zero, including
both length registers. The amplitude of this branch may be nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model BitCircuit
open NandCompiler (ket zeros)
open InteractionLayerLength
open InteractionLayerLayout (code_zero)
open RectRegisters (A)
open Tableaux (Word)
open AlphabetMask (Pair)
open PhaseLogCalls (Query)
variable {M d w : ℕ} {X : Type}

theorem empty_body (hd : 1 ≤ d) (x : Word (0 : Fin (M+1)).val d) :
    code (RowRecursionBoundary.body hd M ⟨(0 : Fin (M+1)).val,x⟩) = zeros (width (Word M d)) := by sorry

theorem empty_pad (hd : 1 ≤ d) (x : Word (0 : Fin (M+1)).val d) :
    code (pad hd (0 : Fin (M+1)) x) = zeros (A M d) := by sorry

theorem empty_port (hd : 1 ≤ d) (u : Pair (0 : Fin (M+1)).val d) :
    code (port hd (0 : Fin (M+1)) u) = zeros (A M d+A M d) := by sorry

def vacuumAmp (x : Amps M d) := ∑ u, x 0 u

theorem box_zero (hd : 1 ≤ d) (x : Amps M d) :
    box hd x 0 = vacuumAmp x • ket (zeros (A M d+A M d)) := by sorry

def live (hd : 1 ≤ d) (x : X → Amps M d) := restrict (fun i => box hd (x i))

theorem pack_live (hd : 1 ≤ d) (x : X → Amps M d) {a : X → ℂ}
    (ha : ∀ i, vacuumAmp (x i) = a i) :
    Reach (fun i => load hd (x i)) (collect a (live hd x)) (tagFee M d) := by sorry

def initial (x : UnitInput M d w) := encoded 1 (extend x.val)
def weight (x : UnitInput M d w) := vacuumAmp (initial x)

theorem forward (hd : 1 ≤ d) :
    Reach (basis (M:=M) (w:=w) hd 1)
      (collect weight (live hd initial)) (tagFee M d) := by sorry

theorem normalized (hd : 2 ≤ d) (x : UnitInput M d w) :
    ‖collect weight (live (by omega : 1 ≤ d) initial) x‖ = 1 := by sorry

variable [Nonempty (Fin d)]

def finalAmp (l : List Query) (x : UnitInput M d w) := applied l (extend x.val)

theorem backward (hd : 1 ≤ d) (l : List Query) :
    Reach (collect (M:=M) (X:=UnitInput M d w) weight (live hd (finalAmp l)))
      (result hd l) (tagFee M d) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Evolve Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An actual executable schedule for all coherent branches of the
bisection bank and for the conjugated middle product. -/
set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerRoute QueryPhysical
open Model (Bits)
open QueryCapacity (requests)
open QueryCapacityPack (Sector)
open PrefixCoordinates (Sites)
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M m d w n D : ℕ} {X : Type}
  {rs : Layer (Sites M) d} {sizes : Finset ℕ}
  (p : ℕ) (e : Fin (2*M) ≃ Sites M)
  (hl : Level m rs) (hr : Cuts rs)
  (hsize : ∀ j ∈ sizes, 0 < j) (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (t : X → ℝ) (ht : ∀ x, |t x| ≤ 1)
  (tag : X → Bits n) (u : X → QueryFlow.Sector (sector e rs w))

include hl hr hsize hj hw ht
theorem cut_schedule :
    Schedule p D (requests M sizes)
      (fun x => cutFrame p (clocks (t x)) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)))
      (fun x => cutFrame p (clocks (t x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (t x) (QueryFlow.embed e _ (u x)))) := by sorry

theorem middle_schedule (l : Fin 3) :
    let v (x : X) := rotation (field rs) (-QuerySegments.sample l) (QueryFlow.embed e _ (u x))
    Schedule p D (requests M sizes)
      (fun x => cutFrame p (clocks (-t x)) e rs m sizes (tag x) (v x))
      (fun x => cutFrame p (clocks (-t x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (-t x) (v x))) := by sorry

variable {J : Type} [Fintype J] {τ : J → Bits n}

omit ht in
theorem middle_shared (t : J → ℝ) (ht : ∀ j, |t j| ≤ 1) (hτ : Function.Injective τ)
    (u : X → J → QueryFlow.Sector (sector e rs w)) (l : Fin 3) :
    let v (x : X) (j : J) := rotation (field rs) (-QuerySegments.sample l)
      (QueryFlow.embed e _ (u x j))
    Schedule p D (requests M sizes)
      (fun x => SchurControl.store τ (fun j =>
        cutFrame p (clocks (-t j)) e rs m sizes (τ j) (v x j)))
      (fun x => SchurControl.store τ (fun j =>
        cutFrame p (clocks (-t j)) e rs m sizes (τ j)
          (QueryPrecision.evolution (hamiltonian rs) D (-t j) (v x j)))) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Share Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Full space of a layer is embedded isometrically into the two
physical padded words, retaining the actual length in both words. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model BitCircuit
open NandCompiler (ket)
open InteractionLayerLength
open RectRegisters (A)
open QuerySegmentsLayer (Full)
open PrefixCoordinates (β)
open AlphabetMask (Pair)
variable {M d w : ℕ} {X : Type}

def fullBox (hd : 1 ≤ d) (k : Positive M) (v : Full k.val.val d) :
    Space (A M d+A M d) :=
  ∑ u : Pair k.val.val d, v ((β k.val.val d).symm u) • ket (code (port hd k.val u))

theorem fullBox_sub (hd : 1 ≤ d) (k : Positive M) (u v : Full k.val.val d) :
    fullBox hd k (u-v) = fullBox hd k u - fullBox hd k v := by sorry

theorem port_injective (hd : 2 ≤ d) (k : Fin (M+1)) :
    Function.Injective (fun u => code (port (by omega : 1 ≤ d) k u)) := by sorry

theorem fullBox_norm (hd : 2 ≤ d) (k : Positive M) (v : Full k.val.val d) :
    ‖fullBox (by omega : 1 ≤ d) k v‖ = ‖v‖ := by sorry

theorem fullBox_dist (hd : 2 ≤ d) (k : Positive M) (u v : Full k.val.val d) :
    ‖fullBox (by omega : 1 ≤ d) k u - fullBox (by omega : 1 ≤ d) k v‖ = ‖u-v‖ := by sorry

abbrev FullFamily (M d : ℕ) (X : Type) := ∀ k : Positive M, X → Full k.val.val d

def stacked (hd : 1 ≤ d) (v : FullFamily M d X) (z : X × Positive M) :=
  fullBox hd z.2 (v z.2 z.1)

def unpack (x : X → Amps M d) : FullFamily M d X :=
  fun k i => WithLp.toLp 2 (fun t => x i k.val (β k.val.val d t))

theorem stacked_unpack (hd : 1 ≤ d) (x : X → Amps M d) :
    stacked hd (unpack x) = live hd x := by sorry

theorem starts (hd : 1 ≤ d) (k : Positive M) (x : UnitInput M d w) :
    fullBox hd k (QuerySegmentsTargets.data (fun _ => 0)
      (fun _ : Unit => extend x.val k.val) ()) = live hd initial (x,k) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Feed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete shared slot at full capacity. The input is the two
padded words and the output keeps just one clock alongside the pulse
controls and the concatenated word. All addresses are independent of
the length. The two bit masks truncate the live prefixes independently. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model BitCircuit QueryPhysical RoutingCircuit
open NandCompiler (ket)
open InteractionLayerLength
open RectRegisters (A)
open Tableaux (Word)
open AlphabetMask (Pair)
open PrefixCoordinates (β)
open InteractionLayerLayout (sectionAt section_state)
open SmallCycleControl (bits)
variable {M d p g : ℕ} {X : Type}

abbrev Clock (M : ℕ) := Fin (M+1)

def heads (M : ℕ) := M*(0+2+(4*Nat.clog 2 (M+1)+5))

def prefixMask (k : Clock M) : Bits M :=
  fun i => decide (i.castSucc < k)

theorem compute_prefix (M : ℕ) :
    From (fun k : Clock M => k) prefixMask (heads M) := by sorry

def masked (s : ElementaryFixed.W p) (neg : Bool) (k : Clock M) : Controls p M :=
  (s,neg,prefixMask k,prefixMask k)

theorem compute_masked (M : ℕ) (s : ElementaryFixed.W p) (neg : Bool) :
    From (fun k : Clock M => k) (masked s neg) (2+(2+(heads M+heads M))) := by sorry

def combined (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) : Word (M+M) d :=
  Fin.append (pad hd k u.1).2 (pad hd k u.2).2

def feed (hd : 1 ≤ d) (c : Clock M → Controls p M) (r : Block M d) :=
  (r.1,c r.1,combined hd r.1 r.2)

def feedCost (M d p g : ℕ) :=
  192*(g+0)+3*((A M d + A M d) + (bits M + wiresCount p M d))

theorem wires (hd : 1 ≤ d) {c : Clock M → Controls p M}
    (hc : From (fun k : Clock M => k) c g) :
    Reach (fun r : Block M d => ket (code (port hd r.1 r.2)))
      (fun r => ket (code (feed hd c r))) (feedCost M d p g) := by sorry

def joined (hd : 1 ≤ d) (x : FullFamily M d X) (z : X × Positive M) : Words M d :=
  ∑ u : Pair z.2.val.val d, EuclideanSpace.single (combined hd z.2.val u)
    (x z.2 z.1 ((β z.2.val.val d).symm u))

def prepared (hd : 1 ≤ d) (c : Clock M → Controls p M) (x : FullFamily M d X)
    (z : X × Positive M) :=
  SmallCycleControl.tagged (code z.2.val) (state (sectionAt (c z.2.val) (joined hd x z)))

theorem prepared_sum (hd : 1 ≤ d) (c : Clock M → Controls p M) (x : FullFamily M d X)
    (z : X × Positive M) :
    prepared hd c x z = ∑ u : Pair z.2.val.val d,
      x z.2 z.1 ((β z.2.val.val d).symm u) • ket (code (feed hd c ⟨z.2.val,u⟩)) := by sorry

theorem stage (hd : 1 ≤ d) {c : Clock M → Controls p M}
    (hc : From (fun k : Clock M => k) c g) (x : FullFamily M d X) :
    Reach (stacked hd x) (prepared hd c x) (feedCost M d p g) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Arms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical inclusion of a length branch in a shared bank. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InteractionLayerShare
open PrefixCoordinates (Sites)
variable {M q : ℕ}

def grow (k : Clock M) : Sites k.val ↪ Sites M where
  toFun i := (i.1,i.2.castLE (Nat.le_of_lt_succ k.isLt))
  inj' := fun _ _ h => Prod.ext (congrArg (fun j : Sites M => j.1) h)
    (Fin.ext (congrArg (fun t : Sites M => t.2.val) h))

def addSites (k : Clock M) (A : Finset (Sites k.val)) := A.map (grow k)

def expandArm (k : Clock M) (P : Fin q → Finset (Sites k.val)) := fun l => addSites k (P l)

/-- Padding does not create any extra jobs, even for the empty branch. -/
theorem expandArm_layout (k : Clock M) (P Q : Fin q → Finset (Sites k.val)) (i j : Fin q) :
    (expandArm k P i).card = (P i).card ∧
      (Disjoint (expandArm k P i) (expandArm k Q j) ↔ Disjoint (P i) (Q j)) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Chart
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual ordered words inside the full-capacity slot. The only
unused sites are the two suffixes, and their letters are all zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open InteractionLayerEvolve (lane Chart)
open PrefixCoordinates (Sites β)
open InteractionLayerLength (pad)
open RowRecursionBoundary (body)
open AlphabetMask (Pair)
open Tableaux (Word)
open QueryPhysical (left right)
open Finset
variable {M d p : ℕ} {X : Type}

def used (k : Clock M) := univ.filter (fun i : Fin (M+M) => (lane M i).2.val < k.val)

theorem mem_used (k : Clock M) (i : Fin (M+M)) :
    i ∈ used k ↔ (lane M i).2.val < k.val := by sorry

def axis (k : Clock M) : ↥(used k) ≃ Sites k.val where
  toFun a := ((lane M a.val).1,⟨(lane M a.val).2.val,(mem_used _ _).mp a.property⟩)
  invFun s := ⟨(lane M).symm (s.1,s.2.castLE (Nat.le_of_lt_succ k.isLt)), by
    rw [mem_used,Equiv.apply_symm_apply]
    exact s.2.isLt⟩
  left_inv a := by
    apply Subtype.ext
    exact (lane M).symm_apply_apply a.val
  right_inv s := by
    apply Prod.ext
    · simp
    · apply Fin.ext
      simp

def frame (hd : 1 ≤ d) (k : Clock M) : Chart (Sites k.val) (M+M) d d :=
  ⟨used k,(axis k).toEmbedding,Function.Embedding.refl _,fun _ => ⟨0,hd⟩,⟨0,hd⟩⟩

theorem frame_at (hd : 1 ≤ d) (k : Clock M) (w : Word (M+M) d) (s : Sites k.val) :
    (frame hd k).restore w s = w ((axis k).symm s).val := by sorry

theorem combine_lane (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d)
    (b : Bool) (i : Fin M) :
    combined hd k u ((lane M).symm (b,i)) =
      if h : i.val < k.val then (β k.val d).symm u (b,⟨i.val,h⟩) else ⟨0,hd⟩ := by sorry

theorem restore_combined (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    (frame hd k).restore (combined hd k u) = (β k.val d).symm u := by sorry

theorem combined_padded (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    (frame hd k).Padded (combined hd k u) := by sorry

theorem combined_inj (hd : 1 ≤ d) (k : Clock M) : Function.Injective (combined hd k) := by sorry

theorem combined_restore (hd : 1 ≤ d) (k : Clock M) (w : Word (M+M) d)
    (h : (frame hd k).Padded w) :
    combined hd k (β k.val d ((frame hd k).restore w)) = w := by sorry

theorem joined_eq (hd : 1 ≤ d) (x : FullFamily M d X) (z : X × Positive M) :
    joined hd x z = (frame hd z.2.val).slice (x z.2 z.1) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Embed a short two-word sector in the full-capacity sector. An
interaction on any two monochromatic sets of real sites intertwines
with its lift. No width assertion is made about the padded suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Finset
open InteractionLayerEvolve (Chart lane)
open PrefixCoordinates (Sites)
open QuerySegmentsLayer (Full)
open QueryPrecision (evolution)
open MixedConnection (coupling)
open Tableaux (Word)
variable {M d D : ℕ}

abbrev top (M : ℕ) : Clock M := ⟨M,Nat.lt_succ_self _⟩

def lanes (S : Finset (Sites M)) := S.map (lane M).symm.toEmbedding

theorem in_lanes (j : Fin (M+M)) (S : Finset (Sites M)) :
    j ∈ lanes S ↔ lane M j ∈ S := by sorry

theorem add_top (A : Finset (Sites M)) : addSites (top M) A = A := by sorry

theorem chosen_side (hd : 1 ≤ d) (k : Clock M) (A : Finset (Sites k.val)) :
    (frame hd k).Side A (lanes (addSites k A)) := by sorry

theorem top_side (hd : 1 ≤ d) (A : Finset (Sites M)) :
    (frame hd (top M)).Side A (lanes A) := by sorry

theorem top_slice (hd : 1 ≤ d) (v : Full M d) (w : Word (M+M) d) :
    (frame hd (top M)).slice v w = v (w ∘ (lane M).symm) := by sorry

theorem top_injective (hd : 1 ≤ d) :
    Function.Injective ((frame hd (top M)).slice) := by sorry

def inflate (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d) : Full M d :=
  WithLp.toLp 2 fun w => (frame hd k).slice v (w ∘ lane M)

theorem inflate_slice (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d) :
    (frame hd (top M)).slice (inflate hd k v) = (frame hd k).slice v := by sorry

theorem inflate_evolution (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d)
    {A B : Finset (Sites k.val)} {a b : Bool}
    (ha : ∀ i ∈ A, i.1 = a) (hb : ∀ i ∈ B, i.1 = b) (D t : ℝ) :
    inflate hd k (evolution (coupling Prod.fst A B univ) D t v) =
    evolution (coupling Prod.fst (addSites k A) (addSites k B) univ) D t (inflate hd k v) := by sorry

open QueryCapacity (Pulse zone)
open InteractionLayerEvolve (rects run run_empty run_insert color)
open QueryNarrow (localWord)
open WordCasimir (vec)

theorem inflate_local (hd : 1 ≤ d) (k : Clock M)
    {n w : ℕ} (e : Fin n ≃ Sites k.val) {A : Finset (Sites k.val)} {v : Full k.val d}
    (hv : v ∈ localWord e A d w) :
    inflate hd k v ∈ localWord (lane M) (addSites k A) d w := by sorry

theorem cast_local {n n' w : ℕ} (e : Fin n ≃ Sites M) (he : n' = n)
    {A : Finset (Sites M)} {v : Full M d} (hv : v ∈ localWord e A d w) :
    v ∈ localWord ((finCongr he).trans e) A d w := by sorry

def ordering (M : ℕ) := (finCongr (two_mul M)).trans (lane M)

theorem grow_local (hd : 1 ≤ d) (k : Clock M)
    {n w : ℕ} (e : Fin n ≃ Sites k.val) {A : Finset (Sites k.val)} {v : Full k.val d}
    (hv : v ∈ localWord e A d w) :
    inflate hd k v ∈ localWord (ordering M) (addSites k A) d w := by sorry

variable {k : Clock M} {q : ℕ} {P Q : Fin q → Finset (Sites k.val)} {b : Bool}

theorem grow_pulse (h : Pulse (rects P Q d)) :
    Pulse (rects (expandArm k P) (expandArm k Q) d) := by sorry

theorem grow_zone (he : ∀ l, P l ∪ Q l ⊆ zone k.val b) :
    ∀ l, expandArm k P l ∪ expandArm k Q l ⊆ zone M b := by sorry

theorem finite_insert {m : ℕ} {A B : Fin q → Finset (Sites m)}
    (h : Pulse (rects A B d)) (D t : ℝ) {U : Finset (Fin q)} {i : Fin q} (hi : i ∉ U) :
    run Prod.fst (rects A B d) D t (Insert.insert i U) =
      evolution (InteractionLayerEvolve.H Prod.fst (rects A B d) i) D t *
        run Prod.fst (rects A B d) D t U := by sorry

theorem grow_run (hd : 1 ≤ d) (h : Pulse (rects P Q d))
    (he : ∀ l, P l ∪ Q l ⊆ zone k.val b)
    (D t : ℝ) (U : Finset (Fin q)) (v : Full k.val d) :
    inflate hd k (run Prod.fst (rects P Q d) D t U v) =
    run Prod.fst (rects (expandArm k P) (expandArm k Q) d) D t U (inflate hd k v) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Link Grow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extend a cut to the two padded words. Only real sites occur in
the extended masks, so the protected width does not constrain padding. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Finset QueryKey QuerySegmentsStatic
open QueryCutLevel (Level)
open QueryCut (Solid)
open PrefixCoordinates (Sites)
open InteractionLayerShare (Clock grow addSites)
variable {M d m : ℕ} {k : Clock M} {rs : Layer (Sites k.val) d}

def liftItem (k : Clock M) (r : Item (Sites k.val) d) : Item (Sites M) d :=
  (⟨addSites k r.1.A,addSites k r.1.B,r.1.I⟩,r.2)

def liftList (k : Clock M) (rs : Layer (Sites k.val) d) : Layer (Sites M) d :=
  rs.map (liftItem k)

theorem lift_sites (r : Item (Sites k.val) d) :
    (liftItem k r).1.sites = r.1.sites.map (grow k) := by sorry

theorem lift_level (h : Level m rs) : Level m (liftList k rs) := by sorry

theorem lift_static (h : Static rs) : Static (liftList k rs) := by sorry

theorem lift_solid {A : Finset (Sites k.val)} (h : Solid Prod.fst A) :
    Solid Prod.fst (addSites k A) := by sorry

theorem lift_size {sizes : Finset ℕ} (h : ∀ r ∈ rs, r.1.I.card ∈ sizes) :
    ∀ r ∈ liftList k rs, r.1.I.card ∈ sizes := by sorry

def reindex (k : Clock M) (rs : Layer (Sites k.val) d) :
    Fin (liftList k rs).length ≃ Fin rs.length := finCongr (List.length_map (liftItem k))

theorem lift_nth (i : Fin (liftList k rs).length) :
    (liftList k rs).get i = liftItem k (rs.get (reindex k rs i)) := by sorry

theorem lift_regular (h : Regular Prod.fst rs) : Regular Prod.fst (liftList k rs) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Extend
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padded cuts intertwine for every alphabet interval. This argument
only protects the actual two masks of each rectangle, even at short lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Finset QueryKey QuerySegmentsStatic QuerySegmentsTemplate
open QueryCut (Solid)
open PrefixCoordinates (Sites)
open QuerySegmentsLayer (Full)
open InteractionLayerShare (Clock grow addSites frame top inflate inflate_slice top_injective
  chosen_side top_side grow_local ordering)
open QueryNarrow (Guard guard_sector Used used_iff localWord)
open InteractionLayerWire (hamiltonian)
open MixedConnection (block coupling)
open QueryPrecision (evolution)
variable {M d n w : ℕ} (hd : 1 ≤ d) (k : Clock M) {rs : Layer (Sites k.val) d}

theorem grow_sector (e : Fin n ≃ Sites k.val) (v : QueryFlow.Sector (sector e rs w)) :
    ∃ u : QueryFlow.Sector (sector (ordering M) (liftList k rs) w),
      QueryFlow.embed (ordering M) _ u = inflate hd k (QueryFlow.embed e _ v) := by sorry

def extend : Full k.val d →L[ℂ] Full M d :=
  LinearMap.toContinuousLinearMap {
    toFun := inflate hd k
    map_add' := by
      intro v u
      apply top_injective hd
      rw [inflate_slice,map_add,map_add,inflate_slice,inflate_slice]
    map_smul' := by
      intro t u
      apply top_injective hd
      change (frame hd (top M)).slice (inflate hd k (t • u)) =
        (frame hd (top M)).slice (t • inflate hd k u)
      rw [inflate_slice,map_smul,map_smul,inflate_slice] }

theorem extend_block {A : Finset (Sites k.val)} (h : Solid Prod.fst A)
    (i j : Fin d) (v : Full k.val d) :
    extend hd k (block Prod.fst A i j v) =
      block Prod.fst (addSites k A) i j (extend hd k v) := by sorry

theorem extend_coupling {A B : Finset (Sites k.val)}
    (ha : Solid Prod.fst A) (hb : Solid Prod.fst B) (I : Finset (Fin d)) (v : Full k.val d) :
    extend hd k (coupling Prod.fst A B I v) =
      coupling Prod.fst (addSites k A) (addSites k B) I (extend hd k v) := by sorry

theorem extend_hamiltonian (hr : Regular Prod.fst rs) (v : Full k.val d) :
    extend hd k (hamiltonian rs v) = hamiltonian (liftList k rs) (extend hd k v) := by sorry

theorem extend_evolution (hr : Regular Prod.fst rs) (D t : ℝ) (v : Full k.val d) :
    inflate hd k (evolution (hamiltonian rs) D t v) =
      evolution (hamiltonian (liftList k rs)) D t (inflate hd k v) := by sorry

end FourierSchur.InteractionLayerLink

end
end
