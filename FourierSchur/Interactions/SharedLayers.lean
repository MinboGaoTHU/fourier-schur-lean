import FourierSchur.Interactions.PriceChecked
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Interactions.LayoutReady
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.RowOperations.RowRecursionPathRead

-- Interaction Layer Share Boxes
section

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
    code (RowRecursionBoundary.body hd M ⟨(0 : Fin (M+1)).val,x⟩) = zeros (width (Word M d)) := by
  funext i
  obtain ⟨⟨j,l⟩,rfl⟩ := (loc (Fin M) (width (Fin d))).surjective i
  rw [code_loc,LabelRankBits.code_fin]
  simp [RowRecursionBoundary.body,zeros]

theorem empty_pad (hd : 1 ≤ d) (x : Word (0 : Fin (M+1)).val d) :
    code (pad hd (0 : Fin (M+1)) x) = zeros (A M d) := by
  rw [pad,GridFlagAux.code_pair]
  change Control.pack (Control.flat _ _) (code (RowRecursionBoundary.body hd M ⟨(0 : Fin (M+1)).val,x⟩))
    (code (0 : Fin (M+1))) = _
  rw [empty_body,code_zero,GridFlagAux.pack_zero]

theorem empty_port (hd : 1 ≤ d) (u : Pair (0 : Fin (M+1)).val d) :
    code (port hd (0 : Fin (M+1)) u) = zeros (A M d+A M d) := by
  rw [port,GridFlagAux.code_pair,empty_pad,empty_pad]
  exact GridFlagAux.pack_zero (Control.flat (A M d) (A M d))

def vacuumAmp (x : Amps M d) := ∑ u, x 0 u

theorem box_zero (hd : 1 ≤ d) (x : Amps M d) :
    box hd x 0 = vacuumAmp x • ket (zeros (A M d+A M d)) := by
  simp only [box,empty_port,vacuumAmp,Finset.sum_smul]

def live (hd : 1 ≤ d) (x : X → Amps M d) := restrict (fun i => box hd (x i))

theorem pack_live (hd : 1 ≤ d) (x : X → Amps M d) {a : X → ℂ}
    (ha : ∀ i, vacuumAmp (x i) = a i) :
    Reach (fun i => load hd (x i)) (collect a (live hd x)) (tagFee M d) := by
  have hz (i : X) : box hd (x i) 0 = a i • ket (zeros (A M d+A M d)) := by
    rw [box_zero,ha]
  have h := recover (x:=fun i => box hd (x i)) hz
  have e : collect a (live hd x) = fun i => SchurControl.store SmallCycleControl.off (box hd (x i)) := by
    funext i
    rw [collect,live,h]
  rw [e]
  exact (tag_all hd).reindex x

def initial (x : UnitInput M d w) := encoded 1 (extend x.val)
def weight (x : UnitInput M d w) := vacuumAmp (initial x)

theorem forward (hd : 1 ≤ d) :
    Reach (basis (M:=M) (w:=w) hd 1)
      (collect weight (live hd initial)) (tagFee M d) := by
  have e : basis (M:=M) (w:=w) hd 1 = fun i => load hd (initial i) := by
    funext i
    exact column_sum _ _ _
  rw [e]
  exact pack_live hd initial (fun _ => rfl)

theorem normalized (hd : 2 ≤ d) (x : UnitInput M d w) :
    ‖collect weight (live (by omega : 1 ≤ d) initial) x‖ = 1 :=
  (QuerySegmentsBank.reach_norm (forward (by omega : 1 ≤ d)) x).trans
    (basis_norm hd zero_lt_one x)

variable [Nonempty (Fin d)]

def finalAmp (l : List Query) (x : UnitInput M d w) := applied l (extend x.val)

theorem backward (hd : 1 ≤ d) (l : List Query) :
    Reach (collect (M:=M) (X:=UnitInput M d w) weight (live hd (finalAmp l)))
      (result hd l) (tagFee M d) := by
  apply Reach.symm
  apply pack_live hd (finalAmp l)
  intro i
  simp only [weight,initial,vacuumAmp,finalAmp,applied,if_pos (show (0 : Fin (M+1)).val = 0 from rfl)]

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Evolve Schedule
section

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
        (QueryPrecision.evolution (hamiltonian rs) D (t x) (QueryFlow.embed e _ (u x)))) := by
  obtain ⟨_,_,_,hm,hb⟩ := hr.2.2
  have hs := QueryKey.of_batch hm hb
  let v (L : List Slot) (x : X) :=
    sweepFrame p D (t x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) L
  have sweep' : Schedule p D ((table M sizes).map Slot.key) (v []) (v (table M sizes)) := by
    refine sweep (table M sizes) v ?_
    intro L g R h
    have hg : g ∈ table M sizes := by rw [← h]; exact List.mem_append_right _ List.mem_cons_self
    have hn : g ∉ L := by
      intro hm
      have hd : (L ++ g :: R).Nodup := h.symm ▸ table_nodup M sizes
      exact (List.nodup_append.mp hd).2.2 g hm g List.mem_cons_self rfl
    exact sweep_step p e hl hs hr.1 hsize hw t ht tag u hg hn
  simp only [v,table_map,sweep_start,sweep_end _ _ _ e hl hs hr.1 hj] at sweep'
  exact sweep'

theorem middle_schedule (l : Fin 3) :
    let v (x : X) := rotation (field rs) (-QuerySegments.sample l) (QueryFlow.embed e _ (u x))
    Schedule p D (requests M sizes)
      (fun x => cutFrame p (clocks (-t x)) e rs m sizes (tag x) (v x))
      (fun x => cutFrame p (clocks (-t x)) e rs m sizes (tag x)
        (QueryPrecision.evolution (hamiltonian rs) D (-t x) (v x))) := by
  choose v hv using fun x => phase_stable hr (-QuerySegments.sample l) (u x)
  dsimp only
  simp_rw [hv]
  exact cut_schedule p e hl hr hsize hj hw (fun x => -t x)
    (fun x => by simpa using ht x) tag v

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
          (QueryPrecision.evolution (hamiltonian rs) D (-t j) (v x j)))) := by
  intro v
  refine InteractionLayerShare.schedule
    (x:=fun x j => cutFrame p (clocks (-t j)) e rs m sizes (τ j) (v x j))
    (y:=fun x j => cutFrame p (clocks (-t j)) e rs m sizes (τ j)
      (QueryPrecision.evolution (hamiltonian rs) D (-t j) (v x j))) hτ ?_
  exact middle_schedule p e hl hr hsize hj hw (fun a : X × J => t a.2)
    (fun a => ht a.2) (fun a => τ a.2) (fun a => u a.1 a.2) l

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Share Full
section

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
    fullBox hd k (u-v) = fullBox hd k u - fullBox hd k v := by
  simp only [fullBox,PiLp.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem port_injective (hd : 2 ≤ d) (k : Fin (M+1)) :
    Function.Injective (fun u => code (port (by omega : 1 ≤ d) k u)) := by
  intro u v h
  simp only [port_code] at h
  exact eq_of_heq (Sigma.mk.inj (address_injective hd h)).2

theorem fullBox_norm (hd : 2 ≤ d) (k : Positive M) (v : Full k.val.val d) :
    ‖fullBox (by omega : 1 ≤ d) k v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [fullBox,ShuffleLift.norm_basis _ (port_injective hd k.val),
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (β k.val.val d).symm _ _ (fun _ => rfl)

theorem fullBox_dist (hd : 2 ≤ d) (k : Positive M) (u v : Full k.val.val d) :
    ‖fullBox (by omega : 1 ≤ d) k u - fullBox (by omega : 1 ≤ d) k v‖ = ‖u-v‖ := by
  rw [← fullBox_sub,fullBox_norm hd]

abbrev FullFamily (M d : ℕ) (X : Type) := ∀ k : Positive M, X → Full k.val.val d

def stacked (hd : 1 ≤ d) (v : FullFamily M d X) (z : X × Positive M) :=
  fullBox hd z.2 (v z.2 z.1)

def unpack (x : X → Amps M d) : FullFamily M d X :=
  fun k i => WithLp.toLp 2 (fun t => x i k.val (β k.val.val d t))

theorem stacked_unpack (hd : 1 ≤ d) (x : X → Amps M d) :
    stacked hd (unpack x) = live hd x := by
  funext z
  simp only [stacked,unpack,fullBox,WithLp.ofLp_toLp,Equiv.apply_symm_apply,
    live,restrict,box]

theorem starts (hd : 1 ≤ d) (k : Positive M) (x : UnitInput M d w) :
    fullBox hd k (QuerySegmentsTargets.data (fun _ => 0)
      (fun _ : Unit => extend x.val k.val) ()) = live hd initial (x,k) := by
  unfold fullBox live restrict box initial
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [QuerySegmentsTargets.data_apply,Equiv.apply_symm_apply,
    PhaseLogCoherent.Wref,PhaseLogHecke.at_zero]
  rfl

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Feed
section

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
    From (fun k : Clock M => k) prefixMask (heads M) := by
  apply From.tab
  intro i
  have f := From.self (fun k : Clock M => k)
  have h := fin_compare (M+1)
  unfold Compare at h
  exact (f.pair (LabelRankBits.const _ i.castSucc)).map h

def masked (s : ElementaryFixed.W p) (neg : Bool) (k : Clock M) : Controls p M :=
  (s,neg,prefixMask k,prefixMask k)

theorem compute_masked (M : ℕ) (s : ElementaryFixed.W p) (neg : Bool) :
    From (fun k : Clock M => k) (masked s neg) (2+(2+(heads M+heads M))) :=
  (LabelRankBits.const _ s).pair ((LabelRankBits.const _ neg).pair
    ((compute_prefix M).pair (compute_prefix M)))

def combined (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) : Word (M+M) d :=
  Fin.append (pad hd k u.1).2 (pad hd k u.2).2

def feed (hd : 1 ≤ d) (c : Clock M → Controls p M) (r : Block M d) :=
  (r.1,c r.1,combined hd r.1 r.2)

def feedCost (M d p g : ℕ) :=
  192*(g+0)+3*((A M d + A M d) + (bits M + wiresCount p M d))

theorem wires (hd : 1 ≤ d) {c : Clock M → Controls p M}
    (hc : From (fun k : Clock M => k) c g) :
    Reach (fun r : Block M d => ket (code (port hd r.1 r.2)))
      (fun r => ket (code (feed hd c r))) (feedCost M d p g) := by
  let x := fun r : Block M d => port hd r.1 r.2
  have h := From.self x
  have f : From x (feed hd c) g := by
    have z := h.fst.fst.trans (hc.restrict (fun r : Block M d => r.1))
    simpa only [zero_add,add_zero] using! h.fst.fst.pair
      (z.pair (SparseLookup.wires h.fst.snd h.snd.snd))
  have h' := From.self (feed hd c)
  have l : From (feed hd c) (fun r => (pad hd r.1 r.2.1).2) 0 := by
    apply From.wires
    intro i
    have z := h'.snd.snd.get (Fin.castAdd M i)
    simpa only [feed,combined,Fin.append_left] using! z
  have r : From (feed hd c) (fun r => (pad hd r.1 r.2.2).2) 0 := by
    apply From.wires
    intro i
    have z := h'.snd.snd.get (Fin.natAdd M i)
    simpa only [feed,combined,Fin.append_right] using! z
  have b : From (feed hd c) x 0 := (h'.fst.pair l).pair (h'.fst.pair r)
  exact Reach.of_from f b

def joined (hd : 1 ≤ d) (x : FullFamily M d X) (z : X × Positive M) : Words M d :=
  ∑ u : Pair z.2.val.val d, EuclideanSpace.single (combined hd z.2.val u)
    (x z.2 z.1 ((β z.2.val.val d).symm u))

def prepared (hd : 1 ≤ d) (c : Clock M → Controls p M) (x : FullFamily M d X)
    (z : X × Positive M) :=
  SmallCycleControl.tagged (code z.2.val) (state (sectionAt (c z.2.val) (joined hd x z)))

theorem prepared_sum (hd : 1 ≤ d) (c : Clock M → Controls p M) (x : FullFamily M d X)
    (z : X × Positive M) :
    prepared hd c x z = ∑ u : Pair z.2.val.val d,
      x z.2 z.1 ((β z.2.val.val d).symm u) • ket (code (feed hd c ⟨z.2.val,u⟩)) := by
  rw [prepared,section_state]
  simp only [joined,SmallCycleControl.tagged,WithLp.ofLp_sum,Finset.sum_apply,
    Finset.sum_smul,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (combined hd z.2.val u)]
  · simp only [EuclideanSpace.single,PiLp.single_apply,if_true]
    exact congrArg (fun s => x z.2 z.1 ((β z.2.val.val d).symm u) • ket s)
      (GridFlagAux.code_pair z.2.val (c z.2.val,combined hd z.2.val u)).symm
  · intro w _ hw
    simp [EuclideanSpace.single,hw]
  · simp

theorem stage (hd : 1 ≤ d) {c : Clock M → Controls p M}
    (hc : From (fun k : Clock M => k) c g) (x : FullFamily M d X) :
    Reach (stacked hd x) (prepared hd c x) (feedCost M d p g) := by
  obtain ⟨N,hx,hy,h₁,h₂,u,hu,he⟩ := wires hd hc
  refine ⟨N,hx,hy,h₁,h₂,u,hu,?_⟩
  intro z
  rw [prepared_sum,stacked,fullBox]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (he ⟨z.2.val,i⟩)

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Arms
section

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
      (Disjoint (expandArm k P i) (expandArm k Q j) ↔ Disjoint (P i) (Q j)) :=
  ⟨Finset.card_map (grow k), Finset.disjoint_map (grow k)⟩

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Chart
section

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
    i ∈ used k ↔ (lane M i).2.val < k.val := by simp [used]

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
    (frame hd k).restore w s = w ((axis k).symm s).val := by
  have h := (frame hd k).at_axis w ((axis k).symm s)
  change (frame hd k).restore w (axis k ((axis k).symm s)) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem combine_lane (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d)
    (b : Bool) (i : Fin M) :
    combined hd k u ((lane M).symm (b,i)) =
      if h : i.val < k.val then (β k.val d).symm u (b,⟨i.val,h⟩) else ⟨0,hd⟩ := by
  unfold combined
  cases b
  · rw [show (lane M).symm (false,i) = Fin.castAdd M i from rfl,Fin.append_left]
    rfl
  · rw [show (lane M).symm (true,i) = Fin.natAdd M i from rfl,Fin.append_right]
    rfl

theorem restore_combined (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    (frame hd k).restore (combined hd k u) = (β k.val d).symm u := by
  funext s
  rw [frame_at]
  change combined hd k u ((lane M).symm (s.1,s.2.castLE (Nat.le_of_lt_succ k.isLt))) = _
  rw [combine_lane,dif_pos (show (s.2.castLE (Nat.le_of_lt_succ k.isLt)).val < k.val from s.2.isLt)]
  rfl

theorem combined_padded (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    (frame hd k).Padded (combined hd k u) := by
  intro a ha
  obtain ⟨⟨b,i⟩,rfl⟩ := (lane M).symm.surjective a
  change (lane M).symm (b,i) ∉ used k at ha
  rw [mem_used,Equiv.apply_symm_apply] at ha
  rw [combine_lane,dif_neg ha]
  rfl

theorem combined_inj (hd : 1 ≤ d) (k : Clock M) : Function.Injective (combined hd k) := by
  intro u v h
  apply (β k.val d).symm.injective
  rw [← restore_combined hd k,← restore_combined hd k,h]

theorem combined_restore (hd : 1 ≤ d) (k : Clock M) (w : Word (M+M) d)
    (h : (frame hd k).Padded w) :
    combined hd k (β k.val d ((frame hd k).restore w)) = w := by
  funext a
  by_cases ha : a ∈ used k
  · let i : ↥(used k) := ⟨a,ha⟩
    have he := congrFun (restore_combined hd k (β k.val d ((frame hd k).restore w))) (axis k i)
    rw [Equiv.symm_apply_apply,frame_at,frame_at,Equiv.symm_apply_apply] at he
    exact he
  · exact (combined_padded hd k _ a ha).trans (h a ha).symm

theorem joined_eq (hd : 1 ≤ d) (x : FullFamily M d X) (z : X × Positive M) :
    joined hd x z = (frame hd z.2.val).slice (x z.2 z.1) := by
  apply PiLp.ext
  intro w
  rw [InteractionLayerEvolve.Chart.slice_apply]
  simp only [joined,WithLp.ofLp_sum,Finset.sum_apply]
  by_cases h : (frame hd z.2.val).Padded w
  · let u := β z.2.val.val d ((frame hd z.2.val).restore w)
    have e : combined hd z.2.val u = w := combined_restore hd _ _ h
    rw [if_pos h,Finset.sum_eq_single u]
    · simp only [EuclideanSpace.single,PiLp.single_apply,e,if_true]
      simp [u]
    · intro y _ hy
      have hn : w ≠ combined hd z.2.val y :=
        fun h' => hy (combined_inj hd _ (h'.symm.trans e.symm))
      simp [EuclideanSpace.single,hn]
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun u _ => by
      have hn : w ≠ combined hd z.2.val u := fun e => h (e.symm ▸ combined_padded hd _ u)
      simp [EuclideanSpace.single,hn]

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Lift
section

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
    j ∈ lanes S ↔ lane M j ∈ S := by
  rw [lanes,mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    simpa using hs
  exact fun h => ⟨_,h,(lane M).symm_apply_apply j⟩

theorem add_top (A : Finset (Sites M)) : addSites (top M) A = A := by
  ext i
  exact ⟨fun h => by obtain ⟨j,hj,rfl⟩ := mem_map.mp h; exact hj,
    fun h => mem_map.mpr ⟨i,h,rfl⟩⟩

theorem chosen_side (hd : 1 ≤ d) (k : Clock M) (A : Finset (Sites k.val)) :
    (frame hd k).Side A (lanes (addSites k A)) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨s,_,hs⟩ := mem_map.mp ((in_lanes j _).mp hj)
    change j ∈ used k
    rw [mem_used,← hs]
    exact s.2.isLt
  · intro a
    rw [in_lanes]
    have he : grow k ((frame hd k).axis a) = lane M a.val := rfl
    rw [← he,addSites,mem_map]
    constructor
    · rintro ⟨i,hi,hei⟩
      exact (grow k).injective hei ▸ hi
    exact fun h => ⟨_,h,rfl⟩
  · intro i _ _
    exact (axis k).surjective i

theorem top_side (hd : 1 ≤ d) (A : Finset (Sites M)) :
    (frame hd (top M)).Side A (lanes A) := by
  have h := chosen_side hd (top M) A
  rw [add_top] at h
  exact h

theorem top_slice (hd : 1 ≤ d) (v : Full M d) (w : Word (M+M) d) :
    (frame hd (top M)).slice v w = v (w ∘ (lane M).symm) := by
  have hp : (frame hd (top M)).Padded w := by
    intro i hi
    exact (hi ((mem_used (top M) i).mpr (lane M i).2.isLt)).elim
  rw [Chart.slice_apply,if_pos hp]
  exact congrArg v (funext fun s => frame_at hd (top M) w s)

theorem top_injective (hd : 1 ≤ d) :
    Function.Injective ((frame hd (top M)).slice) := by
  intro x y h
  apply PiLp.ext
  intro u
  have he := congrArg (fun z : QueryPhysical.Words M d => z (u ∘ lane M)) h
  have hxy := ((top_slice hd x (u ∘ lane M)).symm.trans he).trans (top_slice hd y (u ∘ lane M))
  have hu : (u ∘ lane M) ∘ (lane M).symm = u := by funext i; simp
  rw [hu] at hxy
  exact hxy

def inflate (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d) : Full M d :=
  WithLp.toLp 2 fun w => (frame hd k).slice v (w ∘ lane M)

theorem inflate_slice (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d) :
    (frame hd (top M)).slice (inflate hd k v) = (frame hd k).slice v := by
  apply PiLp.ext
  intro w
  rw [top_slice]
  change (frame hd k).slice v ((w ∘ (lane M).symm) ∘ lane M) = _
  rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

theorem inflate_evolution (hd : 1 ≤ d) (k : Clock M) (v : Full k.val d)
    {A B : Finset (Sites k.val)} {a b : Bool}
    (ha : ∀ i ∈ A, i.1 = a) (hb : ∀ i ∈ B, i.1 = b) (D t : ℝ) :
    inflate hd k (evolution (coupling Prod.fst A B univ) D t v) =
    evolution (coupling Prod.fst (addSites k A) (addSites k B) univ) D t (inflate hd k v) := by
  have hA (i) (h : i ∈ addSites k A) : i.1 = a := by
    obtain ⟨s,hs,rfl⟩ := mem_map.mp h
    exact ha s hs
  have hB (i) (h : i ∈ addSites k B) : i.1 = b := by
    obtain ⟨s,hs,rfl⟩ := mem_map.mp h
    exact hb s hs
  have hI (l : Clock M) : univ.map (frame hd l).alphabet = (univ : Finset (Fin d)) := by
    ext i
    exact iff_of_true (mem_map.mpr ⟨i,mem_univ _,rfl⟩) (mem_univ _)
  apply top_injective (M:=M) hd
  rw [inflate_slice,Chart.read_evolution (o:=Prod.fst) (chosen_side hd k A)
    (chosen_side hd k B) ha hb (hI k),
    Chart.read_evolution (o:=Prod.fst) (top_side hd (addSites k A))
      (top_side hd (addSites k B)) hA hB (hI (top M)),inflate_slice]

open QueryCapacity (Pulse zone)
open InteractionLayerEvolve (rects run run_empty run_insert color)
open QueryNarrow (localWord)
open WordCasimir (vec)

theorem inflate_local (hd : 1 ≤ d) (k : Clock M)
    {n w : ℕ} (e : Fin n ≃ Sites k.val) {A : Finset (Sites k.val)} {v : Full k.val d}
    (hv : v ∈ localWord e A d w) :
    inflate hd k v ∈ localWord (lane M) (addSites k A) d w := by
  obtain ⟨v,hv,rfl⟩ := hv
  let z := (frame hd k).slice (QueryFlow.physical e v)
  refine ⟨(vec _ _).symm (fun w => z w),Chart.fits _ e (chosen_side hd k A) hv,?_⟩
  apply PiLp.ext
  intro t
  rw [QueryFlow.physical_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem cast_local {n n' w : ℕ} (e : Fin n ≃ Sites M) (he : n' = n)
    {A : Finset (Sites M)} {v : Full M d} (hv : v ∈ localWord e A d w) :
    v ∈ localWord ((finCongr he).trans e) A d w := by
  subst n'
  have ee : (finCongr (rfl : n = n)).trans e = e := by apply Equiv.ext; intro i; rfl
  rw [ee]
  exact hv

def ordering (M : ℕ) := (finCongr (two_mul M)).trans (lane M)

theorem grow_local (hd : 1 ≤ d) (k : Clock M)
    {n w : ℕ} (e : Fin n ≃ Sites k.val) {A : Finset (Sites k.val)} {v : Full k.val d}
    (hv : v ∈ localWord e A d w) :
    inflate hd k v ∈ localWord (ordering M) (addSites k A) d w :=
  cast_local _ (two_mul M) (inflate_local hd k e hv)

variable {k : Clock M} {q : ℕ} {P Q : Fin q → Finset (Sites k.val)} {b : Bool}

theorem grow_pulse (h : Pulse (rects P Q d)) :
    Pulse (rects (expandArm k P) (expandArm k Q) d) := by
  refine ⟨fun i => (disjoint_map (grow k)).mpr (h.1 i),?_⟩
  intro i j hij
  rcases h.2 hij with hs|hs
  · left
    change Disjoint ((P i).map (grow k) ∪ (Q i).map (grow k))
      ((P j).map (grow k) ∪ (Q j).map (grow k))
    rw [← map_union,← map_union]
    exact (disjoint_map (grow k)).mpr hs
  exact Or.inr hs

theorem grow_zone (he : ∀ l, P l ∪ Q l ⊆ zone k.val b) :
    ∀ l, expandArm k P l ∪ expandArm k Q l ⊆ zone M b := by
  intro l
  change (P l).map (grow k) ∪ (Q l).map (grow k) ⊆ _
  rw [← map_union]
  intro s hs
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hs
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (he l hi)).2⟩

theorem finite_insert {m : ℕ} {A B : Fin q → Finset (Sites m)}
    (h : Pulse (rects A B d)) (D t : ℝ) {U : Finset (Fin q)} {i : Fin q} (hi : i ∉ U) :
    run Prod.fst (rects A B d) D t (Insert.insert i U) =
      evolution (InteractionLayerEvolve.H Prod.fst (rects A B d) i) D t *
        run Prod.fst (rects A B d) D t U := by
  rw [run,Finset.sum_insert hi,evolution]
  exact TwistSites.rot_sum (Commute.sum_right _ _ _ fun l hl =>
    InteractionLayerEvolve.separate Prod.fst h (i:=i) (l:=l) (fun e => hi (e.symm ▸ hl))) _

theorem grow_run (hd : 1 ≤ d) (h : Pulse (rects P Q d))
    (he : ∀ l, P l ∪ Q l ⊆ zone k.val b)
    (D t : ℝ) (U : Finset (Fin q)) (v : Full k.val d) :
    inflate hd k (run Prod.fst (rects P Q d) D t U v) =
    run Prod.fst (rects (expandArm k P) (expandArm k Q) d) D t U (inflate hd k v) := by
  induction U using Finset.induction_on with
  | empty => rw [run_empty,run_empty]; rfl
  | @insert i U hi ih =>
    rw [finite_insert h D t hi,finite_insert (grow_pulse (k:=k) h) D t hi,
      mul_apply_eq_comp,mul_apply_eq_comp,← ih]
    exact inflate_evolution hd k _ (color he i).1 (color he i).2 D t

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Link Grow
section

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
    (liftItem k r).1.sites = r.1.sites.map (grow k) := by
  change r.1.A.map (grow k) ∪ r.1.B.map (grow k) = (r.1.A ∪ r.1.B).map (grow k)
  rw [map_union]

theorem lift_level (h : Level m rs) : Level m (liftList k rs) := by
  constructor
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact h.cells a ha
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact h.masks a ha
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact h.split a ha
  · intro r hr i hi j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    rw [lift_sites] at hi
    obtain ⟨i,hii,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,hu,hv⟩ := h.cover a ha i hii j hj
    exact ⟨liftItem k b,List.mem_map_of_mem hb,by rw [lift_sites]; exact mem_map.mpr ⟨i,hu,rfl⟩,hv⟩

theorem lift_static (h : Static rs) : Static (liftList k rs) := by
  constructor
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact (disjoint_map (grow k)).mpr (h.sep a ha)
  · intro r hr s hs i hi hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    rw [lift_sites] at hi hj
    obtain ⟨i,hii,rfl⟩ := mem_map.mp hi
    obtain ⟨h₁,h₂⟩ := h.tied a ha b hb i hii ((mem_map' (grow k)).mp hj)
    exact ⟨congrArg (addSites k) h₁,congrArg (addSites k) h₂⟩
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    rw [lift_sites]
    exact map_nonempty.mpr (h.nonempty a ha)

theorem lift_solid {A : Finset (Sites k.val)} (h : Solid Prod.fst A) :
    Solid Prod.fst (addSites k A) := by
  intro i hi j hj
  obtain ⟨i,hii,rfl⟩ := mem_map.mp hi
  obtain ⟨j,hjj,rfl⟩ := mem_map.mp hj
  exact h i hii j hjj

theorem lift_size {sizes : Finset ℕ} (h : ∀ r ∈ rs, r.1.I.card ∈ sizes) :
    ∀ r ∈ liftList k rs, r.1.I.card ∈ sizes := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact h a ha

def reindex (k : Clock M) (rs : Layer (Sites k.val) d) :
    Fin (liftList k rs).length ≃ Fin rs.length := finCongr (List.length_map (liftItem k))

theorem lift_nth (i : Fin (liftList k rs).length) :
    (liftList k rs).get i = liftItem k (rs.get (reindex k rs i)) := by
  have h : i.val < (rs.map (liftItem k)).length := i.isLt
  have h' : i.val < rs.length := (reindex k rs i).isLt
  have hv : (rs.map (liftItem k))[i.val]'h = liftItem k (rs[i.val]'h') := by
    rw [List.getElem_map]
  exact hv

theorem lift_regular (h : Regular Prod.fst rs) : Regular Prod.fst (liftList k rs) := by
  let f := reindex k rs
  have hi (i) : item (liftList k rs) i = (liftItem k (rs.get (f i))).1 :=
    congrArg Prod.fst (lift_nth i)
  refine ⟨⟨fun i => ?_,?_⟩,?_,?_,?_,?_⟩
  · rw [hi]
    exact (disjoint_map (grow k)).mpr (h.pulse.1 (f i))
  · intro i j hij
    rw [hi,hi]
    rcases h.pulse.2 (f.injective.ne hij) with ha|ha
    · left
      rw [lift_sites,lift_sites]
      exact (disjoint_map (grow k)).mpr ha
    exact Or.inr ha
  · intro i j
    rw [hi,hi]
    rcases h.aligned (f i) (f j) with ha|⟨ha,hb⟩
    · left
      rw [lift_sites,lift_sites]
      exact (disjoint_map (grow k)).mpr ha
    exact Or.inr ⟨congrArg (addSites k) ha,congrArg (addSites k) hb⟩
  · intro i
    rw [hi,lift_sites]
    exact ⟨map_nonempty.mpr (h.live (f i)).1,(h.live (f i)).2⟩
  · intro i
    rw [hi]
    exact ⟨(map_nonempty (f:=grow k)).mpr (h.sides (f i)).1,
      (map_nonempty (f:=grow k)).mpr (h.sides (f i)).2⟩
  · intro i
    rw [hi]
    exact ⟨lift_solid (k:=k) (h.solid (f i)).1,lift_solid (k:=k) (h.solid (f i)).2⟩

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Extend
section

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
      QueryFlow.embed (ordering M) _ u = inflate hd k (QueryFlow.embed e _ v) := by
  apply guard_sector (rs:=[])
  intro xs hxs A ha
  obtain rfl := List.mem_singleton.mp hxs
  obtain ⟨q,hq,hA⟩ := ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have hv (B) (hB : Used rs B) : QueryFlow.embed e _ v ∈ localWord e B d w := by
    obtain ⟨a,rfl⟩ := used_iff.mp hB
    rw [QueryFlow.embed_eq]
    exact ⟨_,TransportBlocks.mem_family.mp (QueryFlow.coord_mem v) a,rfl⟩
  rcases hA with rfl|rfl
  · exact grow_local hd k e (hv r.1.A ⟨r,hr,Or.inl rfl⟩)
  · exact grow_local hd k e (hv r.1.B ⟨r,hr,Or.inr rfl⟩)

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
      block Prod.fst (addSites k A) i j (extend hd k v) := by
  obtain ⟨a,ha⟩ : ∃ a, ∀ i ∈ A, i.1 = a := by
    by_cases he : A.Nonempty
    · obtain ⟨s,hs⟩ := he
      exact ⟨s.1,fun i hi => h i hi s hs⟩
    exact ⟨false,fun i hi => (he ⟨i,hi⟩).elim⟩
  have ha' : ∀ i ∈ addSites k A, i.1 = a := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hi
    exact ha s hs
  apply top_injective hd
  change (frame hd (top M)).slice (inflate hd k (block Prod.fst A i j v)) =
    (frame hd (top M)).slice (block Prod.fst (addSites k A) i j (inflate hd k v))
  rw [inflate_slice]
  cases a
  · have h₁ := (chosen_side hd k A).positive (o:=Prod.fst) ha i j v
    have h₂ := (top_side hd (addSites k A)).positive (o:=Prod.fst) ha' i j (inflate hd k v)
    rw [inflate_slice] at h₂
    exact h₁.trans h₂.symm
  · have h₁ := (chosen_side hd k A).negative (o:=Prod.fst) ha i j v
    have h₂ := (top_side hd (addSites k A)).negative (o:=Prod.fst) ha' i j (inflate hd k v)
    rw [inflate_slice] at h₂
    exact h₁.trans h₂.symm

theorem extend_coupling {A B : Finset (Sites k.val)}
    (ha : Solid Prod.fst A) (hb : Solid Prod.fst B) (I : Finset (Fin d)) (v : Full k.val d) :
    extend hd k (coupling Prod.fst A B I v) =
      coupling Prod.fst (addSites k A) (addSites k B) I (extend hd k v) := by
  simp only [coupling,SiteConnection.omega,_root_.sum_apply,mul_apply_eq_comp,map_sum,
    extend_block hd k ha,extend_block hd k hb]

theorem extend_hamiltonian (hr : Regular Prod.fst rs) (v : Full k.val d) :
    extend hd k (hamiltonian rs v) = hamiltonian (liftList k rs) (extend hd k v) := by
  rw [hamiltonian,hamiltonian,_root_.sum_apply,_root_.sum_apply,map_sum]
  symm
  apply Fintype.sum_equiv (reindex k rs)
  intro i
  simp only [InteractionLayerWire.plain,lhs,rhs,QuerySegmentsTemplate.interval,lift_nth]
  exact (extend_coupling hd k (hr.solid (reindex k rs i)).1
    (hr.solid (reindex k rs i)).2 _ v).symm

theorem extend_evolution (hr : Regular Prod.fst rs) (D t : ℝ) (v : Full k.val d) :
    inflate hd k (evolution (hamiltonian rs) D t v) =
      evolution (hamiltonian (liftList k rs)) D t (inflate hd k v) := by
  rw [evolution,evolution,ModeDecomposition.rotation,ModeDecomposition.rotation]
  symm
  refine InteractionLayerEvolve.Chart.transport_slice (extend hd k) _ _ ?_ v
  intro u
  rw [_root_.smul_apply,_root_.smul_apply,map_smul,extend_hamiltonian hd k hr]

end FourierSchur.InteractionLayerLink

end
end
