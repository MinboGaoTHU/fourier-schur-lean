import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.HarmonicAnalysis.GroupPulseProduct
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Analysis.Real.Pi.Bounds
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.PulseGeneration.Flag

-- Recursion Node Tree Cost
section

/-! Control charges across the entire tree. Charge each occurrence
separately even when two calls have the same dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (tolerance)
variable {L m W d : ℕ} {A B : ℝ} {p : Deck}

theorem controlled_mass (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    44 * ((fourierChildren L m W).map Prod.fst).sum ≤ m := by
  obtain ⟨hs,ha⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  have h := (total_requests (by omega : 2 ≤ L) hs).2
  have hx : 44*90*5185 ≤ L^3 :=
    (by decide : 44*90*5185 ≤ 1000^3).trans (Nat.pow_le_pow_left hL _)
  suffices hk : 44 * (capacities L m W).sum ≤ m by
    simpa [fourierChildren,Function.comp_def] using hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L^5 from Nat.pow_pos (by omega : 0 < L))
  rw [Nat.mul_left_comm]
  refine (Nat.mul_le_mul_left 44 (h.trans (Nat.mul_le_mul_left 90 ha))).trans ?_
  unfold factor
  calc
    _ = (44*90*5185)*(L^2*m) := by ring
    _ ≤ L^3*(L^2*m) := Nat.mul_le_mul_right _ hx
    _ = _ := by ring

theorem sum_cost {xs : List (ℕ × ℕ)} (g : ℕ × ℕ → ℝ)
    (hg : ∀ i ∈ xs, g i ≤ 2*B*i.1) :
    (xs.map g).sum ≤ 2*B*((xs.map Prod.fst).sum:ℕ) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add (hg _ List.mem_cons_self) (ih fun j hj => hg j (List.mem_cons_of_mem _ hj))

theorem tree_cost (hL : 1000 ≤ L) (hB : 0 ≤ B) (tree : Tree L d m W A p)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (G : Request → ℝ)
    (hs : p.supplied G) (local_bound : ∀ e ∈ p.ledger G, e.2 ≤ B*e.1) :
    p.fee G ≤ 2*B*m := by
  induction tree with
  | @grow d m W A k J b ps steps children hcorrect ih =>
    have hv := (valid_children (by omega : 100 ≤ L) hw hw' hm).2.1
    have paid (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) : (ps i).supplied G := by
      intro r hr
      exact hs r (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hr⟩)))
    have nonneg (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) : 0 ≤ (ps i).fee G := by
      obtain ⟨a,c,hc,_⟩ := hcorrect i hi G (paid i hi)
      exact (Nat.cast_nonneg _).trans hc
    have each (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) :
        (ps i).fee G ≤ 2*B*i.1 := by
      obtain ⟨_,hi',hw₁,hw₂⟩ := hv i hi
      refine ih i hi hw₁ (hw₂.le.trans (min_le_right _ _)) (hi'.le.trans hm)
        (paid i hi) ?_
      intro e he
      exact local_bound e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,hi,he⟩))
    have h₀ := local_bound _ List.mem_cons_self
    let g := fun (_ : Site) (a : RowHalvingScale.Call) => G (a,tolerance (A+4) L)
    let f := fun n w => (ps (n,w)).fee G
    have hb := bill_sum_le (L:=L) (m:=m) (W:=W) (A+4) k J b g f nonneg
    have hh := sum_cost (B:=B) (fun i => (ps i).fee G) each
    have ht : 44*((((fourierChildren L m W).map Prod.fst).sum:ℕ):ℝ) ≤ m := by
      exact_mod_cast controlled_mass hL hw hw' hm
    refine hb.trans ((add_le_add h₀ (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 22))).trans ?_)
    change B*m + 22*(2*B*_ ) ≤ 2*B*m
    linarith only [mul_le_mul_of_nonneg_left ht hB]

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Base
section

/-! Binary instruction format for the four sites in Algorithm 5.1.
A separate flag marks an unexpanded oriented rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

abbrev Fields := ℕ × ℕ × ℕ × ℕ × Bool
def fields : Site → Fields
  | .small => (0,0,0,0,false)
  | .leaf s v => (1,s,v,0,false)
  | .extend u s v => (2,u,s,v,false)
  | .perm r v b => (3,r,v,0,b)

instance : Data Site := ⟨fun q => code (fields q)⟩

theorem fields_injective : Function.Injective fields := by
  intro x y
  cases x <;> cases y <;> simp [fields]

abbrev Mark := Site × Bool
def pending (s v : ℕ) : Mark := (.leaf s v,true)
def done (q : Site) : Mark := (q,false)
def pair (s v : ℕ) := (convertPair s v).map done

def fork (u s v p w : ℕ) :=
  [pending (max u v) (min u v)] ++ pair u v ++ [done (.extend u s v)] ++
    ([pending (max p w) (min p w)] ++ pair p w)

def splitAt (L m s v : ℕ) : List Mark :=
  if s ≤ (L^5)^2 then [done (.leaf s v)]
  else
    let u := Encoding.up s 2
    let p := s-u+2*Encoding.up u (L^5)
    let w := min v (Encoding.up (2*min m (s*v)) u)
    fork u s v p w

def visit (L m : ℕ) (r : Mark) :=
  if r.2 then splitAt L m (fields r.1).2.1 (fields r.1).2.2.1 else [r]

section
variable {α β : Type} [Data α] [Data β] {s v p w u L m : α → ℕ}

theorem least_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun x => min (s x) (v x)) := min_fast.comp (hs.pair hv)

theorem up_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun x => Encoding.up (s x) (v x)) :=
  TMDiv.nat_div.comp ((nat_sub.comp ((nplus hs hv).pair (fast_const 1))).pair hv)

theorem single_fast {f : α → β} (hf : Fast f) :
    Fast (fun a => Rows.mk [f a]) := fast_singleton.comp hf

theorem append_fast {f g : α → List β} (hf : Fast (fun a => Rows.mk (f a)))
    (hg : Fast (fun a => Rows.mk (g a))) :
    Fast (fun a => Rows.mk (f a ++ g a)) := fast_append.comp (hf.pair hg)

theorem fields_fast {f : α → Site} (hf : Fast f) : Fast (fun a => fields (f a)) := hf

theorem leaf_fast (hs : Fast s) (hv : Fast v) : Fast (fun a => Site.leaf (s a) (v a)) :=
  (fast_const (1:ℕ)).pair (hs.pair (hv.pair ((fast_const (0:ℕ)).pair (fast_const false))))

theorem perm_fast (hs : Fast s) (hv : Fast v) {b : α → Bool} (hb : Fast b) :
    Fast (fun a => Site.perm (s a) (v a) (b a)) :=
  (fast_const (3:ℕ)).pair (hs.pair (hv.pair ((fast_const (0:ℕ)).pair hb)))

theorem extend_fast (hu : Fast u) (hs : Fast s) (hv : Fast v) :
    Fast (fun a => Site.extend (u a) (s a) (v a)) :=
  (fast_const (2:ℕ)).pair (hu.pair (hs.pair (hv.pair (fast_const false))))

theorem pending_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun a => pending (s a) (v a)) := (leaf_fast hs hv).pair (fast_const true)

theorem done_fast {f : α → Site} (hf : Fast f) :
    Fast (fun a => done (f a)) := hf.pair (fast_const false)

theorem pair_fast (hs : Fast s) (hv : Fast v) :
    Fast (fun a => Rows.mk (pair (s a) (v a))) := by
  have h := append_fast (single_fast (done_fast (perm_fast hv hs (fast_const true))))
    (single_fast (done_fast (perm_fast hs hv (fast_const false))))
  have hh := A2TM.choose (nat_lt.comp (hs.pair hv)) h (fast_const (Rows.mk ([] : List Mark)))
  simpa only [pair,convertPair,apply_ite (List.map done),apply_ite Rows.mk,List.map_nil,
    List.map_cons,List.cons_append,List.nil_append] using hh

theorem fork_fast (hu : Fast u) (hs : Fast s) (hv : Fast v) (hp : Fast p) (hw : Fast w) :
    Fast (fun a => Rows.mk (fork (u a) (s a) (v a) (p a) (w a))) :=
  append_fast
    (append_fast (append_fast (single_fast (pending_fast (max_fast hu hv) (least_fast hu hv)))
      (pair_fast hu hv)) (single_fast (done_fast (extend_fast hu hs hv))))
    (append_fast (single_fast (pending_fast (max_fast hp hw) (least_fast hp hw))) (pair_fast hp hw))

theorem split_fast (hL : Fast L) (hm : Fast m) (hs : Fast s) (hv : Fast v) :
    Fast (fun a => Rows.mk (splitAt (L a) (m a) (s a) (v a))) := by
  have hB := npow hL 5
  have hu := up_fast hs (fast_const 2)
  have hp := nplus (nat_sub.comp (hs.pair hu)) (nprod (fast_const 2) (up_fast hu hB))
  have hw := least_fast hv (up_fast (nprod (fast_const 2) (least_fast hm (nprod hs hv))) hu)
  simp only [splitAt,apply_ite Rows.mk]
  exact A2TM.choose (nat_le.comp (hs.pair (npow hB 2))) (single_fast (done_fast (leaf_fast hs hv)))
    (fork_fast hu hs hv hp hw)

theorem visit_fast (hL : Fast L) (hm : Fast m) {r : α → Mark} (hr : Fast r) :
    Fast (fun a => Rows.mk (visit (L a) (m a) (r a))) := by
  have hx := (fields_fast hr.fst).snd
  simp only [visit,apply_ite Rows.mk]
  exact hr.snd.branch (split_fast hL hm hx.fst hx.snd.fst) (single_fast hr)

end
end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Ratio Cost
section

/-! # Binary computation of the register bounds in the Young column construction -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open ElementaryRatio
variable {α : Type} [Data α] {x y z : α → ℕ}

theorem search_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => ElementarySearch.charge (x q) (y q)) := by
  have h := nplus (fast_const 2) (nprod (fast_const 8) (npow (nplus hx (fast_const 1)) 2))
  exact nplus (fast_const 2) (nprod hx (nplus (nplus (nprod (fast_const 2) h) hy)
    (nprod (fast_const 3) hx)))

theorem compare_cost_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => cmpCost (x q) (y q)) := by
  have h := nplus (nplus hx (nprod (fast_const 2) hy)) (fast_const 3)
  have e := nprod (fast_const 16) (npow (nplus h (fast_const 1)) 3)
  exact nplus (nplus (nplus (nprod h (fast_const 2)) (nprod (fast_const 2) e))
    (nplus (nprod (fast_const 4) h) (fast_const 7))) (fast_const 3)

theorem division_cost_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => divCharge (x q) (y q)) := by
  have h := nplus (nplus (nprod (fast_const 2) hx) (nprod (fast_const 2) hy)) (fast_const 4)
  have t := nplus (nplus hx hy) (fast_const 1)
  have e := nprod (fast_const 16) (npow (nplus h (fast_const 1)) 3)
  exact nplus (nplus (nplus (nplus (nprod (fast_const 4) e) (fast_const 2)) (fast_const 2))
    (nplus (nprod (fast_const 4) h) (fast_const 7))) (search_fast t (compare_cost_fast h t))

theorem sqrt_cost_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => sqrtCharge (x q) (y q) (z q)) := by
  have h := nplus (nplus (nplus hx hy) (nprod (fast_const 2) hz)) (fast_const 3)
  have t := nplus (nplus hx hz) (fast_const 1)
  have e := nprod (fast_const 16) (npow (nplus h (fast_const 1)) 3)
  exact nplus (nplus (nplus (fast_const 2) e) (fast_const 2))
    (search_fast t (compare_cost_fast h t))

theorem ratio_cost_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => COneRotation.ratioFee (x q) (y q)) := by
  have hu := nplus hx (fast_const 2)
  have hv := nplus hu (fast_const 4)
  have he := nplus (nplus (fast_const 2) (nprod (fast_const 16) (npow hv 3)))
    (nprod (fast_const 8) (npow hv 2))
  have h := nplus (nplus (nplus (fast_const 2) (nprod hu (fast_const 2))) he)
    (sqrt_cost_fast (nplus hu (fast_const 3)) hx hy)
  have hr := nplus (nplus (nplus hu (fast_const 3)) hy) (fast_const 1)
  have hp := nplus (nplus (fast_const 2) (nplus h (nprod (nplus hr (fast_const 1)) (fast_const 2))))
    (nprod (fast_const 8) (npow (nplus (nplus hr (fast_const 1)) (fast_const 4)) 2))
  have hb := nplus (nplus hr (fast_const 1)) (fast_const 3)
  have hw := nplus (nplus (nplus hb hy) (fast_const 1)) (fast_const 1)
  exact nplus (nplus (nplus hp hp) (division_cost_fast hb hy)) (nprod hw (fast_const 2))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Stage Test
section

/-! # Full padded predicates for both ends of a physical induction stage -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallLayer (isWord firstCost goalCost before firstRoom goalRoom)
open SmallCycleControl (wires)

theorem first_room (k N : ℕ) : 3+firstAux k ≤ testAux k N :=
  (left_space le_rfl _).trans (le_max_left (firstRoom k N) (goalRoom k N))

theorem goal_room (k N : ℕ) : 3+goalAux k ≤ testAux k N :=
  (left_space le_rfl _).trans (le_max_right (firstRoom k N) (goalRoom k N))

theorem end_room (k N : ℕ) : 16*(2*N+2)+3 ≤ testAux k N := by
  rw [Nat.add_comm]
  exact (right_space _ _).trans (le_max_left (firstRoom k N) (goalRoom k N))

def sourceCheck (h : before k < N) (P : PathTest k) : Circuit (N+(1+testAux k N)) :=
  paddedTest h (first_room k N) (end_room k N) (firstInner k P)

def destCheck (h : wires k < N) (Q : PathTest (k+1)) : Circuit (N+(1+testAux k N)) :=
  paddedTest h (goal_room k N) (end_room k N) (goalInner k Q)

theorem source_valid (h : before k < N) {P : PathTest k} (hp : PathValid k P) :
    (sourceCheck h P).length ≤ firstCost k N ∧
    Sets (isWord (SmallLayer.extend h.le ∘ SmallLayer.pair)) (sourceCheck h P) :=
  ⟨padded_bound _ _ _ (first_inner_valid hp).1,padded_sets _ _ _ (first_inner_valid hp).2⟩

theorem dest_valid (h : wires k < N) {P : PathTest (k+1)} (hp : PathValid (k+1) P) :
    (destCheck h P).length ≤ goalCost k N ∧
    Sets (isWord (SmallLayer.extend h.le ∘ SmallLayer.destination)) (destCheck h P) :=
  ⟨padded_bound _ _ _ (goal_inner_valid hp).1,padded_sets _ _ _ (goal_inner_valid hp).2⟩

variable {u w : ℕ → ℕ}

theorem uniform_sourceCheck (hu : Fast u) (hw : Fast w) (hx : ∀ q, before (u q) < w q)
    {P : ∀ q, PathTest (u q)} (hp : PathMachine u P) :
    Uniform parameters (fun q => w q+(1+testAux (u q) (w q)))
      (fun q => sourceCheck (hx q) (P q)) :=
  uniform_padded (uniform_firstInner hu hp) (before_fast.comp hu) hw (testAux_fast hu hw)
    hx (fun q => first_room _ _) (fun q => end_room _ _)

theorem uniform_destCheck (hu : Fast u) (hw : Fast w) (hy : ∀ q, wires (u q) < w q)
    {Q : ∀ q, PathTest (u q+1)} (hq : PathMachine (fun q => u q+1) Q) :
    Uniform parameters (fun q => w q+(1+testAux (u q) (w q)))
      (fun q => destCheck (hy q) (Q q)) :=
  uniform_padded (uniform_goalInner hu hq) (wires_fast.comp hu) hw (testAux_fast hu hw)
    hy (fun q => goal_room _ _) (fun q => end_room _ _)

end FourierSchur.SmallUniform

end
end

-- Pulse Coordinate Guard
section

/-! # Algorithm 7.2. Coordinate formula for the entire guarded group loop
An overlong group bypasses its exponential. All amplitudes, including
those of other groups, are retained in the same readout.
-/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 320000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarTail HaarDynamics MeasureTheory
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r k l : ℕ}

def branch (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (u : Point g r)
    (v : States k l g r) : States k l g r :=
  let z := routeFlag k l p b a v
  orbit (blockAction k l p a u) t (v-z) + z

theorem branch_ae (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (guardedBlock k l p b t a v) u =
      branch (k:=k) (l:=l) p b t a u (T v u) := by
  intro T
  let z := tooLong k l p b a v
  let f := (blockFlow k l p a).U t
  change ∀ᵐ u ∂volume, T (f (v-z) + z) u = _
  rw [map_add]
  have he : ∀ᵐ u ∂volume, T (f (v-z)) u = orbit (blockAction k l p a u) t (T (v-z) u) :=
    blockFlow_ae (k:=k) (l:=l) p a t (v-z)
  rw [show T (v-z) = T v - T z from map_sub T.toLinearMap v z] at he
  have hz : ∀ᵐ u ∂volume, T z u = routeFlag k l p b a (T v u) :=
    length_ae (k:=k) (l:=l) p a b v
  filter_upwards [he,hz,Lp.coeFn_add (T (f (v-z))) (T z),Lp.coeFn_sub (T v) (T z)]
    with u h₁ h₂ h₃ h₄
  rw [h₃,Pi.add_apply,h₁,h₄,Pi.sub_apply,h₂]
  rfl

def ordered (p : Pulse g r) (b : ℕ) (t : ℝ) (u : Point g r) (as : List (Fin g))
    (v : States k l g r) : States k l g r :=
  as.foldr (fun a => branch (k:=k) (l:=l) p b t a u) v

theorem ordered_ae (p : Pulse g r) (b : ℕ) (t : ℝ) (as : List (Fin g)) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (groupProduct (guardedBlock k l p b t) as v) u =
      ordered (k:=k) (l:=l) p b t u as (T v u) := by
  intro T
  induction as with
  | nil => exact ae_of_all _ fun _ => rfl
  | cons a as ih =>
    let w := groupProduct (guardedBlock k l p b t) as v
    have he : ∀ᵐ u ∂volume, T (guardedBlock k l p b t a w) u =
        branch (k:=k) (l:=l) p b t a u (T w u) :=
      branch_ae (k:=k) (l:=l) p b t a w
    filter_upwards [he,ih] with u h₁ h₂
    exact h₁.trans (congrArg (branch (k:=k) (l:=l) p b t a u) h₂)

theorem grouped_ae (p : Pulse g r) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, T (groupedPulse k l p b t v) u =
      ordered (k:=k) (l:=l) p b t u Finset.univ.toList (T v u) :=
  ordered_ae (k:=k) (l:=l) p b t _ v

end FourierSchur.PulseCoordinate

end
end

-- Pulse Grid Precision
section

/-! # A linear number of grid bits for the coordinate changes in H.1 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.PulseGrid
open PulseCoordinate HaarLoops HaarFinalParam
open scoped Real
variable {g r h L c B : ℕ} {a A T : ℝ}

theorem axes (g r : ℕ) : Fintype.card (Axis g r) = 4 * (g*r) * r := by
  simp [Axis,Mode]
  ring

theorem spacing_bits (κ : ℕ) : Grid.spacing (2^(2*κ)) ≤ 3 / (2:ℝ)^κ := by
  unfold Grid.spacing
  push_cast
  rw [Nat.mul_comm 2 κ,pow_mul,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩)
    (by positivity)

theorem loss_polynomial [NeZero g] [NeZero r] (κ : ℕ) (hT : (h:ℝ)*T ≤ 1) :
    basisLoss (2^(2*κ)) g r h T ≤ 3024 * ((g*r:ℕ):ℝ)^4 / (2:ℝ)^κ := by
  let s : ℝ := (↑(g*r:ℕ))
  have hr : (1:ℝ) ≤ r := by exact_mod_cast NeZero.one_le
  have hrs : (r:ℝ) ≤ s := by
    unfold s
    exact_mod_cast (show r ≤ g*r from Nat.le_mul_of_pos_left _ (NeZero.pos g))
  have hs : 1 ≤ s := hr.trans hrs
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have ht : (h:ℝ)*(3*s*T) ≤ 3*s := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) hT
  have hsq : √(2*(r:ℝ)) ≤ 2*s := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hm : spread g r h T ≤ 10*s^2 := by
    change √(2*(r:ℝ)) * (2 + h*(3*s*T)) ≤ _
    calc
      _ ≤ √(2*(r:ℝ)) * (5*s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2*s)*(5*s) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  have ha : (Fintype.card (Axis g r):ℝ) ≤ 4*s^2 := by
    rw [axes,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    change 4 * s * r ≤ _
    nlinarith
  have hp : 1 + 2 * spread g r h T ≤ 21*s^2 := by nlinarith
  have hx := Grid.spacing_pos (2^(2*κ))
  rw [basisLoss]
  calc
    _ ≤ (Fintype.card (Axis g r):ℝ) * (12 * Grid.spacing (2^(2*κ)) * (21*s^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ ≤ 4*s^2 * (12 * (3 / (2:ℝ)^κ) * (21*s^2)) := by gcongr;exact spacing_bits κ
    _ = _ := by change _ = 3024 * s^4 / (2:ℝ)^κ;ring

def precision (L B : ℕ) := 2*(B*L)

theorem loss_exponential [NeZero g] [NeZero r] (hL : 240 ≤ L)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (hB : A + 4*a + 1 ≤ B) :
    basisLoss (2^(2 * precision L B)) g r h (duration L c) ≤ Real.exp (-(A*L)) := by
  have ht : (h:ℝ) * duration L c ≤ 1 := by
    have hp := (duration_range hL c).1
    calc
      _ ≤ h * (duration L c * (1+8*radius L c^2)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le (by nlinarith [sq_nonneg (radius L c)]))
          (by positivity)
      _ ≤ 1/2 := small_time hL hh
      _ ≤ _ := by norm_num
  have he : (3024:ℝ) ≤ Real.exp L := by
    have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
    rw [show (L:ℝ) = L/2+L/2 by ring,Real.exp_add]
    nlinarith [Real.add_one_le_exp ((L:ℝ)/2)]
  have hd : Real.exp (B* (L:ℝ)) ≤ (2:ℝ)^precision L B := by
    rw [precision,pow_mul]
    rw [show (B:ℝ)*L = (↑(B*L:ℕ):ℝ)*1 by push_cast;ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _
  refine (loss_polynomial (g:=g) (r:=r) (precision L B) ht).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ Real.exp L * Real.exp (a*L)^4 := mul_le_mul he (pow_le_pow_left₀ (by positivity) hs _)
      (by positivity) (by positivity)
    _ ≤ Real.exp (-(A*L)) * Real.exp (B*(L:ℝ)) := by
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) L)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Reference
section

/-! # The coherent seed and an arbitrary reference in either direction -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset
set_option synthInstance.maxSize 900
set_option maxHeartbeats 650000

def switch {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) : B ≃ₗᵢ[ℂ] B :=
  if q = q' then LinearIsometryEquiv.refl _ _ else if q' then U else U.symm

def direct {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) (e : B) :=
  if q = q' then (0 : B) else if q' then e else -U.symm e

theorem direct_eq {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) (x : Bool → B) :
    direct U q q' (U (x false) - x true) = switch U q q' (x q) - x q' := by
  cases q <;> cases q'
  · change 0 = x false - x false
    rw [sub_self]
  · rfl
  · change -U.symm (U (x false) - x true) = U.symm (x true) - x false
    rw [map_sub,U.symm_apply_apply,neg_sub]
  · change 0 = x true - x true
    rw [sub_self]

theorem direct_norm {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : B ≃ₗᵢ[ℂ] B) (q q' : Bool) (e : B) : ‖direct U q q' e‖ ≤ ‖e‖ := by
  unfold direct
  split_ifs <;> simp

def rotated (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :=
  HaarPair.basisChange k l dual (D.U z) (retained D ψ z)

theorem rotated_sq (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    (∑ z, ‖rotated dual D ψ z‖^2) = ‖ψ‖^2 := by
  calc
    _ = ∑ z, D.p z * ‖ψ‖^2 := by
      apply sum_congr rfl
      intro z _
      rw [rotated,norm_sq_eq_re_inner (𝕜:=ℂ),HaarPair.basisChange_inner,← norm_sq_eq_re_inner,
        retained,norm_smul_inner (H:=States k l g r),Complex.norm_real,Real.norm_eq_abs,
        mul_pow,sq_abs,Real.sq_sqrt (D.nonneg z)]
    _ = _ := by rw [← sum_mul,D.total,one_mul]

def coordDiff {M V : Type} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x y : SamplesOn M N V) :=
  direct (gridDFTList N V ms) q q' (gridDFTList N V ms x - y)

theorem coordDiff_le {M V : Type} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x y : SamplesOn M N V) :
    ‖coordDiff N ms q q' x y‖ ≤ ‖gridDFTList N V ms x - y‖ :=
  direct_norm (gridDFTList N V ms) q q' _

def changeDefect (N : ℕ) [NeZero N] (ms : List (Axis g r)) (q q' : Bool)
    (v : W k l g r) : Digital N k l g r :=
  coordDiff (M:=Axis g r) (V:=States k l g r) N ms q q'
    (encodeBasis N k l g r false v) (encodeBasis N k l g r true v)

theorem pulseState_z (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (z : Fin D.n) :
    pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h z =
      run p t ((family k l g r).incl (initial g r (rotated dual D ψ z))) h := rfl

variable [NeZero g] [NeZero r]

theorem seed_sq (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    (∑ z, ‖changeDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h z)‖^2) ≤
      (basisLoss N g r h T)^2 * ‖ψ‖^2 := by
  rw [← rotated_sq dual D ψ,mul_sum]
  apply sum_le_sum
  intro z _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [pulseState_z]
  unfold changeDefect
  refine (coordDiff_le (M:=Axis g r) (V:=States k l g r) N ms q q' _ _).trans ?_
  exact actual_error (k:=k) (l:=l) (g:=g) (r:=r) N hN hn ms hd hu p t hk hl ha hT ht
    (rotated dual D ψ z)

theorem reference_error {I : Type*} (κ : ℕ) (hκ : 2 ≤ κ)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : I → States k l g r)
    (hψ : HasSum (fun i => ‖ψ i‖^2) 1) :
    let N := 2^(2*κ)
    let err := fun i => ∑ z, ‖changeDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i) p t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ basisLoss N g r h T := by
  intro N err
  have hN : Even N := Even.pow_of_ne_zero even_two (by omega)
  have hn : 16 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2*κ)
  have he (i : I) : err i ≤ (basisLoss N g r h T)^2 * ‖ψ i‖^2 :=
    seed_sq N hN hn ms hd hu p t hk hl ha hT ht q q' dual D (ψ i)
  have hs := hψ.summable.mul_left ((basisLoss N g r h T)^2)
  have hx := Summable.of_nonneg_of_le (fun i => by unfold err;exact sum_nonneg fun _ _ => sq_nonneg _) he hs
  have ht' := Real.sqrt_le_sqrt (Summable.tsum_le_tsum he hx hs)
  rw [tsum_mul_left,hψ.tsum_eq,mul_one,Real.sqrt_sq (basisLoss_nonneg N g r h hT)] at ht'
  exact ⟨hx,ht'⟩

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Restore Field
section

/-! # Hybrid fields for joint reconstruction

A subset of the axes have been replaced by their one-dimensional
piecewise constant reconstructions. All other axes remain continuous.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators

def modeFun (n : ℕ) (t : ℝ) : ℂ := wave n t

theorem mode_level (n : ℕ) : modeFun n = (level n (1:ℂ) : ℝ → ℂ) := by
  funext t
  simp [modeFun,level_apply,Complex.real_smul]

def profile (N : ℕ) [NeZero N] (b : Prop) (n : ℕ) : ℝ → ℂ :=
  if b then Grid.projected N (modeFun n) else modeFun n

theorem profile_measurable (N : ℕ) [NeZero N] (b : Prop) (n : ℕ) :
    Measurable (profile N b n) := by
  unfold profile
  split
  · unfold Grid.projected Grid.reconstruct
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc
  · rw [mode_level]
    exact (level n (1:ℂ)).continuous.measurable

theorem profile_lp (N : ℕ) [NeZero N] (b : Prop) (n : ℕ) :
    MemLp (profile N b n) 2 volume := by
  unfold profile
  split
  · exact (GridFourier.projection_regular N _).2.1
  · rw [mode_level]
    exact (level n (1:ℂ)).memLp 2 volume

def row (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (u : Point g r) :
    domain (HaarLoops.Joint g r) →ₗ[ℂ] ℂ :=
  (Finsupp.lift ℂ ℂ (HaarLoops.Joint g r)
    (fun z => ∏ i, profile N (i ∈ s) (z.2 i) (u i))).comp (ontoDomain _).symm.toLinearMap

def hybrid (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (u : Point g r) :
    Domain V g r →ₗ[ℂ] V :=
  TensorProduct.lift
    { toFun := fun x : V => (row N s u).smulRight x
      map_add' := by intros;ext;simp [smul_add]
      map_smul' := by
        intro z x
        apply LinearMap.ext
        intro v
        exact smul_comm (row N s u v) z x }

theorem hybrid_atom (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (u : Point g r)
    (v : V) (n : Axis g r → ℕ) :
    hybrid N s u (atom v n) = (∏ i, profile N (i ∈ s) (n i) (u i)) • v := by
  simp [hybrid,row,atom,basis,TensorProduct.lift.tmul]

theorem hybrid_empty (N : ℕ) [NeZero N] (u : Point g r) (v : Domain V g r) :
    hybrid N ∅ u v = read false u v := by
  induction v using core_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hb x n =>
    rw [hybrid_atom,← view_end false,view_atom]
    simp [profile,modeFun,twist]

theorem hybrid_mem (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (v : Domain V g r) :
    MemLp (fun u => hybrid N s u v) 2 volume := by
  induction v using core_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add];exact hx.add hy
  | hb x n =>
    let f := fun i => profile N (i ∈ s) (n i)
    have hi (i) : Integrable (fun t => ‖f i t‖ ^ 2) := GridFourier.square_integrable
      (profile_lp N (i ∈ s) (n i))
    have hp : Integrable (fun u : Point g r => ∏ i, ‖f i (u i)‖ ^ 2) :=
      Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun i t => ‖f i t‖^2) hi
    have hm : Measurable (fun u : Point g r => ∏ i, f i (u i)) :=
      Finset.measurable_fun_prod _ fun i _ =>
        (profile_measurable N (i ∈ s) (n i)).comp (measurable_pi_apply i)
    simp only [hybrid_atom]
    apply (memLp_two_iff_integrable_sq_norm
      (hm.aestronglyMeasurable.smul (aestronglyMeasurable_const (b:=x)))).mpr
    change Integrable (fun u : Point g r => ‖(∏ i, f i (u i)) • x‖ ^ 2)
    simp only [norm_smul,norm_prod,mul_pow,← prod_pow]
    exact hp.mul_const _

def hybridField (N : ℕ) [NeZero N] (s : Finset (Axis g r)) :
    Domain V g r →ₗ[ℂ] Waves V g r where
  toFun v := (hybrid_mem N s v).toLp _
  map_add' v w := by
    simp only [map_add]
    exact MemLp.toLp_add (hybrid_mem N s v) (hybrid_mem N s w)
  map_smul' c v := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul c (hybrid_mem N s v)

theorem hybrid_ae (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (v : Domain V g r) :
    ⇑(hybridField N s v) =ᵐ[volume] fun u => hybrid N s u v := (hybrid_mem N s v).coeFn_toLp

theorem hybrid_zero (N : ℕ) [NeZero N] (v : Domain V g r) :
    hybridField N ∅ v = measureBasis (H:=V) (g:=g) (r:=r) false v := by
  apply Lp.ext
  filter_upwards [hybrid_ae N ∅ v,waves_ae false v] with u hu hv
  change _ = waves false v u
  rw [hu,hv,hybrid_empty]

end FourierSchur.PulseGrid

end
end

-- Exterior Power Wire Divide
section

/-! Exact equal-time subdivisions for a retained swap call with denominator b.
One more than the integer quotient suffices and is bounded by 2b/r. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open QueryPrecision NormedSpace ModeDecomposition
variable {r b : ℕ} {t : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]

def calls (b r : ℕ) := b / r + 1
def short (b r : ℕ) (t : ℝ) := t * b / ((calls b r:ℝ) * r)

theorem call_budget (hr : 0 < r) (hb : r ≤ b) :
    b ≤ calls b r * r ∧ calls b r * r ≤ 2*b := by
  rw [calls,Nat.add_mul,one_mul,mul_comm (b/r)]
  have h₁ := Nat.mod_add_div b r
  have h₂ := Nat.mod_lt b hr
  omega

theorem short_bound (hr : 0 < r) (hb : r ≤ b) (ht : |t| ≤ 1) :
    |short b r t| ≤ 1 := by
  have h₁ : 0 < calls b r := Nat.succ_pos _
  have h₂ : (b:ℝ) ≤ (calls b r:ℝ)*r := by exact_mod_cast (call_budget hr hb).1
  rw [short,abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ b from Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (calls b r:ℝ)*r),div_le_one (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) ht).trans h₂

theorem iterate (B : E →L[ℂ] E) (z : ℂ) (n : ℕ) (x : E) :
    (fun y => exp (z • B) y)^[n] x = exp (((n:ℂ)*z) • B) x := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_mul,one_mul,add_comm,
      add_smul,exp_add_of_commute (((Commute.refl B).smul_left _).smul_right _)]
    rfl

theorem subdivide (hr : 0 < r) (hb : r ≤ b) (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    (fun y => evolution B b (short b r t) y)^[calls b r] x = evolution B r t x := by
  have hb' := hr.trans_le hb
  have hn : 0 < calls b r := Nat.succ_pos _
  have h : (calls b r:ℂ) * ((↑(-short b r t / (b:ℝ)):ℂ) * Complex.I) =
      (↑(-t / (r:ℝ)):ℂ) * Complex.I := by
    unfold short
    push_cast
    have h₁ : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have h₂ : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb'.ne'
    have h₃ : (calls b r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  unfold evolution ModeDecomposition.rotation
  rw [iterate,h]

/-- Rounding the alphabet up to a multiple of r avoids any clock division. -/
theorem same_time {n : ℕ} (hr : 0 < r) (hn : 0 < n) (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    (fun y => evolution B (n*r:ℕ) t y)^[n] x = evolution B r t x := by
  have h : (n:ℂ) * ((↑(-t / ((n*r:ℕ):ℝ)):ℂ) * Complex.I) =
      (↑(-t / (r:ℝ)):ℂ) * Complex.I := by
    push_cast
    have h₁ : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have h₂ : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  unfold evolution ModeDecomposition.rotation
  rw [iterate,h]

end FourierSchur.ExteriorPowerWire

end
end

-- Original Alphabet Interaction
section

/-! # Exact restriction of the swap and contraction sums of (2.9)

The input is supported on the first j letters of set zero. In a swap
both source letters must be present. In a contraction only one source
letter is needed. The two summands in the parity average cancel when
the common destination lies outside the original alphabet.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir Collective HaarPair HaarTrace PaddedPhysical Finset
open scoped Classical
variable {k l j w s : ℕ}

def inside (h : j ≤ s) : Fin j ↪ Fin (2*s) :=
  ⟨fun i => zeroLetter (Fin.castLE h i),fun _ _ he =>
    Fin.castLE_injective h (congrArg Prod.snd (finProdFinEquiv.injective he))⟩

theorem zero_outside (h : j ≤ s) (a : Fin s) (ha : a ∉ Set.range (Fin.castLE h)) :
    zeroLetter a ∉ Set.range (inside h) := by
  rintro ⟨i,hi⟩
  exact ha ⟨i,congrArg Prod.snd (finProdFinEquiv.injective hi)⟩

theorem inside_ne_one (h : j ≤ s) (a : Fin j) (b : Fin s) :
    inside h a ≠ oneLetter b := by
  intro he
  exact zero_ne_one (congrArg Prod.fst (finProdFinEquiv.injective he) : (0:Fin 2) = 1)

theorem pad_setZero (h : j ≤ s) (hw : w ≤ s) (x : Space k l j w) :
    SetZero (pad k l (inside h) hw x) := by
  intro a b hab
  have hr : (a,b) ∈ Set.range (pairWords k l (inside h)) := by
    by_contra hn
    exact hab (padJoint_out _ x.val _ hn)
  obtain ⟨⟨a',b'⟩,he⟩ := hr
  have ha : a = word k (inside h) a' := (congrArg Prod.fst he).symm
  have hb : b = word l (inside h) b' := (congrArg Prod.snd he).symm
  rw [ha,hb]
  exact ⟨fun i => inside_ne_one h (a' i),fun i => inside_ne_one h (b' i)⟩

theorem pad_absent {d : ℕ} (e : Fin j ↪ Fin d) (hw : w ≤ s)
    (u : Bool) (i b : Fin d) (hb : b ∉ Set.range e) (x : Space k l j w) :
    ops k l d s u i b (pad k l e hw x) = 0 := by
  apply Subtype.ext
  cases u
  · change left i b (padJoint k l e x.val) = 0
    ext ⟨a,y⟩
    change vec k d (E k i b (first y (padJoint k l e x.val))) a = 0
    rw [kills_absent,map_zero]
    · rfl
    · intro z hz t he
      rw [read_first] at hz
      apply hz
      apply padJoint_out
      rintro ⟨p,hp⟩
      exact hb ⟨p.1 t,(congrFun (congrArg Prod.fst hp) t).trans he⟩
  · change right i b (padJoint k l e x.val) = 0
    ext ⟨a,y⟩
    change vec l d (E l i b (second a (padJoint k l e x.val))) y = 0
    rw [kills_absent,map_zero]
    · rfl
    · intro z hz t he
      rw [read_second] at hz
      apply hz
      apply padJoint_out
      rintro ⟨p,hp⟩
      exact hb ⟨p.2 t,(congrFun (congrArg Prod.snd hp) t).trans he⟩

theorem absent (h : j ≤ s) (hw : w ≤ s) (u : Bool) (i b : Fin s)
    (hb : b ∉ Set.range (Fin.castLE h)) (x : Space k l j w) :
    blockEntry k l s u i b (pad k l (inside h) hw x) = 0 :=
  pad_absent (inside h) hw u _ _ (zero_outside h b hb) x

theorem entry_pad (h : j ≤ s) (hw : w ≤ s) (u : Bool) (i b : Fin j)
    (x : Space k l j w) :
    blockEntry k l s u (Fin.castLE h i) (Fin.castLE h b) (pad k l (inside h) hw x) =
      pad k l (inside h) hw (ops k l j w u i b x) :=
  pad_ops (inside h) hw u i b x

def interaction (k l j w : ℕ) (dual : Bool) : Op (Space k l j w) :=
  if dual then contractSum (ops k l j w false) (ops k l j w true)
  else swapSum (ops k l j w false) (ops k l j w true)

theorem interaction_self (k l j w : ℕ) (dual : Bool) :
    star (interaction k l j w dual) = interaction k l j w dual :=
  paired_self (ops k l j w) (fun a => (sectors k l j w a).adjoint)
    (different false true (by decide)) dual

theorem swap_pad (h : j ≤ s) (hw : w ≤ s) (x : Space k l j w) :
    blockHamiltonian k l s false (pad k l (inside h) hw x) =
      pad k l (inside h) hw (interaction k l j w false x) := by
  simp only [blockHamiltonian,interaction,Bool.false_eq_true,if_false,swapSum,
    _root_.sum_apply,mul_apply_eq_comp,map_sum]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    apply sum_eq_zero
    intro b _
    have hc : Commute (blockEntry k l s false b i) (blockEntry k l s true i b) :=
      different false true (by decide) _ _ _ _
    have he := DFunLike.congr_fun hc.eq (pad k l (inside h) hw x)
    rw [mul_apply_eq_comp,mul_apply_eq_comp,absent h hw _ _ _ hi,map_zero] at he
    exact he
  · intro i
    refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
    · intro b hb
      rw [absent h hw _ _ _ hb,map_zero]
    · intro b
      rw [entry_pad,entry_pad]

theorem outside_flip (h : j ≤ s) (hw : w ≤ s) (i : Fin j) (b : Fin s)
    (hb : b ∉ Set.range (Fin.castLE h)) (x : Space k l j w) :
    let U := parity k l s (inside h)
    let z := pad k l (inside h) hw x
    let C := blockEntry k l s false b (Fin.castLE h i)
    let B := blockEntry k l s true b (Fin.castLE h i)
    U (C (B z)) = -(C (B z)) := by
  intro U z C B
  have hz : U z = z := parity_pad _ _ _
  have hr : B (U z) = U (B z) := parity_right _ _ _ _
  have hl : C (U (B z)) = (sign (inside h) (zeroLetter b) * sign (inside h) (inside h i)) •
      U (C (B z)) := parity_left _ _ _ _
  rw [← hr,hz,sign_at,sign_out _ _ (zero_outside h b hb),mul_one,neg_one_smul] at hl
  exact neg_eq_iff_eq_neg.mp hl.symm

def averaged (k l : ℕ) (h : j ≤ s) : Op (PairSpace k l s) :=
  let U := parity k l s (inside h)
  let H := blockHamiltonian k l s true
  (2:ℂ)⁻¹ • (H + U * H * U)

theorem half_sum_self {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (H U : R) (hH : star H = H) (hU : star U = U) :
    star ((2:ℂ)⁻¹ • (H + U * H * U)) = (2:ℂ)⁻¹ • (H + U * H * U) := by
  rw [star_smul,star_inv₀,star_ofNat,star_add,star_mul,star_mul,hH,hU,mul_assoc]

theorem averaged_self (k l : ℕ) (h : j ≤ s) :
    star (averaged k l h) = averaged k l h := by
  exact half_sum_self (blockHamiltonian k l s true) (parity k l s (inside h))
    (block_self k l s true) (parity_star k l s (inside h))

theorem contract_pad (h : j ≤ s) (hw : w ≤ s) (x : Space k l j w) :
    averaged k l h (pad k l (inside h) hw x) =
      pad k l (inside h) hw (interaction k l j w true x) := by
  simp only [averaged,blockHamiltonian,interaction,if_true,contractSum,
    _root_.sum_apply,mul_apply_eq_comp,_root_.smul_apply,_root_.add_apply,
    parity_pad,map_sum,← sum_add_distrib,smul_sum]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    apply sum_eq_zero
    intro b _
    rw [absent h hw _ _ _ hi,map_zero,map_zero,add_zero,smul_zero]
  · intro i
    refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
    · intro b hb
      rw [outside_flip h hw i b hb,add_neg_cancel,smul_zero]
    · intro b
      rw [entry_pad,entry_pad,parity_pad,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

def restricted (k l : ℕ) (h : j ≤ s) (dual : Bool) : Op (PairSpace k l s) :=
  if dual then averaged k l h else blockHamiltonian k l s false

theorem restricted_self (k l : ℕ) (h : j ≤ s) (dual : Bool) :
    star (restricted k l h dual) = restricted k l h dual := by
  cases dual
  · exact block_self k l s false
  · exact averaged_self k l h

theorem restricted_pad (h : j ≤ s) (hw : w ≤ s) (dual : Bool) (x : Space k l j w) :
    restricted k l h dual (pad k l (inside h) hw x) =
      pad k l (inside h) hw (interaction k l j w dual x) := by
  cases dual
  · exact swap_pad h hw x
  · exact contract_pad h hw x

end FourierSchur.OriginalAlphabet

end
end

-- Schedule Vacuum
section

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse HaarDynamics Fock FockWords FockCoupling Collective Finset GridSymbol
open scoped TensorProduct
variable {k l g r : ℕ}

theorem act_tree {I R : Type} (X : I → Op R) (t : FourierSchur.Pulse.Tree I) :
    act (treeEval X t) = treeEval (fun i => act (X i)) t := by
  induction t with
  | letter i => rfl
  | fork a b ha hb =>
    rw [treeEval,treeEval,← ha,← hb]
    rfl

theorem act_quartic {I R : Type} (X : I → Op R) (v : List (ℝ × FourierSchur.Pulse.Tree I)) :
    act (quarticEval v X) = quarticEval v (fun i => act (X i)) := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    change act ((t.1:ℂ) • treeEval X t.2 + quarticEval v X) =
      (t.1:ℂ) • treeEval (fun i => act (X i)) t.2 + quarticEval v (fun i => act (X i))
    rw [← ih,← act_tree]
    rfl

theorem merge_quartic (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Terms)
    (x : Pulse.D k l g r) :
    merge k l g r (quarticEval v (fun i => (-Complex.I) • (chosen r hg d i).H k l) x) =
      act (quarticEval v (fields g r (sitesL k l) (sitesR k l) d)) (merge k l g r x) := by
  rw [act_quartic]
  exact (quartic_intertwine (E:=Pulse.D k l g r) (V:=Vec (Archive k l g r))
    (fun i => (-Complex.I) • (chosen r hg d i).H k l)
    (fun i => act (fields g r (sitesL k l) (sitesR k l) d i))
    (merge k l g r) (fun i u => (merge_pulse hg d i u).symm) v x).symm

theorem inject_skew (d : Bool) (y : ℝ) (ψ : States k l g r)
    (v : WordSpace (Sites k l) (Letters g r))
    (hv : injectData k l g r ψ = embed (0 : Occupation g r) v) :
    injectData k l g r (skewBlock k l (g*r) d y ψ) = embed (0 : Occupation g r)
      (((-Complex.I)*polarity y) • paddedTarget (sitesL k l) (sitesR k l) d v) := by
  rw [skewBlock,_root_.smul_apply,map_smul,inject_H d ψ v hv,Nat.cast_mul,paddedTarget]
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true,map_smul,smul_smul]

theorem prepare_quartic (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Terms)
    (x : States k l g r) (w : WordSpace (Sites k l) (Letters g r))
    (hw : injectData k l g r x = embed (0 : Occupation g r) w) :
    merge k l g r (quarticEval v (fun i => (-Complex.I) • (chosen r hg d i).H k l)
      (HaarLoops.initial g r x)) =
      act (quarticEval v (fields g r (sitesL k l) (sitesR k l) d)) (embed (0 : Occupation g r) w) := by
  rw [merge_quartic]
  exact congrArg (act (quarticEval v (fields g r (sitesL k l) (sitesR k l) d))) hw

theorem physical_schedule_vacuum (hg : ∃ b : ℕ, g = 2^b) (hr : r ≠ 0)
    (dual : Bool) (y : ℝ) (x : States k l g r) (hx : SetZero x) :
    quarticEval (terms (invert dual y)) (fun i => (-Complex.I) • (chosen r hg dual i).H k l)
      (HaarLoops.initial g r x) = HaarLoops.initial g r (skewBlock k l (g*r) dual y x) := by
  obtain ⟨v,hv⟩ := zero_embedding hx
  apply merge_injective k l g r
  have h₁ := prepare_quartic hg dual (terms (invert dual y)) x v hv
  have h₂ := schedule_vacuum hr (sitesL k l) (sitesR k l) (sites_disjoint k l) dual y v
  have h₃ := inject_skew dual y x v hv
  exact (h₁.trans h₂).trans h₃.symm

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Batch Copies
section

/-! Make control costs explicit in the two lists of children. The gate
compiler has factor 22. A tensor device also occurs under a length flag,
hence 22^2. The stronger mass bound for Algorithm 5.1 makes room for
22 copies of every direct request without changing the contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
variable {L m W P : ℕ} {B : ℝ} {xs : List Chunk}

def copies {α : Type} (n : ℕ) (t : List α) := (List.replicate n t).flatten

theorem copies_mem {α : Type} {n : ℕ} {t : List α} {a : α} (h : a ∈ copies n t) :
    a ∈ t := by
  obtain ⟨s,hs,ha⟩ := List.mem_flatten.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
  exact ha

theorem copies_sum {α : Type} [AddCommMonoid α] (n : ℕ) (t : List α) :
    (copies n t).sum = n • t.sum := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [show copies (n+1) t = t ++ copies n t by simp [copies,List.replicate_succ],
      List.sum_append,ih,succ_nsmul,add_comm]

theorem copies_map {α β : Type} (n : ℕ) (t : List α) (f : α → β) :
    (copies n t).map f = copies n (t.map f) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies,List.replicate_succ,List.flatten_cons,List.map_append] at *
    rw [ih]

theorem copies_flat {α β : Type} (n : ℕ) (t : List α) (f : α → List β) :
    (copies n t).flatMap f = copies n (t.flatMap f) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies,List.replicate_succ,List.flatten_cons,List.flatMap_append] at *
    rw [ih]

def controlledBudget (L P : ℕ) : ℝ := 484*multiplier L P

theorem controlled_node (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (h : List.Forall₂ (Receipt m P) (program L m W) xs)
    (hb : controlledBudget L P ≤ B) :
    ∃ D : Node m W B, List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 484 (xs.flatMap Chunk.tensors) ∧
      ((xs.map Chunk.gates).sum:ℝ) ≤ m * multiplier L P := by
  obtain ⟨hv,ha⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  obtain ⟨hg,he⟩ := receipts h hv
  have hs : (xs.map Chunk.cap).sum ≤ factor L*m := he.le.trans ha
  have hf : 1 ≤ factor L := Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < L))
  have ht : 44*(capacities L m W).sum ≤ m := by
    simpa [fourierChildren,Function.comp_def] using controlled_mass hL hw hw' hm
  have hh : 2*(copies 22 (capacities L m W)).sum ≤ m := by
    rw [copies_sum,smul_eq_mul,← mul_assoc]
    exact ht
  have hc : ∀ c ∈ copies 22 (capacities L m W), 2 ≤ c := by
    intro c hc
    exact ((valid_children (by omega : 100 ≤ L) hw hw' hm).1 c (copies_mem hc)).1
  have hj : ((copies 484 xs).map Chunk.cap).sum ≤ (484*factor L)*m := by
    rw [copies_map,copies_sum,smul_eq_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  obtain ⟨D,hd,ht',_⟩ := tensor_node _ (copies 484 xs) (hw.trans hw') hw
    (by omega : 1 ≤ 484*factor L) hc hh (fun _ hy => hg _ (copies_mem hy)) hj
  have hb' : 2*((484*factor L:ℕ):ℝ)*P ≤ B := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans (le_of_eq ?_) hb
    unfold controlledBudget multiplier
    ring
  have hgt : ((xs.map Chunk.gates).sum:ℝ) ≤ m * multiplier L P := by
    rw [mul_comm]
    unfold multiplier
    exact_mod_cast (chunk_cost hg hs).2
  rw [copies_flat] at ht'
  exact ⟨⟨D.k,D.d,D.j,D.a,D.nontrivial,D.half,D.mass.trans
    (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg m)),
    fun i => (D.bound i).trans (mul_le_mul_of_nonneg_left hb' (radius_nonneg _ _))⟩,
    hd,ht',hgt⟩

end FourierSchur.RecursionNode

end
end

-- Recursion Node Precision
section

/-! An explicit choice of internal precision and depth. The transformed
problem now has only requests for change-of-basis circuits. The last
bound charges all local gates and children using the recorded ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (narrow)
variable {n W t : ℕ} {ε : ℝ}

theorem internal_precision (ht : 2 ≤ t) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hl : Real.log (2*n/ε) ≤ t) :
    let L := 2000*t
    1000 ≤ L ∧ 1000+64*(1+7*((2*t+1:ℕ):ℝ)) ≤ (L:ℝ) ∧
    n < 2^(2*t+1) ∧ n ≤ 4^L ∧ (n:ℝ) ≤ Real.exp L ∧ Real.exp (-(1:ℝ)*L) ≤ ε := by
  intro L
  have hu : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hL : t ≤ L := by unfold L; omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := size_of_precision hn le_rfl he he' hl
  refine ⟨by unfold L; omega,?_,?_,h₂.trans (Nat.pow_le_pow_right (by decide) hL),
    h₁.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hL)),?_⟩
  · unfold L
    push_cast
    linarith
  · rw [pow_succ,pow_mul]
    have hp : 0 < (4:ℕ)^t := by positivity
    norm_num
    omega
  · have h : 2*n/ε ≤ Real.exp L := (Real.log_le_iff_le_exp (by positivity)).mp
      (hl.trans (Nat.cast_le.mpr hL))
    rw [neg_mul,one_mul,Real.exp_neg,inv_eq_one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [(div_le_iff₀ he).mp h])

theorem at_precision (ht : 2 ≤ t) (hw : 1 ≤ W) (hw' : W ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hl : Real.log (2*n/ε) ≤ t) :
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      (∀ G, p.supplied G → (narrow Main.data n W).both (p.fee G) ε) ∧
      ∀ G, p.supplied G → ∀ B : ℝ, 0 ≤ B →
        (∀ e ∈ p.ledger G, e.2 ≤ B*e.1) → p.fee G ≤ 2*B*n := by
  obtain ⟨hL,hlarge,hd,hm,hsize,herr⟩ :=
    internal_precision ht (hw.trans hw') he he' hl
  obtain ⟨p,tree,circ⟩ := expand_all (by norm_num : (0:ℝ) < 1)
    hlarge hw hw' hd hm hsize
  refine ⟨p,tree,?_,fun G hg _ hb => tree_cost hL hb tree hw hw' hm G hg⟩
  intro G hg
  obtain ⟨a,c,hc,run⟩ := circ G hg
  exact ⟨a,c,hc,fun x y h hn => ⟨(run x y h hn).1.trans herr,(run x y h hn).2.trans herr⟩⟩

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Input
section

/-! Accuracy and logarithmic size of the binary precision counter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

def bits (n r : ℕ) := Nat.clog 2 (2*n*r)+2

theorem logarithm (N : ℕ) (h : 1 < N) :
    Real.log N ≤ Nat.clog 2 N ∧ (Nat.clog 2 N : ℝ) ≤ 2*Real.log N + 1 := by
  have hk := Nat.clog_pos (by decide : 1 < 2) h
  have hl : (N:ℝ) ≤ 2^(Nat.clog 2 N) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have hu : (2:ℝ)^((Nat.clog 2 N).pred) ≤ N := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (b:=2) (by decide) h).le
  have ha := Real.log_le_log (by positivity) hl
  have hb := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at ha
  rw [Real.log_pow,Nat.pred_eq_sub_one,Nat.cast_sub hk,Nat.cast_one] at hb
  have hz : (1:ℝ) ≤ Nat.clog 2 N := by exact_mod_cast hk
  constructor
  · refine ha.trans ?_
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  · have hx : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hb,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hz)]

theorem bits_bounds {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    let t := bits n ⌈1/ε⌉₊
    2 ≤ t ∧ Real.log (2*n/ε) ≤ t ∧ (t:ℝ) ≤ 8*Real.log (2*n/ε) := by
  let r := ⌈1/ε⌉₊
  let z := 2*(n:ℝ)/ε
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 10 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have hb : (1:ℝ)/ε ≤ r := Nat.le_ceil _
  have hc : (r:ℝ) < 1/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have hz : 10 ≤ z := (le_div_iff₀ he).mpr (by linarith)
  have hr : 1 < 2*n*r := by
    have : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
    have := Nat.mul_le_mul (show 2 ≤ 2*n by omega) this
    omega
  have hl : z ≤ ((2*n*r:ℕ):ℝ) := by
    push_cast
    exact (show z = 2*n*(1/ε) by unfold z; ring).trans_le
      (mul_le_mul_of_nonneg_left hb (by positivity))
  have hu : ((2*n*r:ℕ):ℝ) ≤ 2*z := by
    push_cast
    refine (mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ 2*(1/ε) by linarith)
      (by positivity : 0 ≤ 2*(n:ℝ))).trans_eq ?_
    unfold z
    ring
  have ho : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le (by linarith : 0 < z)).mpr (by linarith [Real.exp_one_lt_d9])
  have hi := Real.log_le_log (by linarith : 0 < ((2*n*r:ℕ):ℝ)) hu
  rw [Real.log_mul (by norm_num) (by linarith : z ≠ 0)] at hi
  have ho' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨h₁,h₂⟩ := logarithm _ hr
  change 2 ≤ Nat.clog 2 (2*n*r)+2 ∧ Real.log z ≤ ((Nat.clog 2 (2*n*r)+2:ℕ):ℝ) ∧
    ((Nat.clog 2 (2*n*r)+2:ℕ):ℝ) ≤ 8*Real.log z
  refine ⟨Nat.le_add_left _ _,?_,?_⟩
  · push_cast
    exact (Real.log_le_log (by linarith : 0 < z) hl).trans
      (h₁.trans (le_add_of_nonneg_right (by norm_num)))
  · push_cast
    linarith only [h₂,hi,ho',ho]

end FourierSchur.RecursionNodePrint

end
end

-- Recursion Node Print Loop
section

/-! Iterate a finite row substitution while keeping the original header.
The running-time certificate bounds the actual intermediate tapes. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat)
variable {α β : Type}
section
variable [Data β]

def mass (xs : List β) := size (Rows.mk xs)

theorem mass_nil : mass ([] : List β) = 0 := rfl

theorem mass_single (b : β) : mass [b] = 2*size b+1 := by
  change (store code [b]).length = _
  rw [store_cons,pack_length]
  rfl

theorem mass_append (u v : List β) : mass (u ++ v) = mass u + mass v := by
  change (store code (u ++ v)).length = _
  rw [store_append,List.length_append]
  rfl

end

def sweep (g : β → List β) (k : ℕ) (xs : List β) :=
  (fun ys : List β => ys.flatMap g)^[k] xs

theorem first (g : β → List β) (k : ℕ) (x : β) :
    sweep g (k+1) [x] = sweep g k (g x) := by
  simp only [sweep, Function.iterate_succ_apply,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem spread (g : β → List β) (k : ℕ) (u v : List β) :
    sweep g k (u ++ v) = sweep g k u ++ sweep g k v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    simp only [sweep,Function.iterate_succ_apply,List.flatMap_append]
    exact ih _ _

theorem freeze {g : β → List β} {x : β} (h : g x = [x]) (k : ℕ) :
    sweep g k [x] = [x] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [first,h,ih]

theorem empty (g : β → List β) (k : ℕ) : sweep g k [] = [] :=
  Function.iterate_fixed (f:=fun ys : List β => ys.flatMap g) (by rfl) k

def advance (g : α → β → List β) (z : α × Rows β) :=
  (z.1, Rows.mk (z.2.vals.flatMap (g z.1)))

theorem advance_iter (g : α → β → List β) (a : α) (xs : List β) (k : ℕ) :
    (advance g)^[k] (a,Rows.mk xs) = (a,Rows.mk (sweep (g a) k xs)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; unfold sweep; rw [Function.iterate_succ_apply']; rfl

theorem sweep_fast [Data α] [Data β] {d : α → ℕ} {start : α → List β} {g : α → β → List β}
    (hd : Small d) (hs : Fast (fun a => Rows.mk (start a)))
    (hg : Fast (fun z : α × β => Rows.mk (g z.1 z.2)))
    (P : Polynomial ℕ)
    (hb : ∀ a k, k ≤ d a → mass (sweep (g a) k (start a)) ≤ P.eval (size a)) :
    Fast (fun a => Rows.mk (sweep (g a) (d a) (start a))) := by
  have hu : Fast (advance g) := (fast_id (α:=α × Rows β)).fst.pair (fast_flatMap hg)
  have hv := EffectiveLibraryBits.iterate hd.digits (fast_id.pair hs) hu (2*X+1+P) (by
    intro a k hk
    rw [List.length_replicate] at hk
    rw [advance_iter,size_pair,eval_add,eval_add,eval_mul,eval_ofNat,eval_X,eval_one]
    exact Nat.add_le_add_left (hb a k hk) _)
  simpa only [List.length_replicate,advance_iter] using hv.snd

end FourierSchur.RecursionNodePrint

/-! The parallel substitution visits the exact ordered program. Each
unfinished rectangle costs at most one of its eventual output slots.
This avoids any allocation proportional to the complete binary tree. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

variable {L m W d s v a : ℕ}

def slot (m : ℕ) := 64*(m+1)

theorem tag_charge {t i j k : ℕ} {y : Bool} {q : Site} (b : Bool)
    (ht : t ≤ 3) (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m)
    (hq : fields q = (t,i,j,k,y)) :
    mass [(q,b)] ≤ slot m := by
  have hn (z : ℕ) : size z ≤ z := TMRequest.size_bound _ _ Nat.lt_two_pow_self
  have he : size q = size (fields q) := rfl
  rw [mass_single,size_pair,he,hq,size_pair,size_pair,size_pair,size_pair,size_bool,size_bool,slot]
  have := hn i
  have := hn j
  have := hn k
  have := hn t
  omega

theorem leaf_charge (hs : s ≤ m) (hv : v ≤ m) (b : Bool) :
    mass [(Site.leaf s v,b)] ≤ slot m :=
  tag_charge (t:=1) (k:=0) (y:=false) b (by decide) hs hv (Nat.zero_le _) rfl

theorem perm_charge (hs : s ≤ m) (hv : v ≤ m) (b : Bool) :
    mass [done (.perm s v b)] ≤ slot m :=
  tag_charge (t:=3) (k:=0) (y:=b) false le_rfl hs hv (Nat.zero_le _) rfl

theorem pair_charge (hs : s ≤ m) (hv : v ≤ m) :
    mass (pair s v) ≤ (convertPair s v).length*slot m := by
  unfold pair convertPair
  split
  · change mass ([done (.perm v s true)] ++ [done (.perm s v false)]) ≤ 2*slot m
    rw [mass_append,two_mul]
    exact Nat.add_le_add (perm_charge hv hs _) (perm_charge hs hv _)
  · exact Nat.zero_le _

theorem stay (L m k : ℕ) (q : Site) :
    sweep (visit L m) k [done q] = [done q] := freeze (by rfl) _

theorem frozen (L m k s v : ℕ) :
    sweep (visit L m) k (pair s v) = pair s v := by
  unfold pair convertPair
  split
  · change sweep _ k ([done (.perm v s true)] ++ [done (.perm s v false)]) = _
    rw [spread,stay,stay]
    rfl
  · exact empty _ k

theorem sweep_plan (pl : Encoding.Plan (L^5) m W d s v a) :
    sweep (visit L m) d [pending s v] = (sites L m d s v).map done ∧
    ∀ k ≤ d, mass (sweep (visit L m) k [pending s v]) ≤ (sites L m d s v).length * slot m := by
  induction pl with
  | @leaf d s v hv ho hm hw hs =>
    have h : visit L m (pending s v) = [done (.leaf s v)] := by
      change splitAt L m s v = _
      rw [splitAt,if_pos hs]
    rw [sites,if_pos hs,first,h,stay]
    refine ⟨rfl,?_⟩
    rintro (_|k) _
    · rw [List.length_singleton,one_mul]
      exact leaf_charge hm (ho.trans hm) true
    · rw [first,h,stay,List.length_singleton,one_mul]
      exact leaf_charge hm (ho.trans hm) false
  | @node d s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    have h : visit L m (pending s v) = fork u s v p w := by
      change splitAt L m s v = _
      rw [splitAt,if_neg (not_le.mpr hs)]
      dsimp only
      rw [← hu,← hp,← hw']
    rw [sites,if_neg (not_le.mpr hs)]
    dsimp only
    rw [← hu,← hp,← hw']
    constructor
    · rw [first,h,fork,spread,spread,spread,spread,frozen,frozen,stay,iha.1,ihb.1]
      simp only [List.map_append,List.map_cons,List.map_nil,pair]
    · have hi : u ≤ m := by have := hc.upper; omega
      have hj : p ≤ m := by have := hc.lower; omega
      have hv' := ho.trans hm
      have hk := hc.width.trans hv'
      rintro (_|k) he
      · refine (leaf_charge hm hv' true).trans (Nat.le_mul_of_pos_left _ ?_)
        simp only [List.length_append,List.length_singleton]
        omega
      · rw [first,h,fork,spread,spread,spread,spread,frozen,frozen,stay]
        simp only [mass_append,List.length_append,List.length_singleton,add_mul,one_mul]
        exact Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (iha.2 k (by omega)) (pair_charge hi hv'))
          (tag_charge (t:=2) (y:=false) false (by decide) hi hm hv' rfl))
          (Nat.add_le_add (ihb.2 k (by omega)) (pair_charge hj hk))

end FourierSchur.RecursionNodePrint

/-! The full list of sites on one Fourier node, printed in chronological
order using only the dimensions and the precision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat eval_pow)
abbrev Header := Ix × Ix × Ix

def usable (L m W : ℕ) :=
  decide (100 ≤ L) && decide (1 ≤ W) && decide (W ≤ m) && decide (m ≤ 4^L)

theorem usable_iff (L m W : ℕ) :
    usable L m W ↔ 100 ≤ L ∧ 1 ≤ W ∧ W ≤ m ∧ m ≤ 4^L := by
  simp [usable,and_assoc]

def seed (L m W : ℕ) : List Mark :=
  if usable L m W then
    if m ≤ (L^5)^4 then [done .small]
    else [pending m W] ++ [done (.perm m W true)]
  else []

def planList (L m W : ℕ) := if usable L m W then program L m W else []

theorem seed_formula (L m W : ℕ) :
    sweep (visit L m) (12*L) (seed L m W) = (planList L m W).map done ∧
    ∀ j ≤ 12*L, mass (sweep (visit L m) j (seed L m W)) ≤ factor L * m * slot m := by
  unfold seed planList
  by_cases h : usable L m W
  · rw [if_pos h,if_pos h]
    obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp h
    have he := Nat.mul_le_mul_right (slot m) (count_sites (by omega : 4 ≤ L) hw hw' hm)
    unfold program at he ⊢
    split
    next hs =>
      rw [if_pos hs] at he
      refine ⟨stay ..,fun k _ => le_trans ?_ he⟩
      rw [stay,List.length_singleton,one_mul]
      exact tag_charge (t:=0) (i:=0) (j:=0) (k:=0) (y:=false) false
        (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
    next hs =>
      rw [if_neg hs] at he
      have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega) _)
      obtain ⟨a,pl⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
        (Encoding.logarithmic_depth (by omega) hw' hm)
      obtain ⟨hc,hd⟩ := sweep_plan pl
      have ht (k : ℕ) := spread (visit L m) k [pending m W] [done (.perm m W true)]
      simp only [stay] at ht
      constructor
      · rw [ht,hc,List.map_append]; rfl
      · intro k hk
        rw [ht,mass_append]
        rw [List.length_append,List.length_singleton,add_mul,one_mul] at he
        exact (Nat.add_le_add (hd k hk) (perm_charge le_rfl hw' _)).trans he
  · rw [if_neg h,if_neg h]
    exact ⟨empty ..,fun k _ => by rw [empty,mass_nil]; exact Nat.zero_le _⟩

section
variable {α : Type} [Data α] {L m W : α → ℕ}

theorem usable_fast (hl : Small L) (hm : Fast m) (hw : Fast W) :
    Fast (fun a => usable (L a) (m a) (W a)) := by
  have hx : Fast (fun a => 4^L a) := by
    have h := A2TMSqrt.power ((Small.const 2).mul hl)
    simpa only [pow_mul,show (2:ℕ)^2=4 from rfl] using h
  exact (((nat_le.comp ((fast_const 100).pair hl.binary)).and
    (nat_le.comp ((fast_const 1).pair hw))).and (nat_le.comp (hw.pair hm))).and
      (nat_le.comp (hm.pair hx))

theorem seed_fast (hl : Small L) (hm : Fast m) (hw : Fast W) :
    Fast (fun a => Rows.mk (seed (L a) (m a) (W a))) := by
  have hi := single_fast (pending_fast hm hw)
  have hj := single_fast (done_fast (perm_fast hm hw (fast_const true)))
  simp only [seed,apply_ite Rows.mk]
  exact (usable_fast hl hm hw).branch
    (A2TM.choose (nat_le.comp (hm.pair (npow (npow hl.binary 5) 4)))
      (fast_const (Rows.mk [done Site.small])) (append_fast hi hj)) (fast_const (Rows.mk []))

end

def asHeader (L m W : ℕ) : Header := (⟨L⟩,⟨m⟩,⟨W⟩)

theorem header_fast :
    Fast (fun x : Header => Rows.mk (planList x.1.val x.2.1.val x.2.2.val)) := by
  have hf := fast_id (α:=Header)
  have hl := Small.of_fast hf.fst
  have hm := Small.of_fast hf.snd.fst
  have hw := Small.of_fast hf.snd.snd
  have hg := fast_id (α:=Header × Mark)
  have hv := visit_fast (hl.binary.comp hg.fst) (hm.binary.comp hg.fst) hg.snd
  let P : Polynomial ℕ := 5185*X^2*X*(64*(X+1))
  have hb (x : Header) (k : ℕ) (hk : k ≤ 12*x.1.val) :
      mass (sweep (visit x.1.val x.2.1.val) k (seed x.1.val x.2.1.val x.2.2.val)) ≤
        P.eval (size x) := by
      refine ((seed_formula x.1.val x.2.1.val x.2.2.val).2 k hk).trans ?_
      have hs : size x = 2*x.1.val+1+(2*x.2.1.val+1+x.2.2.val) := by
        obtain ⟨a,b,c⟩ := x
        simp only [size_pair,size_ix]
      have hy : x.1.val ≤ size x := by omega
      have hz : x.2.1.val ≤ size x := by omega
      simp only [P,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one,factor,slot]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2)) hz)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hz _))
  have ht := sweep_fast (d:=fun x : Header => 12*x.1.val)
    (start:=fun x => seed x.1.val x.2.1.val x.2.2.val)
    (g:=fun x => visit x.1.val x.2.1.val)
    ((Small.const 12).mul hl) (seed_fast hl hm.binary hw.binary) hv P hb
  have hu := (fast_map (fast_id (α:=Header × Mark)).snd.fst).comp (hf.pair ht)
  have he (L m W : ℕ) := (seed_formula L m W).1
  simpa only [he,List.map_map,show Prod.fst ∘ done = id from rfl,List.map_id] using hu

theorem plan_fast {α : Type} [Data α] {L m W : α → ℕ}
    (hl : Small L) (hm : Small m) (hw : Small W) :
    Fast (fun a => Rows.mk (planList (L a) (m a) (W a))) :=
  header_fast.comp (Fast.pair hl (Fast.pair hm hw))

end FourierSchur.RecursionNodePrint

end
end
end
end

-- Recursion Node Print Plan
section

/-! Each Fourier child is generated as a separate row. Inverse conversion
sites emit the boundary calls before the rectangle calls. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open RowHalvingPrint (delta_fast width_fast)

section
variable {α β : Type} [Data α] [Data β] {L m W r v : α → ℕ} {q : α → Site}

theorem select_site (hq : Fast q) (f : α → Site → β)
    (hz : Fast (fun a => f a .small))
    (hl : ∀ {s v : α → ℕ}, Fast s → Fast v → Fast (fun a => f a (.leaf (s a) (v a))))
    (he : ∀ {u s v : α → ℕ}, Fast u → Fast s → Fast v →
      Fast (fun a => f a (.extend (u a) (s a) (v a))))
    (hp : ∀ {r v : α → ℕ} {b : α → Bool}, Fast r → Fast v → Fast b →
      Fast (fun a => f a (.perm (r a) (v a) (b a)))) :
    Fast (fun a => f a (q a)) := by
  let x := fun a => fields (q a)
  have hx : Fast x := fields_fast hq
  have h : (fun a => f a (q a)) =
      fun a => if (x a).1 = 0 then f a .small
      else if (x a).1 = 1 then f a (.leaf (x a).2.1 (x a).2.2.1)
      else if (x a).1 = 2 then f a (.extend (x a).2.1 (x a).2.2.1 (x a).2.2.2.1)
      else f a (.perm (x a).2.1 (x a).2.2.1 (x a).2.2.2.2) := by
    funext a
    unfold x
    cases q a <;> rfl
  rw [h]
  have h₁ := hx.snd.fst
  have h₂ := hx.snd.snd.fst
  exact A2TM.choose (nat_eq.comp (hx.fst.pair (fast_const 0))) hz
    (A2TM.choose (nat_eq.comp (hx.fst.pair (fast_const 1))) (hl h₁ h₂)
      (A2TM.choose (nat_eq.comp (hx.fst.pair (fast_const 2)))
        (he h₁ h₂ hx.snd.snd.snd.fst) (hp h₁ h₂ hx.snd.snd.snd.snd)))

theorem three_fast {x : α → β} (hx : Fast x) :
    Fast (fun a => Rows.mk [x a,x a,x a]) :=
  append_fast (single_fast hx) (append_fast (single_fast hx) (single_fast hx))

theorem request_fast (hl : Fast L) (hm : Fast m) (hq : Fast q) :
    Fast (fun a => Rows.mk ((q a).requests (L a) (m a))) := by
  refine select_site hq (fun a s => Rows.mk (s.requests (L a) (m a)))
    (fast_const (Rows.mk [])) (fun _ _ => fast_const (Rows.mk [])) ?_ ?_
  · intro u s z hu hs hz
    have hw := width_fast (least_fast hm (nprod hs hz)) hu hz
    exact three_fast ((nprod (nprod (fast_const 2) (delta_fast hl hu)) hw).pair hz)
  · intro s z b hs hz hb
    have hw := width_fast (least_fast hm (nprod hs hz)) hs hz
    have hd := delta_fast hl hs
    have ht := three_fast ((nprod (nprod (fast_const 3) hd) hw).pair hz)
    have hu := three_fast ((nprod (nprod (fast_const 2) hd) hw).pair hz)
    simp only [Site.requests,apply_ite Rows.mk]
    exact hb.branch (append_fast hu ht) (append_fast ht hu)

end

open RowHalvingPrint (Token Code rowToken rowToken_fast decode_row callCode callCode_eq
  callCode_fast explicitJ explicitJ_eq)
open RowRecursionPrice (changes)

def tickets (L m A : ℕ) : Site → List Token
  | .small | .leaf _ _ => []
  | .extend u s v => (changes L (min m (s*v)) u s v).map
      (fun a => rowToken L u s v (RowHalvingPrint.pack a))
  | .perm r v _ => callCode L (min m (r*v)) r v (explicitJ L (min m (r*v)) r A)

theorem tickets_eq {L m W A J b : ℕ} {q : Site} (hq : q.Valid L m W)
    (ht : timed L m (A:ℝ) J b q) :
    (tickets L m A q).map RowHalvingPrint.decode = batch L m J q := by
  cases q with
  | small => rfl
  | leaf => rfl
  | extend u s v =>
    simp only [tickets,List.map_map,Function.comp_def,decode_row,batch,RowRecursionChild.cap]
    rfl
  | perm r v dir =>
    have e := explicitJ_eq (L:=L) (M:=min m (r*v)) (A:=A) (J:=J) (r:=r)
      hq.2.2.1 ht.1 ht.2.1
    rw [e]
    exact callCode_eq ..

section
variable {α : Type} [Data α] {L m M A u s v : α → ℕ} {q : α → Site}

theorem quad_fast {β : Type} [Data β] {a b c d : α → β}
    (ha : Fast a) (hb : Fast b) (hc : Fast c) (hd : Fast d) :
    Fast (fun i => Rows.mk [a i,b i,c i,d i]) := by
  have h := append_fast (single_fast ha) (append_fast (single_fast hb)
    (append_fast (single_fast hc) (single_fast hd)))
  simpa only [List.cons_append,List.nil_append] using h

theorem row_fast (hl : Fast L) (hm : Fast M) (hu : Fast u) (hs : Fast s) (hv : Fast v) :
    Fast (fun i => Rows.mk ((changes (L i) (M i) (u i) (s i) (v i)).map
      (fun a => rowToken (L i) (u i) (s i) (v i) (RowHalvingPrint.pack a)))) := by
  have ht := width_fast hm hu hv
  have hd := nprod (fast_const 2) (delta_fast hl hu)
  have hp := RowHalvingPrint.rows_fast hl hu hs
  have hc {r w : α → ℕ} (hr : Fast r) (hw : Fast w) (b : Bool) :=
    rowToken_fast hl hu hs hv (hm.pair (hr.pair (hw.pair (fast_const b))))
  simp only [changes,List.map_cons,List.map_nil,RowHalvingPrint.pack]
  exact quad_fast (hc hu hv false) (hc hd ht true) (hc hp ht false) (hc hs hv true)

theorem tickets_fast (hl : Small L) (hm : Fast m) (ha : Small A) (hq : Fast q) :
    Fast (fun i => Rows.mk (tickets (L i) (m i) (A i) (q i))) := by
  refine select_site hq (fun i z => Rows.mk (tickets (L i) (m i) (A i) z))
    (fast_const (Rows.mk [])) (fun _ _ => fast_const (Rows.mk [])) ?_ ?_
  · intro u s v hu hs hv
    exact row_fast hl.binary (least_fast hm (nprod hs hv)) hu hs hv
  · intro r v b hr hv _
    exact callCode_fast hl (least_fast hm (nprod hr hv)) hr hv ha

end
end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Angle Cost
section

/-! # Uniform bit widths of the controlled angle and dyadic score circuits -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {α : Type} [Data α] {x y z r d e : α → ℕ}

theorem bounded_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) (hr : Fast r)
    (hd : Fast d) (he : Fast e) :
    Fast (fun i => ElementaryFunctions.boundedCost (x i) (y i) (z i) (r i) (d i) (e i)) := by
  have hc := nplus (nplus (nplus hx hy) hr) (fast_const 4)
  have hm := nplus (nprod (fast_const 2)
    (nplus (fast_const 2) (nplus (nprod (fast_const 4) hc) (fast_const 7)))) (fast_const 1)
  have h := nplus (nplus (nplus (nplus (nprod hx hd) hd) hz) he) (fast_const 2)
  have hv := nplus (nprod (fast_const 2) h) (fast_const 4)
  have ht := nprod (fast_const 16) (npow (nplus hv (fast_const 1)) 3)
  have hG := nplus (fast_const 2) (nprod hd (nplus (nplus
    (nplus (fast_const 2) (nplus (fast_const 2) (nprod hd ht))) ht) ht))
  exact nplus (nplus hm (nplus hG (fast_const 2))) (nprod hv (fast_const 3))

theorem angle_cost_fast : Fast COneRotation.angleFee := by
  have hx := fast_id (α:=ℕ)
  have hd := nplus (nprod (fast_const 12) hx) (fast_const 1)
  have hp := nplus (nprod (fast_const 6) hx) (fast_const 4)
  have hp' := nplus hp (fast_const 1)
  have hr := nplus (nplus (nplus (nplus hd (fast_const 2)) (fast_const 3)) hp) (fast_const 1)
  have hb := nplus (nplus hr (fast_const 1)) (fast_const 3)
  have hw := nplus (nplus (nplus hb hp) (fast_const 1)) (fast_const 1)
  have hl := nprod (fast_const (1+4^2 : ℕ))
    (nplus (nplus hp' (fast_const 1)) (fast_const 4))
  have ht := bounded_fast hw hp hp' (fast_const 4)
    (nplus (nprod hl (fast_const 2)) (fast_const 2)) (fast_const 1)
  have ho := nplus (nprod (fast_const 2) (nplus hp' (fast_const 1))) (fast_const 4)
  exact nplus (nplus (nplus (ratio_cost_fast hd hp) ht) (fast_const 2)) (nprod ho (fast_const 3))

theorem rotation_budget_fast : Fast COneRotation.budget := by
  have ho := nplus (nprod (fast_const 2) (nplus
    (nplus (nplus (nprod (fast_const 6) (fast_id (α:=ℕ))) (fast_const 4)) (fast_const 1))
      (fast_const 1))) (fast_const 4)
  exact nplus (nplus (nprod (fast_const 16) angle_cost_fast) (fast_const 1))
    (nprod (nplus ho (fast_const 1)) (nplus (nprod (fast_const 384) angle_cost_fast) (fast_const 3)))

theorem address_precision_fast : Fast SmallPrepare.precision :=
  nplus (nprod (fast_const 12) (fast_id (α:=ℕ))) (fast_const 3)

theorem ratioPrice_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallPrepare.ratioPrice (x q) (y q)) := by
  have hu := nplus (nprod (fast_const 12) hy) (fast_const 1)
  have hw := nplus (nplus hy (address_precision_fast.comp hy)) (fast_const 3)
  have ha := nplus (nprod (fast_const 2) (index_fast.comp hx)) (fast_const 2)
  have hp := nplus (nplus ha (nplus (nprod hw (fast_const 2)) (fast_const 2)))
    (nprod hw (fast_const 3))
  have hz := nplus (fast_const 2) (nprod hx (nplus hp
    (nprod (fast_const 16) (npow (nplus hw (fast_const 1)) 3))))
  exact nplus (nplus (nplus hz hz) (division_cost_fast hw hu))
    (nprod (fast_const 100) (npow (nplus (nplus hw hu) (fast_const 2)) 3))

theorem prepare_price_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallPrepare.price (x q) (y q)) := by
  simp only [SmallPrepare.price,SmallPrepare.capacity,SmallCost.scores_width,SmallCost.addr_width]
  have ho := index_fast.comp hx
  have hs := nprod hx (nplus (address_precision_fast.comp hy) (fast_const 1))
  have hc := nplus (nplus (nplus (fast_const 2) (ratioPrice_fast hx hy)) hs) ho
  have hp := nplus (nplus (nprod (fast_const 1200) hc)
    (nprod (fast_const 2) (nplus (nprod (fast_const 12) hy) (fast_const 2))))
    (rotation_budget_fast.comp hy)
  exact nprod (nplus ho (fast_const 1)) hp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Sweep
section

/-! # The physical growth map followed by the printed descending loop and the digit erasure -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCycleControl (Amps wires budget bits joint partial_norm finish_action energy_eq)
open SmallFourier SmallYoung Tableaux
open SmallLayer (Vec before src dst branched err erase erase_cost)

theorem physical_cycle {U : ℕ → Circuit (cycleWidth k p)} (h : Cores k p U)
    (x : Vec (k+1)) :
    ‖run (cycleList k p U) (clean (wires k) (budget k p) (branched x)) -
      clean _ _ (joint (prepare x))‖ ≤ err k p * ‖x‖ := by
  let z : Amps k := fun d => branch (source x d)
  have hn : ‖joint z‖ = ‖x‖ := by
    rw [← partial_norm 0,finish_action]
    change ‖joint (prepare x)‖ = _
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [energy_eq,prepare_norm,EuclideanSpace.norm_sq_eq]
  rw [← hn]
  exact (cycleList_correct h).2.1 z

def cascade {m n t : ℕ} (hy : m ≤ n) (hc : m+t ≤ n)
    (b : Circuit n) (a : Circuit (m+t)) (e : Circuit m) : Circuit n :=
  b ++ widen hc a ++ widen hy e

theorem cascade_run {m n t : ℕ} {δ ε : ℝ} {b : Circuit n} {a : Circuit (m+t)}
    (hy : m ≤ n) (hc : m+t ≤ n) (e : Circuit m)
    {x : Space n} {z y : Space m}
    (hb : ‖run b x - ReachPad hy z‖ ≤ δ)
    (ha : ‖run a (clean m t z) - clean m t y‖ ≤ ε) :
    ‖run (cascade hy hc b a e) x - ReachPad hy (run e y)‖ ≤ δ + ε := by
  have hp (v : Space m) : ReachPad hc (clean m t v) = ReachPad hy v := by
    rw [← ReachPad_add,ReachPad_comp]
  have hh : ‖run (widen hc a) (ReachPad hy z) - ReachPad hy y‖ ≤ ε := by
    rw [← hp,← hp,widen_run,← map_sub,LinearIsometry.norm_map]
    exact ha
  rw [cascade,run_append,run_append,← widen_run hy e,← map_sub,LinearIsometryEquiv.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (run (widen hc a) (ReachPad hy z)) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add hb hh

def sweep (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N) (b : Circuit N)
    (U : ℕ → Circuit (cycleWidth k p)) :=
  cascade hy hc b (cycleList k p U) (erase k)

theorem sweep_length (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N) (b : Circuit N)
    {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U) :
    (sweep hy hc b U).length ≤ b.length + k*budget k p + (1+(bits k ^ 2 + bits k)) := by
  rw [sweep,cascade,List.length_append,List.length_append,widen_length,widen_length]
  exact Nat.add_le_add (Nat.add_le_add_left (cycleList_correct hu).1 _) (erase_cost k)

theorem sweep_accuracy {δ : ℝ} (hx : before k ≤ N)
    (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N) {b : Circuit N}
    {U : ℕ → Circuit (cycleWidth k p)} (hu : Cores k p U)
    (hb : ∀ x : Vec (k+1), ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ δ * ‖x‖) :
    SmallAmplify.Accuracy (run (sweep hy hc b U)) (src hx) (dst hy)
      (SmallLayer.calls k) (δ + err k p) := by
  apply SmallLayer.success
  intro x
  rw [add_mul]
  exact cascade_run hy hc (erase k) (hb x) (physical_cycle hu x)

theorem uniform_sweep {u v w : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (hy : ∀ q, wires (u q) ≤ w q) (hc : ∀ q, cycleWidth (u q) (v q) ≤ w q)
    {B : ∀ q, Circuit (w q)} (hb : Uniform parameters w B)
    {U : ∀ q, ℕ → Circuit (cycleWidth (u q) (v q))}
    (hU : Uniform parameters (fun z => cycleWidth (u z.unpair.1) (v z.unpair.1)) (indexed U)) :
    Uniform parameters w (fun q => sweep (hy q) (hc q) (B q) (U q)) := by
  have ha := widen_uniform (uniform_cycleList hu hv hU) hw hc
  have he := widen_uniform (uniform_reindex uniform_erase hu) hw hy
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hb ha) he

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Route
section

/-! # Physical routing of all matrix units, including off-diagonal ones -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTrace HaarPair Collective Finset Tableaux WordCasimir
open HaarTail PulseCoordinate SiteWidth
open scoped Classical InnerProductSpace Matrix ComplexConjugate
attribute [local instance 9000] space_complete
variable {k l g r d : ℕ}

theorem route_unit (p : Pulse g r) (i j : Letter g r) (x : States k l g r) :
    collective k l g r p.dual p.which i j (routeBasis k l p x) =
      routeBasis k l p (p.inBasis k l i j x) := by
  have h : p.change.val * p.change.valᴴ = 1 := p.change.property.2
  have h' : Haar.bar p.change.val * (Haar.bar p.change.val)ᴴ = 1 :=
    (Haar.bar_unitary p.change).2
  unfold routeBasis Pulse.inBasis moved Haar.conjugateBlock collective
  cases hw : p.which with
  | false =>
    simp only [Bool.false_and,Haar.oriented,Bool.false_eq_true,if_false,ops]
    rw [left_move _ _ h,sum_comm]
    simp only [_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_sum,smul_smul,
      Matrix.conjTranspose_apply]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (star (p.change.val i b)) (p.change.val j a)]
  | true =>
    cases hd : p.dual with
    | false =>
      simp only [Bool.true_and,Haar.oriented,Bool.false_eq_true,if_false,if_true,ops,
        secondUnitary]
      rw [right_move _ _ h,sum_comm]
      simp only [_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_sum,smul_smul,
        Matrix.conjTranspose_apply]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (star (p.change.val i b)) (p.change.val j a)]
    | true =>
      simp only [Bool.true_and,Haar.oriented,if_true,ops,secondUnitary,Collective.dual,
        _root_.neg_apply]
      rw [right_move _ _ h']
      simp only [_root_.sum_apply,_root_.smul_apply,_root_.neg_apply,map_sum,map_smul,
        map_neg,smul_sum,smul_smul,Matrix.conjTranspose_apply,Haar.bar_eq,star_star,smul_neg,sum_neg_distrib]

def letters (r : ℕ) (a : Fin g) : Fin (2*r) ↪ Letter g r :=
  (PulseCoordinate.letter r a).trans (HaarExpand.alphabet g r).toEmbedding

theorem range_letters (a : Fin g) (i : Letter g r) :
    i ∈ Set.range (letters r a) ↔ ((HaarExpand.alphabet g r).symm i).2.1 = a := by
  constructor
  · rintro ⟨j,rfl⟩
    change ((HaarExpand.alphabet g r).symm (HaarExpand.alphabet g r (PulseCoordinate.letter r a j))).2.1 = a
    rw [Equiv.symm_apply_apply]
    rfl
  · intro hi
    obtain ⟨j,hj⟩ := not_not.mp (mt (outside_group a ((HaarExpand.alphabet g r).symm i))
      (not_not.mpr hi))
    exact ⟨j,(HaarExpand.alphabet g r).eq_symm_apply.mp hj⟩

theorem length_insert (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (hx : OutsideOnly (letters r a) s x) (z : Word s.card (2*r)) :
    groupCountWord a (insert (letters r a) s x z) = s.card := by
  have h := mask_insert (letters r a) s x hx z
  simp only [mask,range_letters] at h
  exact congrArg Finset.card h

def takeLeft (p : Pulse g r) (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (y : Word l (2*(g*r))) : States k l g r →ₗ[ℂ] (Word s.card (2*r) → ℂ) :=
  (view (letters r a) s x).comp ((first y).comp
    ((HaarPair.space k l (2*(g*r)) (g*r)).subtype.comp (routeBasis k l p).toLinearMap))

theorem takeLeft_apply (p : Pulse g r) (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (y : Word l (2*(g*r))) (v : States k l g r) (z : Word s.card (2*r)) :
    takeLeft p a s x y v z = (routeBasis k l p v).val (insert (letters r a) s x z,y) :=
  congrFun (read_first (routeBasis k l p v).val y) (insert (letters r a) s x z)

def takeRight (p : Pulse g r) (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (y : Word k (2*(g*r))) : States k l g r →ₗ[ℂ] (Word s.card (2*r) → ℂ) :=
  (view (letters r a) s x).comp ((second y).comp
    ((HaarPair.space k l (2*(g*r)) (g*r)).subtype.comp (routeBasis k l p).toLinearMap))

theorem takeRight_apply (p : Pulse g r) (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (y : Word k (2*(g*r))) (v : States k l g r) (z : Word s.card (2*r)) :
    takeRight p a s x y v z = (routeBasis k l p v).val (y,insert (letters r a) s x z) :=
  congrFun (read_second (routeBasis k l p v).val y) (insert (letters r a) s x z)

end FourierSchur.PulseCompact

end
end

-- Pulse Grid Schedule
section

/-! # The H.1 estimate with the actual rounded dimensions and Walsh pulses

The positive integer multiplying L is selected independently of the word,
the design, the data state and the reference. The physical estimate does
not require moment matching of the design.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset HaarFinalParam
set_option synthInstance.maxSize 900
set_option maxHeartbeats 1000000
variable {K D L c : ℕ} {a A : ℝ}

def bitFactor (a A : ℝ) : ℕ := ⌈max 1 (A + 4*(a+1) + 1)⌉₊

theorem bits_enough (a A : ℝ) :
    1 ≤ bitFactor a A ∧ A + 4*(a+1) + 1 ≤ bitFactor a A := by
  have hh : max 1 (A + 4*(a+1) + 1) ≤ (bitFactor a A : ℝ) := Nat.le_ceil _
  exact ⟨by exact_mod_cast (max_le_iff.mp hh).1,(max_le_iff.mp hh).2⟩

theorem schedule_change {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (A : ℝ) :
    let N := 2^(2 * precision L (bitFactor a A))
    let op := chosen r (chosen_count hg) dual
    let err := fun i => ∑ z, ‖changeDefect (k:=k) (l:=l) N (univ : Finset (Axis g r)).toList q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ Real.exp (-(A*L)) := by
  obtain ⟨hm,hs,_⟩ := chosen_regime hL ha hD hg hr
  have hc := cut_pos hL c
  let _ : NeZero g := ⟨by intro hz; rw [hz,zero_mul] at hm; omega⟩
  let _ : NeZero r := ⟨by intro hz; rw [hz,mul_zero] at hm; omega⟩
  have hd : 2 ≤ precision L (bitFactor a A) := by
    have h₁ := (bits_enough a A).1
    have h₂ := Nat.mul_le_mul h₁ (show 1 ≤ L by omega)
    unfold precision
    omega
  have he := reference_error (k:=k) (l:=l) (g:=g) (r:=r) (h:=h)
    (precision L (bitFactor a A)) hd (univ : Finset (Axis g r)).toList
    (nodup_toList _) (toList_toFinset _) ((chosen r (chosen_count hg) dual) ∘ p) t
    hk hk' (fun i _ => (chosen_allowed r (chosen_count hg) dual (p i)).phase)
    (duration_range hL c).1.le ht q q' dual dist x hx
  exact ⟨he.1,he.2.trans (loss_exponential hL hs hh (bits_enough a A).2)⟩

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Restore Slice
section

/-! # Each partial reconstruction acts on an entire real line -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

omit [CompleteSpace V] in
theorem projection_add (N : ℕ) [NeZero N] {f g : ℝ → V} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (t : ℝ) :
    Grid.projected N (fun x => f x + g x) t = Grid.projected N f t + Grid.projected N g t := by
  unfold Grid.projected Grid.reconstruct
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : t ∈ Grid.cell (Grid.spacing N) j
  · simp only [Set.indicator_of_mem hj,Grid.average,integral_add (on_cell hf _ _) (on_cell hg _ _),
      smul_add]
  · simp only [Set.indicator_of_notMem hj,add_zero]

theorem projection_coeff (N : ℕ) [NeZero N] (f : ℝ → ℂ) (x : V) (t : ℝ) :
    Grid.projected N (fun u => f u • x) t = Grid.projected N f t • x := by
  unfold Grid.projected Grid.reconstruct
  rw [sum_smul]
  apply sum_congr rfl
  intro j _
  by_cases hj : t ∈ Grid.cell (Grid.spacing N) j
  · simp only [Set.indicator_of_mem hj,Grid.average,integral_smul_const,smul_assoc]
  · simp only [Set.indicator_of_notMem hj,zero_smul]

omit [CompleteSpace V] in
def restValue (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (x : V) (n : Axis g r → ℕ) :=
  (∏ i : Off m, profile N (i.val ∈ s) (n i) (y i)) • x

omit [CompleteSpace V] in
theorem atom_slice (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (x : V) (n : Axis g r → ℕ) (t : ℝ) :
    hybrid N s (join m t y) (atom x n) =
      profile N (m ∈ s) (n m) t • restValue N s m y x n := by
  rw [hybrid_atom,prod_single m,join_self,mul_smul]
  simp only [join_off,restValue]

omit [CompleteSpace V] in
theorem rest_insert (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (x : V) (n : Axis g r → ℕ) :
    restValue N (insert m s) m y x n = restValue N s m y x n := by
  unfold restValue
  congr 1
  exact prod_congr rfl fun i _ => by simp [i.property]

omit [CompleteSpace V] in
theorem along_mem (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (y : Off m → ℝ) (v : Domain V g r) :
    MemLp (fun t => hybrid N s (join m t y) v) 2 volume := by
  induction v using core_induction with
  | hz => simp
  | ha a b ha hb => simp only [map_add];exact ha.add hb
  | hb x n =>
    simp only [atom_slice]
    exact ((ContinuousLinearMap.id ℂ ℂ).smulRight (restValue N s m y x n)).comp_memLp'
      (profile_lp N (m ∈ s) (n m))

theorem along_insert (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (hm : m ∉ s) (y : Off m → ℝ) (v : Domain V g r) (t : ℝ) :
    hybrid N (insert m s) (join m t y) v =
      Grid.projected N (fun x => hybrid N s (join m x y) v) t := by
  induction v using core_induction with
  | hz => simp [Grid.projected,Grid.reconstruct,Grid.average]
  | ha a b ha hb =>
    simp only [map_add,ha,hb,projection_add N (along_mem N s m y a) (along_mem N s m y b)]
  | hb x n =>
    simp only [atom_slice,rest_insert,profile,mem_insert_self,if_true,hm,if_false,
      projection_coeff]

theorem line_contraction (N : ℕ) [NeZero N] {f g : ℝ → V}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, ‖Grid.projected N f x - Grid.projected N g x‖^2) ≤
      ∫ x, ‖f x - g x‖^2 := by
  let A := E N V
  let B := ContinuousLinearMap.adjoint A
  let v := hf.toLp f
  let w := hg.toLp g
  have hv : ⇑(B (A v) - B (A w)) =ᵐ[volume] (Grid.projected N f - Grid.projected N g) :=
    (Lp.coeFn_sub _ _).trans ((adjoint_representative N v hf.coeFn_toLp).sub
      (adjoint_representative N w hg.coeFn_toLp))
  have hw : ⇑(v-w) =ᵐ[volume] (f-g) := (Lp.coeFn_sub _ _).trans (hf.coeFn_toLp.sub hg.coeFn_toLp)
  change Grid.energy (Grid.projected N f - Grid.projected N g) ≤ Grid.energy (f-g)
  rw [← GridFourier.energy_ae hv,← GridFourier.energy_ae hw,GridFourier.lp_energy,
    GridFourier.lp_energy,← map_sub,← map_sub]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (B.le_opNorm _).trans ?_
  have hB : ‖B‖ ≤ 1 := by unfold B; rw [LinearIsometryEquiv.norm_map];exact E_contraction N V
  exact (mul_le_of_le_one_left (norm_nonneg _) hB).trans (sample_bound N _)

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Evolution
section

/-! # Proposition 7.1. The original word-pair Hamiltonian and time scaling

The unrestricted action is on the full Hilbert space of the two words.
Its evolution preserves the simultaneous Schur-width bounds. The actual
padded evolution on the image returns this same state at every real time.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Tableaux WordCasimir SiteWidth Collective HaarPair HaarTrace PaddedPhysical Finset
open scoped Classical
variable {k l j w s : ℕ}

theorem length_of_support {v : V k j} (hv : Width w v)
    (x : Word k j) (hx : vec k j v x ≠ 0) : k ≤ j*w := by
  have hc (i : Fin j) : count x i ≤ w :=
    le_of_not_gt fun hi => hx (heavy_zero _ hv x i hi)
  have he : (univ : Finset (Fin k)).card = ∑ i, count x i :=
    card_eq_sum_card_fiberwise (f:=x) (fun _ _ => mem_univ _)
  simp only [card_univ,Fintype.card_fin] at he
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    he.trans_le (sum_le_sum (s:=univ) fun i _ => hc i)

theorem lengths (v : Space k l j w) (hv : v ≠ 0) : k ≤ j*w ∧ l ≤ j*w := by
  obtain ⟨a,b,h⟩ : ∃ a b, v.val (a,b) ≠ 0 := by
    by_contra! hn
    apply hv
    apply Subtype.ext
    ext ⟨a,b⟩
    exact hn a b
  exact ⟨length_of_support (w:=w) (v.property.1 b) a (by rwa [read_first]),
    length_of_support (w:=w) (v.property.2 a) b (by rwa [read_second])⟩

def fullEntries (k l j : ℕ) : Bool → Fin j → Fin j → Op (Joint k l j)
  | false, i, b => LinearMap.toContinuousLinearMap (left i b)
  | true, i, b => LinearMap.toContinuousLinearMap (right i b)

def fullHamiltonian (k l j : ℕ) (dual : Bool) : Op (Joint k l j) :=
  if dual then contractSum (fullEntries k l j false) (fullEntries k l j true)
  else swapSum (fullEntries k l j false) (fullEntries k l j true)

theorem full_entry (u : Bool) (i b : Fin j) (v : Space k l j w) :
    fullEntries k l j u i b v.val = (ops k l j w u i b v).val := by
  cases u <;> rfl

theorem full_action (dual : Bool) (v : Space k l j w) :
    fullHamiltonian k l j dual v.val = (interaction k l j w dual v).val := by
  cases dual <;> simp only [fullHamiltonian,interaction,Bool.false_eq_true,if_false,if_true,
    swapSum,contractSum,_root_.sum_apply,mul_apply_eq_comp,full_entry,Submodule.coe_sum]

theorem full_evolution (dual : Bool) (D x : ℝ) (v : Space k l j w) :
    QueryPrecision.evolution (fullHamiltonian k l j dual) D x v.val =
      (QueryPrecision.evolution (interaction k l j w dual) D x v).val := by
  let P := (space k l j w).subtypeL
  let c := (((-x/D:ℝ):ℂ) * Complex.I)
  have he (z : Space k l j w) : (c • fullHamiltonian k l j dual) (P z) =
      P ((c • interaction k l j w dual) z) := by
    rw [_root_.smul_apply,_root_.smul_apply,map_smul]
    exact congrArg (c • ·) (full_action dual z)
  exact exp_intertwine P _ _ he v

theorem full_width (dual : Bool) (D x : ℝ) {v : Joint k l j} (hv : v ∈ space k l j w) :
    QueryPrecision.evolution (fullHamiltonian k l j dual) D x v ∈ space k l j w := by
  rw [show v = (⟨v,hv⟩ : Space k l j w).val from rfl,full_evolution]
  exact Subtype.property _

theorem exact_evolution (h : j ≤ s) (hw : w ≤ s) (hs : 0 < s)
    (dual : Bool) (D x : ℝ) (v : Space k l j w) :
    QueryPrecision.evolution (restricted k l h dual) s (x*s/D) (pad k l (inside h) hw v) =
      pad k l (inside h) hw (QueryPrecision.evolution (interaction k l j w dual) D x v) :=
  evolution_intertwine (pad k l (inside h) hw) (interaction k l j w dual)
    (restricted k l h dual) (restricted_pad h hw dual) D s x (by exact_mod_cast hs) v

theorem original_evolution (h : j ≤ s) (hw : w ≤ s) (hs : 0 < s)
    (dual : Bool) (x : ℝ) (v : Space k l j w) :
    (QueryPrecision.evolution (restricted k l h dual) s (x*s/w)
      (pad k l (inside h) hw v)).val =
    padJoint k l (inside h) (QueryPrecision.evolution (fullHamiltonian k l j dual) w x v.val) := by
  rw [exact_evolution h hw hs,full_evolution]
  rfl

theorem evolved_setZero (h : j ≤ s) (hw : w ≤ s) (hs : 0 < s)
    (dual : Bool) (D x : ℝ) (v : Space k l j w) :
    SetZero (QueryPrecision.evolution (restricted k l h dual) s (x*s/D)
      (pad k l (inside h) hw v)) := by
  rw [exact_evolution h hw hs]
  exact pad_setZero h hw _

theorem parity_zero (h : j ≤ s) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero (parity k l s (inside h) v) := by
  intro a b hab
  apply hv
  intro he
  rw [parity_read,he,mul_zero] at hab
  contradiction

def conjugated (k l : ℕ) (h : j ≤ s) : Op (PairSpace k l s) :=
  let U := parity k l s (inside h)
  U * blockHamiltonian k l s true * U

theorem conjugated_evolution (h : j ≤ s) (D y : ℝ) (v : PairSpace k l s) :
    let U := parity k l s (inside h)
    QueryPrecision.evolution (conjugated k l h) D y v =
      U (QueryPrecision.evolution (blockHamiltonian k l s true) D y (U v)) := by
  intro U
  let c := (((-y/D:ℝ):ℂ) * Complex.I)
  have he (z : PairSpace k l s) : (c • conjugated k l h) (U z) =
      U ((c • blockHamiltonian k l s true) z) := by
    rw [_root_.smul_apply,_root_.smul_apply,map_smul]
    simp only [conjugated,mul_apply_eq_comp,U,parity_squared]
  have hx := exp_intertwine U _ _ he (U v)
  rw [show U (U v) = v from parity_squared _ _] at hx
  exact hx

theorem conjugated_setZero (h : j ≤ s) (y : ℝ) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero (QueryPrecision.evolution (conjugated k l h) s y v) := by
  rw [conjugated_evolution]
  exact parity_zero h _ ((parity_zero h _ hv).evolution _ _)

end FourierSchur.OriginalAlphabet

end
end

-- Padded Continuous
section

/-! # The continuous product formula on the padded alphabet

One common seed register suffices for the calculation. In the ideal
comparison state each new pulse word starts in the prepared vacuum.
Unitarity propagates the previous error without imposing a moment
condition on the accumulated error vector. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarLoops FockUnitary HaarDynamics HaarFinalParam GridSymbol
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {k l g r L K d : ℕ} {C a A σ : ℝ}

theorem iterate_bound {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (P : E → Prop) (f : E → E) (e : E → W) (T : Module.End ℂ W) (ε : ℝ)
    (ht : ∀ w, ‖T w‖ = ‖w‖) (hf : ∀ x, P x → P (f x))
    (he : ∀ x, P x → ‖T (e x) - e (f x)‖ ≤ ε) (x : E) (hx : P x) (n : ℕ) :
    ‖(T^n) (e x) - e (f^[n] x)‖ ≤ n*ε := by
  have hp (m : ℕ) : P (f^[m] x) := by
    induction m with
    | zero => exact hx
    | succ m ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T (e (f^[n] x))) _).trans ?_
    rw [← map_sub,ht]
    exact add_le_add ih (he _ (hp n))

variable [NeZero r]

theorem prepared_quartic (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x) :
    quarticEval (terms (invert dual y)) (gen k l D.n (chosen r hg dual))
        (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) =
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (skewBlock k l (g*r) dual y x) := by
  apply PiLp.ext
  intro z
  have he := quartic_on_prepared (k:=k) (l:=l) (g:=g) (r:=r) hg dual y D x z
  dsimp only at he
  rw [he]
  have hc : Commute (skewBlock k l (g*r) dual y) (basisChange k l dual (D.U z)) :=
    (block_move dual (D.U z)).smul_left _
  have hm (w : States k l g r) : skewBlock k l (g*r) dual y (basisChange k l dual (D.U z) w) =
      basisChange k l dual (D.U z) (skewBlock k l (g*r) dual y w) := DFunLike.congr_fun hc.eq w
  have hz : SetZero (basisChange k l dual (D.U z) (retained D x z)) := (hx.smul _).basis dual _
  rw [OpenProduct.physical,physical_schedule_vacuum hg (NeZero.ne r) dual y _ hz,hm,retained,map_smul]
  rfl

variable [NeZero g]

theorem continuous_step (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖x‖ = 1)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) :
    ‖Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual)) (schedule L dual y) σ
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (orbit dual y x (σ^4))‖ ≤
      Real.exp (-A*L) := by
  obtain ⟨hn',hp,ht,hb⟩ := terms_budget hL (invert dual y)
  let z := trajectory (k:=k) (l:=l) (g:=g) (r:=r) dual D y x
  have hd (u : ℝ) (_hu : |u| ≤ |σ|) : HasDerivAt z
      (quarticEval (terms (invert dual y)) (gen k l D.n (chosen r hg dual)) (z (u^4))) (u^4) := by
    have he := prepared_quartic (k:=k) (l:=l) (g:=g) (r:=r) hg dual y D
      (orbit dual y x (u^4)) (hx.orbit _ _ _)
    have ht := trajectory_deriv (k:=k) (l:=l) (g:=g) (r:=r) dual D y x (u^4)
    rw [← he] at ht
    exact ht
  have hm := fun (u : ℝ) (_hu : |u| ≤ |σ|) =>
    trajectory_moment (k:=k) (l:=l) (g:=g) (r:=r) hg dual D x y (u^4) u
      hL ha hl hs₀ hs hC hD hk hk' hn
  have he := (theorem_G_1_quartic (E:=Space k l g r D.n) (p:=1) (P:=1)
    (flow k l D.n (chosen r hg dual)) (by omega : 4 ≤ L) _ hn' le_rfl hp ht hb
    (degree countPower) A (4*a) σ hσ z hd hm).2.2
  dsimp only [z] at he
  rw [trajectory_zero] at he
  exact he

theorem continuous_loop
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (hψ : SetZero ψ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖ψ‖ = 1)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    let n := repetitions L A a
    let σ := PaddedTime.scale y n
    let T := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r (chosen_count hg) dual))
      (schedule L dual y) σ
    ‖(T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
      Real.exp (-A*L) := by
  intro n σ T
  have heq : g*r = 2^bits L countPower d := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hd heq (smallPower (A+1) (a+1))
  obtain ⟨hm,hs',_⟩ := chosen_regime hL ha hs hg hr
  let P := fun x : States k l g r => SetZero x ∧ ‖x‖ = 1
  let f := fun x : States k l g r => orbit dual y x (σ^4)
  let e := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
  have hT (x : Space k l g r D.n) : ‖T x‖ = ‖x‖ :=
    Duhamel.evolve_norm (E:=Space k l g r D.n) _ _ _ x
  have hf (x : States k l g r) (h : P x) : P (f x) :=
    ⟨h.1.orbit _ _ _,(orbit_norm dual y x _).trans h.2⟩
  have he' (x : States k l g r) (h : P x) :
      ‖T (e x) - e (f x)‖ ≤ Real.exp (-(A+1)*L) :=
    continuous_step (k:=k) (l:=l) (g:=g) (r:=r) (a:=a+1) (A:=A+1) (σ:=σ)
      (chosen_count hg) dual y D x h.1 hL (by linarith) hl hm hs' hC hD hk hk' h.2 (hN.2 y hy).1
  have hb := iterate_bound (E:=States k l g r) (W:=Space k l g r D.n)
    P f e T _ hT hf he' ψ ⟨hψ,hn⟩ n
  have hend : f^[n] ψ = QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ :=
    orbit_end dual y n hN.1 ψ
  rw [hend] at hb
  exact hb.trans (schedule_error hL he)

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Admissible
section

/-! Every item of the expanded list satisfies the size, width, time
and denominator restrictions for the upper layers of Lemma 6.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance Valid scale)
open RowRecursionPrice (changes)
variable {L m W d J b : ℕ} {A : ℝ} {p : Deck}

theorem batch_valid (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    {q : Site} (hq : q ∈ program L m W) (ht : timed L m A J b q)
    (a : Call) (ha : a ∈ batch L m J q) :
    Valid (q.cap m) (q.divisor m) (4*L + scale A 2 L) a := by
  have hr := (schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  cases q with
  | small => contradiction
  | leaf => contradiction
  | extend u s v =>
    obtain ⟨hv,_,hi⟩ := hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    have hs : s ≤ 2*m :=
      hi.upper.trans (Nat.mul_le_mul_left 2 (hi.site.trans (min_le_left _ _)))
    have hsize : ((s*v:ℕ):ℝ) ≤ Real.exp (3*L) := by
      rw [Nat.cast_mul,show 3*(L:ℝ) = L+L+L by ring,Real.exp_add, Real.exp_add]
      have hl : 100 ≤ (L:ℝ) := by exact_mod_cast hL
      have h2 : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
      have hx : (s:ℝ) ≤ 2*m := by exact_mod_cast hs
      exact mul_le_mul (hx.trans (mul_le_mul h2 he (by positivity) (by positivity)))
        ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
    have e : c.cap = min m (s*v) := by
      simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl
    have hn : (3+1:ℝ)*L ≤ ((4*L + scale A 2 L:ℕ):ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) (scale A 2 L)]
    have t := RowRecursionPrice.admissible hi hsize (by omega : L ≤ 4*L+scale A 2 L)
      hn c hc
    rw [e] at t
    exact ⟨e,t.1,t.2.1,le_rfl,t.2.2⟩
  | perm r v inv =>
    obtain ⟨_,_,_,_,_,_,hh⟩ := ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := hh a ha
    have e : (scale A 2 L:ℝ) ≤ ((4*L + scale A 2 L:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_left ..)
    exact ⟨h₁,h₂,h₃.trans (Real.exp_le_exp.mpr e),h₄,h₅,h₆,h₇,h₈,h₉,
      h₁₀.trans (Real.exp_le_exp.mpr e),h₁₁,h₁₂,h₁₃.trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) e _)⟩

theorem all_valid (hL : 100 ≤ L) (tree : Tree L d m W A p)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) :
    ∀ r ∈ p.requests, r.1.change.cap ≤ m ∧
    ∃ i : ℕ, i < d ∧ r.2 = tolerance (A+7*i+4) L ∧
      Valid r.1.change.cap 1 (4*L + scale (A+7*i+4) 2 L) r.1 := by
  induction tree with
  | @grow d m W A k J b ps steps children hcorrect ih =>
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · obtain ⟨q,hq,hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr'
      have hg := geometry q ((schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq)
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := batch_valid hL hw hw' hm he hq (steps q hq) a ha
      refine ⟨h₁.le.trans hg.2.1,0,by omega,by simp,?_⟩
      simp only [Nat.cast_zero,mul_zero,add_zero,h₁]
      exact ⟨h₁,h₂,h₃,hg.1.trans h₄,h₅⟩
    · obtain ⟨j,hj,hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨_,hc,hv,hw₂⟩ := (valid_children hL hw hw' hm).2.1 j hj
      obtain ⟨hn,i,hi,ht,hs⟩ := ih j hj hv (hw₂.le.trans (min_le_right _ _))
        (hc.le.trans hm) ((Nat.cast_le.mpr hc.le).trans he) r hr'
      refine ⟨hn.trans hc.le,i+1,by omega,?_,?_⟩ <;>
        rw [Nat.cast_succ,show A+7*((i:ℝ)+1)+4 = A+7+7*i+4 by ring]
      · exact ht
      · exact hs

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Tree
section

/-! Expand repeated child calls in the precise order of Deck.merge.
A processed node remains in the list before all of its descendants. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

section
variable {α : Type} [Data α] {L m W : α → ℕ}

def edges (L m W : ℕ) :=
  ((planList L m W).flatMap (Site.requests L m)).map (fun i => (i.1,min W i.1))

theorem edges_eq {L m W : ℕ} (h : usable L m W) :
    edges L m W = fourierChildren L m W := by
  simp only [edges,planList,if_pos h,fourierChildren,capacities,requestList,List.map_map,
    Function.comp_def]

theorem edges_fast (hl : Small L) (hm : Small m) (hw : Small W) :
    Fast (fun a => Rows.mk (edges (L a) (m a) (W a))) := by
  have hh := fast_id (α:=α × Site)
  have hz := (fast_flatMap (request_fast (hl.binary.comp hh.fst) (hm.binary.comp hh.fst)
    hh.snd)).comp (fast_id.pair (plan_fast hl hm hw))
  have hi := fast_id (α:=α × (ℕ × ℕ))
  exact (fast_map (hi.snd.fst.pair (least_fast (hw.binary.comp hi.fst) hi.snd.fst))).comp
    (fast_id.pair hz)

end

abbrev Job := Ix × Ix × Ix × Bool

def job (m W A : ℕ) (b : Bool) : Job := (⟨m⟩,⟨W⟩,⟨A⟩,b)
def descend (m W A : ℕ) (r : ℕ × ℕ) :=
  job (min m r.1) (min W r.2) (A+7) true

def grow (L : ℕ) (x : Job) : List Job :=
  if x.2.2.2 then
    let m := x.1.val
    let W := x.2.1.val
    let A := x.2.2.1.val
    [job m W A false] ++ (edges L m W).map (descend m W A)
  else [x]

def forest (L d m W A : ℕ) := sweep (grow L) d [job m W A true]

section
variable {α : Type} [Data α] {L m W A : α → ℕ}

theorem job_fast (hm : Small m) (hw : Small W) (ha : Small A) (b : Bool) :
    Fast (fun q => job (m q) (W q) (A q) b) :=
  Fast.pair hm (Fast.pair hw (Fast.pair ha (fast_const b)))

theorem descend_fast (hm : Small m) (hw : Small W) (ha : Small A)
    {r : α → ℕ × ℕ} (hr : Fast r) :
    Fast (fun q => descend (m q) (W q) (A q) (r q)) :=
  job_fast (SmallUniform.small_of_cap (least_fast hm.binary hr.fst) hm (fun _ => min_le_left _ _))
    (SmallUniform.small_of_cap (least_fast hw.binary hr.snd) hw (fun _ => min_le_left _ _))
    (ha.add (Small.const 7)) true

theorem grow_fast (hl : Small L) {j : α → Job} (hj : Fast j) :
    Fast (fun q => Rows.mk (grow (L q) (j q))) := by
  have hm := Small.of_fast hj.fst
  have hw := Small.of_fast hj.snd.fst
  have ha := Small.of_fast hj.snd.snd.fst
  have hx := fast_id (α:=α × (ℕ × ℕ))
  have he := (fast_map (descend_fast (hm.comp hx.fst) (hw.comp hx.fst)
    (ha.comp hx.fst) hx.snd)).comp (fast_id.pair (edges_fast hl hm hw))
  simp only [grow,apply_ite Rows.mk]
  exact hj.snd.snd.snd.branch (append_fast (single_fast (job_fast hm hw ha false)) he)
    (single_fast hj)

end

variable {L m W A d : ℕ}

theorem spread_map {α β : Type} (g : β → List β) (d : ℕ) (xs : List α) (f : α → β) :
    sweep g d (xs.map f) = xs.flatMap (fun i => sweep g d [f i]) := by
  induction xs with
  | nil => exact empty _ _
  | cons x xs ih =>
    rw [List.map_cons,show f x :: xs.map f = [f x] ++ xs.map f from rfl,
      spread,ih,List.flatMap_cons]

theorem forest_next (h : usable L m W) (d A : ℕ) :
    forest L (d+1) m W A = [job m W A false] ++
      (fourierChildren L m W).flatMap (fun i => forest L d i.1 i.2 (A+7)) := by
  have h₀ := (usable_iff ..).mp h
  have hv := (valid_children h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2).2.1
  rw [forest,first]
  change sweep (grow L) d ([job m W A false] ++ (edges L m W).map (descend m W A)) = _
  rw [edges_eq h,spread,freeze (g:=grow L) (x:=job m W A false) rfl,spread_map]
  congr 1
  apply List.flatMap_congr
  intro i hi
  obtain ⟨_,hm,_,hw⟩ := hv i hi
  have hw' : i.2 ≤ W := hw.le.trans (min_le_left _ _)
  rw [descend,min_eq_right hm.le,min_eq_right hw']
  rfl

theorem child_usable (h : usable L m W) {i : ℕ × ℕ}
    (hi : i ∈ fourierChildren L m W) : usable L i.1 i.2 ∧ i.1 < m ∧ i.2 ≤ W := by
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp h
  obtain ⟨_,he,hv,eq⟩ := (valid_children hl hw hw' hm).2.1 i hi
  exact ⟨(usable_iff ..).mpr ⟨hl,hv,eq.le.trans (min_le_right ..),he.le.trans hm⟩,he,
    eq.le.trans (min_le_left ..)⟩

def allowance (d m W A : ℕ) := 32*(m+W+A+7*d+1)

theorem job_mass (m W A d : ℕ) (b : Bool) :
    mass [job m W A b] ≤ allowance d m W A := by
  simp only [mass_single,job,size_pair,size_ix,size_bool,allowance]
  omega

theorem mass_sum (xs : List (ℕ × ℕ)) (f : ℕ × ℕ → List Job) (B : ℕ)
    (h : ∀ i ∈ xs, mass (f i) ≤ 2*i.1*B) :
    mass (xs.flatMap f) ≤ 2*(xs.map Prod.fst).sum*B := by
  induction xs with
  | nil => simp only [List.flatMap_nil,mass_nil,Nat.zero_le]
  | cons i xs ih =>
    rw [List.flatMap_cons,mass_append,List.map_cons,List.sum_cons,mul_add,add_mul]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem forest_mass (h : usable L m W) (d A : ℕ) :
    mass (forest L d m W A) ≤ 2*m*allowance d m W A := by
  induction d generalizing m W A with
  | zero =>
    have hm := (usable_iff ..).mp h
    exact (job_mass _ _ _ _ true).trans (Nat.le_mul_of_pos_left _ (by omega))
  | succ d ih =>
    rw [forest_next h,mass_append]
    have hn := (usable_iff ..).mp h
    have he := (valid_children hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).2.2.2
    rw [two_mul m,add_mul]
    refine Nat.add_le_add ((job_mass _ _ _ _ false).trans
      (Nat.le_mul_of_pos_left _ (by omega))) ?_
    refine le_trans (mass_sum _ _ (allowance (d+1) m W A) ?_) (Nat.mul_le_mul_right _ he)
    intro i hi
    obtain ⟨hz,hm,hw⟩ := child_usable h hi
    exact (ih hz _).trans (Nat.mul_le_mul_left _ (by unfold allowance; omega))

abbrev Key := Ix × Ix × Ix × Ix × Ix

def initial (m W A L : ℕ) := if usable L m W then [job m W A true] else []
abbrev line (L d m W A : ℕ) := sweep (grow L) d (initial m W A L)

theorem line_valid (h : usable L m W) (d A : ℕ) :
    line L d m W A = forest L d m W A := by rw [line,initial,if_pos h,forest]

open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat)

def runFee : Polynomial ℕ := 2*X*(32*(10*X+1))

theorem transition_bound (x : Key) (k : ℕ) (hk : k ≤ x.2.1.val) :
    mass (sweep (grow x.1.val) k
      (initial x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val x.1.val)) ≤ runFee.eval (size x) := by
  obtain ⟨l,d,m,w,a⟩ := x
  dsimp only at hk ⊢
  unfold initial
  split
  next h =>
    refine (forest_mass h k a.val).trans ?_
    simp only [runFee,size_pair,size_ix,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by unfold allowance; omega)
  next => rw [empty,mass_nil]; exact Nat.zero_le _

theorem line_machine :
    Fast (fun x : Key => Rows.mk
      (sweep (grow x.1.val) x.2.1.val (initial x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val x.1.val))) := by
  have hx := fast_id (α:=Key)
  have hl := Small.of_fast hx.fst
  have hd := Small.of_fast hx.snd.fst
  have hm := Small.of_fast hx.snd.snd.fst
  have hw := Small.of_fast hx.snd.snd.snd.fst
  have ha := Small.of_fast hx.snd.snd.snd.snd
  have hs : Fast (fun x : Key => Rows.mk
      (initial x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val x.1.val)) := by
    simp only [initial,apply_ite Rows.mk]
    exact (usable_fast hl hm.binary hw.binary).branch (single_fast (job_fast hm hw ha true))
      (fast_const (Rows.mk []))
  have hb := fast_id (α:=Key × Job)
  exact sweep_fast (d:=fun x : Key => x.2.1.val)
    (start:=fun x => initial x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val x.1.val)
    (g:=fun x => grow x.1.val) hd hs (grow_fast (hl.comp hb.fst) hb.snd) runFee transition_bound

theorem reindex_five (f : ℕ → ℕ → ℕ → ℕ → ℕ → List Job)
    (hf : Fast (fun x : Key => Rows.mk
      (f x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val)))
    {α : Type} [Data α] {L d m W A : α → ℕ}
    (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => Rows.mk (f (L q) (d q) (m q) (W q) (A q))) :=
  hf.comp (Fast.pair hl (Fast.pair hd (Fast.pair hm (Fast.pair hw ha))))

theorem line_fast {α : Type} [Data α] {L d m W A : α → ℕ}
    (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => Rows.mk (line (L q) (d q) (m q) (W q) (A q))) :=
  reindex_five line line_machine hl hd hm hw ha

end FourierSchur.RecursionNodePrint

/-! The complete recursive call table. Every row includes the promise width,
the node precision, the chronological sites with their exact shift fractions,
and the ordered list of Fourier children. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open RowHalvingPrint (Token decode)
open RowHalvingScale (tolerance)

abbrev Statement := Site × Rows Token
abbrev Record := ℕ × ℕ × ℕ × Rows Statement × Rows (ℕ × ℕ)

def statement (L m A : ℕ) (q : Site) : Statement := (q,⟨tickets L m (A+4) q⟩)
def record (L m W A : ℕ) : Record :=
  (m,W,A,⟨(planList L m W).map (statement L m A)⟩,⟨edges L m W⟩)

def emit (L : ℕ) (x : Job) := record L x.1.val x.2.1.val x.2.2.1.val
def table (L d m W A : ℕ) := (line L d m W A).map (emit L)

def read (L : ℕ) (r : Record) : List RecursionNode.Request :=
  r.2.2.2.1.vals.flatMap (fun s => s.2.vals.map (fun t =>
    (decode t,tolerance ((r.2.2.1:ℝ)+4) L)))

theorem record_fast {α : Type} [Data α] {L m W A : α → ℕ}
    (hl : Small L) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => record (L q) (m q) (W q) (A q)) := by
  have h := fast_id (α:=α × Site)
  have ht := tickets_fast (hl.comp h.fst) (hm.binary.comp h.fst)
    ((ha.add (Small.const 4)).comp h.fst) h.snd
  have hr := (fast_map (h.snd.pair ht)).comp (fast_id.pair (plan_fast hl hm hw))
  exact hm.binary.pair (hw.binary.pair (ha.binary.pair (hr.pair (edges_fast hl hm hw))))

theorem table_fast {α : Type} [Data α] {L d m W A : α → ℕ}
    (hl : Small L) (hd : Small d) (hm : Small m) (hw : Small W) (ha : Small A) :
    Fast (fun q => Rows.mk (table (L q) (d q) (m q) (W q) (A q))) := by
  have h := fast_id (α:=α × Job)
  have ht := record_fast (hl.comp h.fst) (Small.of_fast h.snd.fst)
    (Small.of_fast h.snd.snd.fst) (Small.of_fast h.snd.snd.snd.fst)
  exact (fast_map ht).comp (fast_id.pair (line_fast hl hd hm hw ha))

variable {L m W d a : ℕ}

theorem record_eq (h : usable L m W) {J b : Site → ℕ}
    (hs : ∀ q ∈ program L m W, timed L m ((a:ℝ)+4) (J q) (b q) q) :
    read L (record L m W a) = (program L m W).flatMap (fun q =>
      (batch L m (J q) q).map (fun t => (t,tolerance ((a:ℝ)+4) L))) := by
  obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp h
  have hv := (schedule (by omega : 4 ≤ L) hw hw' hm).1
  simp only [read,record,planList,if_pos h,List.flatMap_map,statement]
  apply List.flatMap_congr
  intro q hq
  have ht : timed L m ((a+4:ℕ):ℝ) (J q) (b q) q := by
    push_cast
    exact hs q hq
  simp only [← tickets_eq (hv q hq) ht,List.map_map,Function.comp_def]

theorem table_next (h : usable L m W) (d a : ℕ) :
    table L (d+1) m W a = [record L m W a] ++
      (fourierChildren L m W).flatMap (fun i => table L d i.1 i.2 (a+7)) := by
  rw [table,line_valid h,forest_next h,List.map_append,List.map_flatMap]
  refine congrArg (List.append [record L m W a]) ?_
  apply List.flatMap_congr
  intro i hi
  rw [table,line_valid (child_usable h hi).1]

theorem table_reads {A : ℝ} {p : Deck} (t : Tree L d m W A p)
    (h : usable L m W) (a : ℕ) (ha : A = (a:ℝ)) :
    (table L d m W a).flatMap (read L) = p.requests := by
  induction t generalizing a with
  | @grow d m W A k J b ps steps children hc ih =>
    subst A
    rw [table_next h,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      record_eq h steps,List.flatMap_assoc]
    unfold Deck.merge
    dsimp only
    congr 1
    apply List.flatMap_congr
    intro i hi
    exact ih i hi (child_usable h hi).1 (a+7) (by simp)

def top (t n W : ℕ) := table (2000*t) (2*t+1) n W 1

theorem top_fast {α : Type} [Data α] {t n W : α → ℕ}
    (ht : Small t) (hn : Small n) (hw : Small W) :
    Fast (fun q => Rows.mk (top (t q) (n q) (W q))) :=
  table_fast ((Small.const 2000).mul ht) (((Small.const 2).mul ht).add (Small.const 1))
    hn hw (Small.const 1)

end FourierSchur.RecursionNodePrint

/-! Binary arity and precision requests on the Definition 2.1 encoding.
The charge is linear in the capacities and the requested precision.
The last theorem identifies every request, including repeats and all shifts. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open SmallEraseTM (parameters)
open EffectiveLibraryTime (Writes charge query)
open Polynomial (X eval_X)
open GateBounds (narrow)

def index (t n W : ℕ) := Nat.pair t (Nat.pair n W)
def argT (k : ℕ) := k.unpair.1
def argN (k : ℕ) := k.unpair.2.unpair.1
def argW (k : ℕ) := k.unpair.2.unpair.2

theorem argT_fast : Fast argT := TMPair.unpair.fst
theorem argN_fast : Fast argN := TMPair.unpair.fst.comp TMPair.unpair.snd
theorem argW_fast : Fast argW := TMPair.unpair.snd.comp TMPair.unpair.snd

def volume (k : ℕ) := argT k + argN k + argW k
def time (q : ℕ × ℕ) := volume q.1 + q.2 + (parameters.encode q.1).length
def output (k : ℕ) := Rows.mk (top (argT k) (argN k) (argW k))

theorem counter {f : ℕ → ℕ} (hf : Fast f) (h : ∀ k, f k ≤ volume k) :
    Writes time (query parameters) (fun q => code (Ix.mk (f q.1))) := by
  let C := fun _ : ℕ => ([] : Model.Circuit 0)
  have hx : Writes time (query parameters) (fun q => code q.1) := by
    exact (SmallUniform.binary_k C).reindex id X (fun q => by
      simp only [id_eq,C,charge,List.length_nil,eval_X,time]
      omega)
  have hn := (TMPlaceCore.fast_unsigned.comp hf).apply (u:=fun q : ℕ × ℕ => q.1) hx
  exact EffectiveLibraryArithmetic.decode (n:=fun q : ℕ × ℕ => f q.1) hn X
    (fun q => by rw [eval_X,time]; have := h q.1; omega)

theorem binary : Writes time (query parameters) (fun q => code (output q.1)) := by
  have h := fast_id (α:=Header)
  have ht := counter argT_fast (fun k => by unfold volume; omega)
  have hn := counter argN_fast (fun k => by unfold volume; omega)
  have hw := counter argW_fast (fun k => by unfold volume; omega)
  have hk := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => Ix.mk (argT q.1))
    (g:=fun q => (Ix.mk (argN q.1),Ix.mk (argW q.1))) ht
    (EffectiveLibraryInteger.tuple hn hw)
  exact (top_fast (Small.of_fast h.fst) (Small.of_fast h.snd.fst)
    (Small.of_fast h.snd.snd)).apply
      (u:=fun q : ℕ × ℕ => asHeader (argT q.1) (argN q.1) (argW q.1)) hk

theorem time_index (t n W p : ℕ) : time (index t n W,p) =
    t+n+W+p+(parameters.encode (index t n W)).length := by
  simp only [time,index,volume,argT,argN,argW,Nat.unpair_pair]

theorem output_index (t n W : ℕ) : (output (index t n W)).vals = top t n W := by
  simp only [output,index,argT,argN,argW,Nat.unpair_pair]

theorem binary_charged {w : ℕ → ℕ} (C : ∀ k, Model.Circuit (w k))
    (h : ∀ k, volume k ≤ (C k).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (output q.1)) :=
  binary.reindex id X (fun q => by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (h q.1) _) _)

theorem recursive_output {t n W : ℕ} {ε : ℝ} (ht : 2 ≤ t)
    (hw : 1 ≤ W) (hw' : W ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hl : Real.log (2*n/ε) ≤ t) :
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      (output (index t n W)).vals.flatMap (read (2000*t)) = p.requests ∧
      (∀ G, p.supplied G → (narrow Main.data n W).both (p.fee G) ε) ∧
      ∀ G, p.supplied G → ∀ B : ℝ, 0 ≤ B →
        (∀ e ∈ p.ledger G, e.2 ≤ B*e.1) → p.fee G ≤ 2*B*n := by
  obtain ⟨hL,_,_,hm,_,_⟩ := internal_precision ht (hw.trans hw') he he' hl
  obtain ⟨p,hp,hc,hb⟩ := at_precision ht hw hw' he he' hl
  refine ⟨p,hp,?_,hc,hb⟩
  rw [output_index]
  exact table_reads hp ((usable_iff ..).mpr ⟨by omega,hw,hw',hm⟩) 1 (by norm_num)

end FourierSchur.RecursionNodePrint

end
end
end
end

-- Small Uniform Row Cost
section

/-! # Computing the common profile, table and score widths on binary inputs -/
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallCornersBits (cap)
open SmallValid (spanSize blocks)
open SmallRows
open LabelConversion (digits)
open BitCircuit (width)
open SparseLookup (Arr Table)

theorem cap_fast : Fast cap :=
  succ_fast.comp (TMPair.nat_sqrt.comp (nprod (fast_const 2) (fast_id (α:=ℕ))))

theorem blocks_fast : Fast blocks := npow (nplus index_fast (fast_const 1)) 3

theorem span_fast : Fast spanSize := by
  have h := nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1))
  exact succ_fast.comp (TMDiv.nat_div.comp (h.pair blocks_fast))

theorem scratch_fast {f : ℕ → ℕ} (h : Fast f) :
    Fast (fun k => SmallRows.scratch k (digits k) (f k)) := by
  simp only [SmallRows.scratch,SmallRows.kept,Arr,BitCircuit.width_function,Fintype.card_fin,
    SortedJoin.width_word]
  have hd := bits_small.binary
  have hm := nplus (nplus (nprod (fast_const 4) hd) (fast_const 5)) (nprod hd (fast_const 3))
  have hr := nprod (fast_const 10000000) (npow (nplus hd (fast_const 1)) 3)
  have ha := nplus (nprod (nplus span_fast h) hr)
    (nprod h (nplus (fast_const 2) (nprod hd (fast_const 3))))
  exact nplus (nprod blocks_fast (nprod h hd)) (nplus
    (nprod (fast_const 16) (nplus (fast_const 2) ha))
    (nprod (fast_const 16) (nprod h (nplus (fast_const 2) (nprod blocks_fast hm)))))

theorem row_room_fast : Fast rowRoom := by
  unfold rowRoom
  simp only [Table,Chunks,Arr,BitCircuit.width_function,Fintype.card_fin,
    BitCircuit.width_product,SortedJoin.width_word]
  have hx := fast_id (α:=ℕ)
  have hd := bits_small.binary
  have h := nprod hd (fast_const 2)
  have ht := nprod hx (nplus h (nplus (nplus h (fast_const 2))
    (nplus (nprod (fast_const 6) hd) (fast_const 2))))
  exact nplus (nprod hx (nplus hd hd)) (nplus (nprod (fast_const 16) ht)
    (nplus (nprod blocks_fast (nprod span_fast hd))
      (nplus (scratch_fast span_fast) (fast_const (16*0:ℕ)))))

theorem field_room_fast : Fast fieldRoom := by
  unfold fieldRoom
  simp only [Table,BitCircuit.width_function,Fintype.card_fin,
    BitCircuit.width_product,SortedJoin.width_word]
  have hx := fast_id (α:=ℕ)
  have hd := bits_small.binary
  have h := nplus (nplus (fast_const (2+2:ℕ)) (nplus (nprod (fast_const 4) hd) (fast_const 5)))
    (fast_const (2+2:ℕ))
  have hp := nplus h (nprod (nplus hd hd) (fast_const 3))
  have hr := nplus (nplus h (nprod hd (fast_const 3)))
    (nplus (nprod (fast_const 6) hd) (fast_const 2))
  have hs := nplus (nplus (fast_const 2) (nprod hx hr)) (nprod hx hp)
  exact nplus (nprod hx (nplus hd hd))
    (nplus (nprod (fast_const 16) hs) (scratch_fast cap_fast))

theorem diagram_room_fast : Fast diagramRoom := by
  unfold diagramRoom
  simp only [Profile,Bundle,LabelConversion.Index,Arr,BitCircuit.width_function,Fintype.card_fin,
    SortedJoin.width_word]
  have hd := bits_small.binary
  have h := nprod (fast_const 4) hd
  have hh := nprod hd (nplus h (fast_const 8))
  have hu := nplus (nplus (fast_const 2) (nplus h (fast_const 5))) (nplus hh hh)
  have hr := nprod cap_fast hu
  exact nplus (nprod (fast_id (α:=ℕ)) hd) (nplus row_room_fast
    (nplus (nprod (fast_const 4) (nprod cap_fast hd))
    (nplus field_room_fast (nprod (fast_const 16) (nplus hr hr)))))

end FourierSchur.SmallUniform

end
end
