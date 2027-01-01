import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.SparsePulses.Resources
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.Interactions.PriceChecked
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.CircuitPrimitives.SmallUniformBoost
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.PulseCircuits.Run
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.QueryCircuits.QueryScanSort

-- Digital Pulse Edge Physical
section

/-! # The real pulse on both physical words, with exact empty-group accounting -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem missingLeft (hr : 2*r ≤ b) (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (q j : ℕ) (t : ℝ) (u : Point g r) (v : States k l g r) :
    let w := if u ∈ violation hr p q j t a then routeFlag k l p 0 a v else 0
    distributionLoss hr p q j t u (dataLeft (k:=k) (l:=l) p a v) =
      dataLeft (k:=k) (l:=l) p a w := by
  intro w
  funext y s x
  unfold distributionLoss dataLeft lossPart w
  split
  · rw [takeLeft_flag p hp a s x.val x.property y]
    simp
  · rw [map_zero]

theorem missingRight (hr : 2*r ≤ b) (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (q j : ℕ) (t : ℝ) (u : Point g r) (v : States k l g r) :
    let w := if u ∈ violation hr p q j t a then routeFlag k l p 0 a v else 0
    distributionLoss hr p q j t u (dataRight (k:=k) (l:=l) p a v) =
      dataRight (k:=k) (l:=l) p a w := by
  intro w
  funext y s x
  unfold distributionLoss dataRight lossPart w
  split
  · rw [takeRight_flag p hp a s x.val x.property y]
    simp
  · rw [map_zero]

theorem rowLeft [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (v : States k l g r) :
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := BitCircuit.width (PulseCompact.Labels k l g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * δ^2 +
          4 * ‖(if u ∈ violation hr (chosen r hg dual y) q (frac κ τ) t a then
            routeFlag k l (chosen r hg dual y) 0 a v else 0)‖^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataLeft (k:=k) (l:=l) p a
  have hp : p.which = false := hy
  have he := timed_assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeLeft p a s x.val j) (takeLeft_unit p hp a s x.val x.property j)
      (takeLeft_flag p hp a s x.val x.property j b) v)
  rw [missingLeft hr p hp] at he
  rw [left_mass p a v,left_mass (k:=k) (l:=l) p a (if u ∈ violation hr p q (frac κ τ) t a then routeFlag k l p 0 a v else 0)]
  exact he

theorem rowRight [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (v : States k l g r) :
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z
    let m := BitCircuit.width (PulseCompact.Labels l k g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * δ^2 +
          4 * ‖(if u ∈ violation hr (chosen r hg dual y) q (frac κ τ) t a then
            routeFlag k l (chosen r hg dual y) 0 a v else 0)‖^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataRight (k:=k) (l:=l) p a
  have hp : p.which = true := hy
  have he := timed_assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeRight p a s x.val j) (takeRight_unit p hp a s x.val x.property j)
      (takeRight_flag p hp a s x.val x.property j b) v)
  rw [missingRight hr p hp] at he
  rw [right_mass p a v,right_mass (k:=k) (l:=l) p a (if u ∈ violation hr p q (frac κ τ) t a then routeFlag k l p 0 a v else 0)]
  exact he

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Route Place Cost
section

/-!
# Reuse of the ancillary tail for a row sequence

No circuit in this construction is charged for changing the row address.
Both execution order and multiplicity follow the supplied list.
-/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model BitCircuit RoutingRecord
open PulseRoute (bank Source Count widthN)
open PulseSparse (Requests)
open PulseCompact (beside defect gridBits allCells)
open scoped Classical
variable {k l p w m B M κ : ℕ}
variable (H S : Type) [Encoding H] [Encoding S]

theorem rowGate_length (p w κ k l B : ℕ) (t : Fin m) (h : width (S × DataRow w k m B) ≤ M)
    (U : Circuit M) : (rowGate H S p w κ k l B t h U).length = U.length :=
  placed_length _ _ _ _ _ t h U

theorem register_width (p w κ k l m B : ℕ) :
    width (Register H S p w κ k l m B) =
      (width H + 4*(2^p)*(2^w)*(2^w)*κ + m*width S) +
        (l*(p+w+1) + PulseRoute.outputWidth p w k m B) := by
  change (width H + gridBits (2^p) (2^w) κ + width (Fin m → S)) +
    (width (Source p w l) + width (PulseRoute.Layout p w k m B)) = _
  rw [PulseCompact.grid_width,width_function,Fintype.card_fin,
    PulseRoute.source_width,PulseRoute.output_width]

theorem data_width (w k m B : ℕ) :
    width (S × DataRow w k m B) = width S + (widthN (k+m) + B*(w+1)) := by
  simp only [DataRow,Count,width_product,width_function,Fintype.card_fin,SortedJoin.width_word]

def sequence (p w κ k l B : ℕ) (h : width (S × DataRow w k m B) ≤ M)
    (U : Circuit M) (ts : List (Fin m)) :=
  ts.flatMap (fun t => rowGate H S p w κ k l B t h U)

theorem sequence_length (p w κ k l B : ℕ) (h : width (S × DataRow w k m B) ≤ M)
    (U : Circuit M) (ts : List (Fin m)) :
    (sequence H S p w κ k l B h U ts).length = ts.length * U.length := by
  induction ts with
  | nil => simp [sequence]
  | cons t ts ih =>
    rw [sequence,List.flatMap_cons,List.length_append,rowGate_length]
    rw [sequence] at ih
    rw [ih,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]

theorem all_rows_length (p w κ k l B : ℕ) (h : width (S × DataRow w k m B) ≤ M)
    (U : Circuit M) :
    (sequence H S p w κ k l B h U (List.finRange m)).length = m * U.length := by
  rw [sequence_length,List.length_finRange]

theorem dense_length (p w κ k l B : ℕ) (h : width (S × DataRow w k (2^p) B) ≤ M)
    (U : Circuit M) :
    (sequence H S p w κ k l B h U (List.finRange (2^p))).length = 2^p * U.length :=
  all_rows_length H S p w κ k l B h U

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Route Place Multi
section

/-!
# Telescoping on the common register

The right side is the sum of exactly the one-row analytic errors along
the requested path of intermediate amplitude functions.
-/
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseRoutePlace
open Model BitCircuit
open PulseSparse (Requests)
open PulseCompact (beside defect gridBits)
open scoped Classical
variable {k l p w m B M κ n N : ℕ}
variable {H S : Type} [Encoding H] [Encoding S]

theorem append_error (h : n ≤ N) (c d : Circuit N) (x y z : Space n) :
    ‖defect (c ++ d) h x z‖ ≤ ‖defect c h x y‖ + ‖defect d h y z‖ := by
  have he : defect (c ++ d) h x z = run d (defect c h x y) + defect d h y z := by
    simp only [defect,run_append,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])

noncomputable def total {X : Type} (c : Fin m → X → X → ℝ) (F : X → Fin m → X) :
    List (Fin m) → X → ℝ
  | [],_ => 0
  | t :: ts,x => c t x (F x t) + total c F ts (F x t)

theorem fold_error {X : Type} (h : n ≤ N) (A : X → Space n) (C : Fin m → Circuit N)
    (F : X → Fin m → X) (ts : List (Fin m)) (x : X) :
    ‖defect (ts.flatMap C) h (A x) (A (ts.foldl F x))‖ ≤
      total (fun t x y => ‖defect (C t) h (A x) (A y)‖) F ts x := by
  induction ts generalizing x with
  | nil =>
    rw [List.foldl_nil,total]
    change ‖ReachPad h (A x) - ReachPad h (A x)‖ ≤ 0
    rw [sub_self,norm_zero]
  | cons t ts ih =>
    rw [List.foldl_cons,total,List.flatMap_cons]
    refine (append_error _ _ _ _ (A (F x t)) _).trans ?_
    exact add_le_add le_rfl (ih (F x t))

theorem fold_compare {X : Type} (h : n ≤ N) (A : X → Space n) (C : Fin m → Circuit N)
    (cost : Fin m → X → X → ℝ)
    (hcost : ∀ t x y, ‖defect (C t) h (A x) (A y)‖ = cost t x y)
    (F : X → Fin m → X) (ts : List (Fin m)) (x : X) :
    ‖defect (ts.flatMap C) h (A x) (A (ts.foldl F x))‖ ≤ total cost F ts x := by
  have hc : (fun (t : Fin m) (x y : X) => ‖defect (C t) h (A x) (A y)‖) = cost :=
    funext fun t => funext fun x => funext fun y => hcost t x y
  rw [← hc]
  exact fold_error h A C F ts x

variable {g r : ℕ} {V D R I : Type} [Encoding V] [Encoding D] [Encoding R] [Fintype I]

def charge (h : width (S × R) ≤ M) (U : Circuit M)
    (f : Cells g r κ → Fin m → S) (d : I → Payload V D R m)
    (t : Fin m) (x y : Cells g r κ → I → ℂ) :=
  let T := beside (width (Idle V D R t)) U
  let j := Nat.add_le_add_left h (width (Idle V D R t))
  ‖defect (beside (gridBits g r κ) T) (Nat.add_le_add_left j (gridBits g r κ))
    (tableGrid t f d x) (tableGrid t f d y)‖

theorem sequence_error (h : width (S × R) ≤ M) (U : Circuit M)
    (a : Cells g r κ → H) (f : Cells g r κ → Fin m → S) (d : I → Payload V D R m)
    (F : (Cells g r κ → I → ℂ) → Fin m → (Cells g r κ → I → ℂ))
    (ts : List (Fin m)) (x : Cells g r κ → I → ℂ) :
    let C := fun t => placed (Header H g r κ) S V D R t h U
    ‖defect (ts.flatMap C) (Nat.le_add_right _ _)
      (gridState a f d x) (gridState a f d (ts.foldl F x))‖ ≤
        total (charge h U f d) F ts x := by
  intro C
  exact fold_compare (Nat.le_add_right _ _) (gridState a f d) C (charge h U f d)
    (fun t x y => grid_error t h U a f d x y) F ts x

end FourierSchur.PulseRoutePlace

end
end

-- Digital Pulse Edge TM Grid Layout
section

/-! # The generated register order and the coordinate basis of the physical grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open BinaryQFT (gridTransform)
open scoped Classical
variable {n p g r m : ℕ}

def gridWires (p : ℕ) (f : Fin (n+1) ≃ Axis g r) :
    Fin ((n+1)*(p+1)) ≃ Fin (gridBits g r (p+1)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr f (Equiv.refl (Fin (p+1)))).trans (BitCircuit.loc _ _))

theorem gridWires_at (p : ℕ) (f : Fin (n+1) ≃ Axis g r)
    (j : Fin (n+1)) (i : Fin (p+1)) :
    gridWires p f (finProdFinEquiv (j,i)) = axisWires (p+1) (f j) i := by
  rw [gridWires,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem row_active (j : Fin (n+1)) (i : Fin (p+1)) :
    SmallUniform.localLayout ((n-j.val)*(p+1)) (row_fit n p j.val) (.inl i) =
      finProdFinEquiv (j.rev,i) := by
  apply Fin.ext
  rw [SmallUniform.localLayout_val]
  change (n-j.val)*(p+1)+i.val = i.val + (p+1)*j.rev.val
  rw [show j.rev.val = n-j.val by rw [Fin.val_rev]; omega]
  ac_rfl

theorem row_exact (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (j : Fin (n+1))
    (ψ : Space ((n+1)*(p+1))) :
    run (axisCircuit (p+1) (f j.rev)) (transport (gridWires p f) ψ) =
      transport (gridWires p f) (run (axisRow n p j.val) ψ) := by
  rw [axisCircuit,Control.run_place,axisRow,SmallUniform.block_run,← extend_relabel]
  rw [show centered (p+1) = gridTransform p from rfl]
  congr 1
  apply extend_eq_of_active
  intro i
  rw [BinaryQFT.layout_active,Equiv.trans_apply,row_active,gridWires_at]

theorem sequence_reverse (p : ℕ) (ms : List (Axis g r)) :
    gridSequence p ms = ms.reverse.flatMap (axisCircuit p) := by
  induction ms with
  | nil => rfl
  | cons i ms ih =>
    rw [gridSequence,ih,List.reverse_cons,List.flatMap_append,List.flatMap_singleton]

theorem flat_exact (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (l : List (Fin (n+1)))
    (ψ : Space ((n+1)*(p+1))) :
    run (l.flatMap (fun j => axisCircuit (p+1) (f j.rev))) (transport (gridWires p f) ψ) =
      transport (gridWires p f) (run (l.flatMap (fun j => axisRow n p j.val)) ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,row_exact,ih]

theorem bank_exact (p : ℕ) (f : Fin (n+1) ≃ Axis g r)
    (ψ : Space ((n+1)*(p+1))) :
    run (gridSequence (p+1) (List.ofFn f)) (transport (gridWires p f) ψ) =
      transport (gridWires p f) (run (gridBank n p) ψ) := by
  have hr : (List.finRange (n+1)).map Fin.val = List.range (n+1) := by
    apply List.ext_getElem <;> simp
  rw [sequence_reverse,List.ofFn_eq_map,← List.map_reverse,List.finRange_reverse,
    List.flatMap_map,List.flatMap_map,gridBank,← hr,List.flatMap_map]
  exact flat_exact p f _ ψ

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid Full
section

/-! # Reversible forward and inverse grid switches with an arbitrary spectator register -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open BinaryQFT (gridTransform)
open scoped Classical
variable {n p g r m : ℕ}
open Control (flat pack place split_pack place_run)
open EffectiveLibraryTime Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open TMPlaceCore (fast_unsigned)

theorem read_lift {u v : ℕ} (e : Fin u ≃ Fin v) (y : Bits m) (z : Bits v) :
    pack (flat v m) y z ∘ liftWires e m = pack (flat u m) y (z ∘ e) := by
  funext i
  obtain ⟨s,rfl⟩ := (flat u m).surjective i
  cases s with
  | inl j =>
    have h : liftWires e m (flat u m (.inl j)) = flat v m (.inl (e j)) := by
      rw [liftWires,flat,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,h,Control.pack_left,Control.pack_left]
    rfl
  | inr j =>
    have h : liftWires e m (flat u m (.inr j)) = flat v m (.inr j) := by
      rw [liftWires,flat,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,h,Control.pack_right,Control.pack_right]

theorem split_lift {u v : ℕ} (e : Fin u ≃ Fin v) (ψ : Space (u+m)) (y : Bits m) :
    split (flat v m) (transport (liftWires e m) ψ) y = transport e (split (flat u m) ψ y) := by
  apply PiLp.ext
  intro z
  rw [split_pack,transport_apply,transport_apply,split_pack,read_lift]

def gridForward (n p m : ℕ) : Circuit ((n+1)*(p+1)+m) :=
  place (flat _ _) (gridBank n p)

theorem gridForward_exact (p m : ℕ) (f : Fin (n+1) ≃ Axis g r)
    (ψ : Space ((n+1)*(p+1)+m)) :
    run (forwardCircuit (p+1) m (List.ofFn f)) (transport (liftWires (gridWires p f) m) ψ) =
      transport (liftWires (gridWires p f) m) (run (gridForward n p m) ψ) := by
  apply (split (flat _ m)).injective
  apply PiLp.ext
  intro y
  rw [forwardCircuit,place_run,split_lift,split_lift,gridForward,place_run,bank_exact]

def gridSwitch (n p m : ℕ) (q q' : Bool) : Circuit ((n+1)*(p+1)+m) :=
  if q = q' then [] else if q' then gridForward n p m else dagger (gridForward n p m)

theorem gridSwitch_exact (p m : ℕ) (f : Fin (n+1) ≃ Axis g r) (q q' : Bool)
    (ψ : Space ((n+1)*(p+1)+m)) :
    run (switchCircuit (p+1) m (List.ofFn f) q q') (transport (liftWires (gridWires p f) m) ψ) =
      transport (liftWires (gridWires p f) m) (run (gridSwitch n p m q q') ψ) := by
  unfold switchCircuit gridSwitch
  split_ifs
  · rfl
  · exact gridForward_exact _ _ _ _
  · rw [run_dagger,run_dagger]
    apply (run (forwardCircuit (p+1) m (List.ofFn f))).injective
    rw [LinearIsometryEquiv.apply_symm_apply,gridForward_exact,LinearIsometryEquiv.apply_symm_apply]

theorem gridSwitch_length (n p m : ℕ) (q q' : Bool) :
    (gridSwitch n p m q q').length ≤ (n+1)*((p+1)^2+3*(p+1)+2) := by
  unfold gridSwitch gridForward
  split_ifs
  · exact Nat.zero_le _
  · rw [Control.place_length]
    exact (gridBank_size _ _).2
  · rw [dagger_cost,Control.place_length]
    exact (gridBank_size _ _).2

theorem uniform_blank {u : ℕ → ℕ} (hu : Fast u) :
    Generation.Uniform parameters u (fun i => ([] : Circuit (u i))) := by
  have h : Poly (fun s : Tape => unsigned (u (TMParse.number s))) :=
    fast_unsigned.comp (hu.comp TMParse.number_fast)
  apply (uniform_iff _ _).mpr
  refine ⟨fun t => unsigned (u t.1),?_,fun t => ⟨[],.nil,by simp⟩⟩
  have ht := h.apply (query_bound parameters (width:=u) (fun _ => []))
  simpa only [query_eq,TMParse.number_unsigned] using ht

theorem uniform_gridSwitch {u v w : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (q q' : Bool) : Generation.Uniform parameters (fun i => (u i+1)*(v i+1)+w i)
      (fun i => gridSwitch (u i) (v i) (w i) q q') := by
  have hn := nat_add.comp (hu.pair (fast_const 1))
  have hp := nat_add.comp (hv.pair (fast_const 1))
  have h := nat_add.comp ((nat_mul.comp (hn.pair hp)).pair hw)
  have hf := uniform_flat (uniform_gridBank hu hv) w h
  by_cases he : q = q'
  · simp only [gridSwitch,if_pos he]
    exact uniform_blank h
  simp only [gridSwitch,if_neg he]
  cases q'
  · exact TMAdjoint.uniform_dagger hf
  · exact hf

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid Validity
section

/-! # Coordinate-by-coordinate semantics of the printed grid bank with a reference space -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open BinaryQFT (gridTransform)
open scoped Classical
variable {n p g r m : ℕ}
open ShearGatesDigits (toMod)

def linearBits (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (z : Axis g r → ZMod (2^(p+1))) :
    Bits ((n+1)*(p+1)) :=
  fun i => BitCircuit.code ((toMod (p+1)).symm (z (f (finProdFinEquiv.symm i).1)))
    (finProdFinEquiv.symm i).2

theorem linearBits_read (p : ℕ) (f : Fin (n+1) ≃ Axis g r)
    (z : Axis g r → ZMod (2^(p+1))) :
    gridCode z ∘ gridWires p f = linearBits p f z := by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [Function.comp_apply,gridWires_at,linearBits,Equiv.symm_apply_apply]
  exact PulseGrid.grid_at z (f j) k

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def orderedGrid (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m) :
    SamplesOn (Axis g r) (2^(p+1)) V →ₗᵢ[ℂ] Space ((n+1)*(p+1)+m) :=
  (transport (liftWires (gridWires p f) m)).symm.toLinearIsometry.comp (onGrid g r (p+1) J)

theorem ordered_transport (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m)
    (u : SamplesOn (Axis g r) (2^(p+1)) V) :
    transport (liftWires (gridWires p f) m) (orderedGrid p f J u) = onGrid g r (p+1) J u :=
  (transport (liftWires (gridWires p f) m)).apply_symm_apply _

theorem orderedGrid_at (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m)
    (u : SamplesOn (Axis g r) (2^(p+1)) V) (z : Axis g r → ZMod (2^(p+1))) (y : Bits m) :
    orderedGrid p f J u (Control.pack (Control.flat _ m) y (linearBits p f z)) = J (u z) y := by
  have h := cells_at (fun z => J (u z)) z y
  have h' : transport (liftWires (gridWires p f) m) (orderedGrid p f J u)
      (Control.pack (Control.flat _ m) y (gridCode z)) = J (u z) y := by
    rw [ordered_transport]
    exact h
  rw [transport_apply,read_lift,linearBits_read] at h'
  exact h'

theorem orderedGrid_action (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m)
    (q q' : Bool) (u : SamplesOn (Axis g r) (2^(p+1)) V) :
    run (gridSwitch n p m q q') (orderedGrid p f J u) =
      orderedGrid p f J (switch (gridDFTList (2^(p+1)) V (List.ofFn f)) q q' u) := by
  apply (transport (liftWires (gridWires p f) m)).injective
  rw [← gridSwitch_exact]
  rw [ordered_transport,ordered_transport]
  exact switch_exact (Nat.succ_pos _) _ J q q' u

theorem list_order {X : Type} [Fintype X] (l : List X) (hl : l.Nodup)
    (hc : l.length = Fintype.card X) {d : ℕ} (hd : l.length = d) :
    ∃ f : Fin d ≃ X, List.ofFn f = l := by
  subst d
  have hb : Function.Bijective l.get := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
    exact ⟨List.nodup_iff_injective_get.mp hl,hc⟩
  exact ⟨Equiv.ofBijective l.get hb,List.ofFn_get l⟩

theorem full_order (hg : 0 < g) (hr : 0 < r) :
    ∃ f : Fin (4*g*r*r-1+1) ≃ Axis g r, List.ofFn f = (Finset.univ : Finset (Axis g r)).toList := by
  refine list_order (Finset.univ : Finset (Axis g r)).toList (Finset.nodup_toList _) (by simp) ?_
  have h : 0 < 4*g*r*r := by positivity
  rw [Nat.sub_add_cancel h,Finset.length_toList,Finset.card_univ]
  simp only [Axis,HaarLoops.Mode,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Sparse Sample Idle
section

/-!
# A guarded block on an absent address is the identity on that word amplitude

The statement concerns the actual infinite evolution and every cell
average. It does not rely on any digital circuit being exact.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open RoutingRecord
open scoped Classical InnerProductSpace

open MeasureTheory hiding average
open HaarPulse HaarPulse.Pulse HaarLoops HaarTail HaarDynamics PulseCoordinate FockUnitary
open PulseCompact (routedLeft_ae routedRight_ae takeLeft_apply takeRight_apply)
open PulseRoute (Source mask packed packed_mem packed_insert)
open PulseSlot (wavesLeft wavesRight)
open PulseGrid (average)
open scoped Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {p k l w g r n : ℕ}

theorem tensor_empty (op : Pulse g r) (a : Fin g) (u : ℝ) (x : Point g r)
    (hn : n = 0) : PulseCompact.tensor n op a u x = 1 := by
  subst n
  ext i j
  have e : i = j := Subsingleton.elim _ _
  subst j
  simp [PulseCompact.tensor,HighestWeight.powerMatrix,Branching.tensorPower]

theorem unused_empty (a : Word p) (x : Source p w k) (ha : ∀ j, mask x j ≠ a) :
    (packed a x).1.card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext j
  simp [packed_mem,ha j]

theorem projected {M E : Type} [Fintype M]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (F : E →ₗ[ℂ] ℂ) (v w : PulseGrid.Field M E)
    (he : ∀ᵐ u ∂volume, F (v u) = F (w u)) {N : ℕ} [NeZero N] (z : M → ZMod N) :
    F (average v z) = F (average w z) := by
  let A : E →L[ℂ] ℂ := ⟨F,F.continuous_of_finiteDimensional⟩
  change A (average v z) = A (average w z)
  rw [PulseAverage.avg_map,PulseAverage.avg_map]
  exact PulseGrid.avg_ae he z

theorem route_left (a : Word p) (op : Pulse (2^p) (2^w)) (ho : op.which = false)
    (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w)) (i : PairWords k l (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    let T := basisMap k l (2^p) (2^w) op.momentum
    ∀ᵐ x ∂volume, (routeBasis k l op (T (guardedBlock k l op b u a v) x)).val i =
      (routeBasis k l op (T v x)).val i := by
  intro T
  have hn := unused_empty a i.1 ha
  filter_upwards [routedLeft_ae op ho a (packed a i.1).1 (packed a i.1).2.1.val
    (packed a i.1).2.1.property i.2 b u v] with x hx
  rw [tensor_empty _ _ _ _ hn,Matrix.one_mulVec,ite_self] at hx
  have hh := congrFun hx (packed a i.1).2.2
  simpa only [takeLeft_apply,packed_insert,Prod.mk.eta] using hh

theorem route_right (a : Word p) (op : Pulse (2^p) (2^w)) (ho : op.which = true)
    (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w)) (i : PairWords l k (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    let T := basisMap k l (2^p) (2^w) op.momentum
    ∀ᵐ x ∂volume, (routeBasis k l op (T (guardedBlock k l op b u a v) x)).val i.swap =
      (routeBasis k l op (T v x)).val i.swap := by
  intro T
  have hn := unused_empty a i.1 ha
  filter_upwards [routedRight_ae op ho a (packed a i.1).1 (packed a i.1).2.1.val
    (packed a i.1).2.1.property i.2 b u v] with x hx
  rw [tensor_empty _ _ _ _ hn,Matrix.one_mulVec,ite_self] at hx
  have hh := congrFun hx (packed a i.1).2.2
  simpa only [takeRight_apply,packed_insert,Prod.swap] using hh

def readWord (op : Pulse g r) (i : PairWords k l g r) : States k l g r →ₗ[ℂ] ℂ :=
  ((PiLp.proj 2 (𝕜:=ℂ) (fun _ : PairWords k l g r => ℂ) i).toLinearMap.comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtype).comp (routeBasis k l op).toLinearMap

theorem wavesLeft_idle (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (a : Word p) (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (i : PairWords k l (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    wavesLeft (w:=w) κ hg dual y (guardedBlock k l (chosen (2^w) hg dual y) b u a v) z i =
      wavesLeft (w:=w) κ hg dual y v z i := by
  let op := chosen (2^w) hg dual y
  let T := basisMap k l (2^p) (2^w) op.momentum
  exact projected (readWord op i) (T (guardedBlock k l op b u a v)) (T v)
    (route_left a op hy b u v i ha) z

theorem wavesRight_idle (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (a : Word p) (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (i : PairWords l k (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    wavesRight (w:=w) κ hg dual y (guardedBlock k l (chosen (2^w) hg dual y) b u a v) z i =
      wavesRight (w:=w) κ hg dual y v z i := by
  let op := chosen (2^w) hg dual y
  let T := basisMap k l (2^p) (2^w) op.momentum
  exact projected (readWord op i.swap) (T (guardedBlock k l op b u a v)) (T v)
    (route_right a op hy b u v i ha) z

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Wave
section

/-! Read the emitted bits in the same physical register on every grid cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem wavesLeft_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid q t b a dual y (clockWord τ sample)
      (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth k l p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      PulseCompact.Program.costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by
  intro op f n j
  exact table_grid_error hk q hq t ht hr hb h U e V hf dual y (clockWord τ sample)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

theorem wavesRight_error (hk : l ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid q t b a dual y (clockWord τ sample)
      (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth l k p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      PulseCompact.Program.costRight (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by
  intro op f n j
  exact table_grid_error hk q hq t ht hr hb h U e V hf dual y (clockWord τ sample)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Play Step
section

/-! Physical dense table steps with distinct encoded and target times. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem stepLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y sample
    ‖defect (put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by
  intro op f
  have E : PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v =
      PulseCompact.Program.costLeft (k:=k) (l:=l) hr hb h U hg j dual y hk sample u v := by
    unfold PulseCompact.Program.groupCost
    exact if_neg (by simp [hy])
  have A := (place_error (k:=k) (l:=l) (w:=w) (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ sample) (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (wavesLeft_error (k:=k) (l:=l) (w:=w) (a:=j) hk (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y sample u v)
  exact A.trans E.symm

theorem stepRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y sample
    ‖defect (put (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by
  intro op f
  have E : PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v =
      PulseCompact.Program.costRight (k:=k) (l:=l) hr hb h U hg j dual y hl sample u v := by
    unfold PulseCompact.Program.groupCost
    exact if_pos hy
  have A := (place_error (k:=l) (l:=k) (w:=w) (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ sample) (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (wavesRight_error (k:=k) (l:=l) (w:=w) (a:=j) hl (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y sample u v)
  exact A.trans E.symm

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Grid Chain Round
section

/-! # Complete fixed-time trajectory with the same grid and seed at both ends -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

variable {W : ℕ → Fin g → ℕ}

def roundsGate (κ k l L : ℕ) (A a : ℝ) {b u : ℕ} (hg : g = 2^b) (hr : r = 2^u)
    (d dual : Bool) (y : ℝ) (U : ∀ s j, Circuit (W s j)) :=
  repetition (scheduledCircuit κ k l L hg hr d dual y U) (repetitions L (A+1) a)

theorem rounds_reference [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (d dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hD₁ : 1 ≤ D) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D)
    (hA : 0 < A) (he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L)
    (hs : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (U : ∀ s j, Circuit (W s j)) {P : ℝ}
    (hc : ∀ s < (schedule L dual y).length, ∀ j, ((U s j).length:ℝ) ≤ P)
    (hW : ∀ s < (schedule L dual y).length, ∀ j,
      basisWidth (wordBits a ((A+1)+1) L) k l g r ≤ W s j)
    (hU : ∀ w : I → States k l g r, (∀ i, SetZero (w i)) → HasSum (fun i => ‖w i‖^2) 1 →
      LayerEstimates (wordBits a ((A+1)+1) L) k l L (chosen_count hg) dual dist y
        (PaddedTime.scale y (repetitions L (A+1) a)) w U hW
        (Real.exp (-(quality ((A+1)+1) a countPower*L)))) :
    let κ := wordBits a ((A+1)+1) L
    let m := (schedule L dual y).length
    let Q := roundsGate κ k l L A a (b:=bits L countPower D - Moments.groupBits K (bits L countPower D))
      (u:=Moments.groupBits K (bits L countPower D)) hg hr d dual y U
    let Y := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y
    let e := fun i => ∑ z, ‖defect Q (trackPad κ k l g r m W)
      (samplePrepared κ k l g r d dual dist (x i) z)
      (samplePrepared κ k l g r d dual dist (Y (x i)) z)‖^2
    Summable e ∧ √(∑' i, e i) ≤ Real.exp (-A*L) := by
  intro κ m Q Y e
  let n := repetitions L (A+1) a
  let u := PaddedTime.scale y n
  let B := scheduledCircuit κ k l L (b:=bits L countPower D - Moments.groupBits K (bits L countPower D))
    (u:=Moments.groupBits K (bits L countPower D)) hg hr d dual y U
  have hgr : g*r = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hu : |u| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  have h₁ (w : I → States k l g r) (hw : ∀ i, SetZero (w i)) (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect B (trackPad κ k l g r m W)
        (samplePrepared κ k l g r d dual dist (w i) z)
        (samplePrepared κ k l g r d dual dist (orbit dual y (w i) (u^4)) z))
        (2*Real.exp (-((A+1)+1)*L)) := by
    have h₀ := word_once (k:=k) (l:=l) (A:=(A+1)+1) hg hr d dual dist w hw hn'
      hL ha hl hD hC hd hk hk' y u hu (by linarith) he U hc hW (hU w hw hn')
    exact h₀
  have h₂ := seeded_repeat (k:=k) (l:=l) (g:=g) (r:=r) κ d dual dist B
    (trackPad κ k l g r m W) y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hs)⟩

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Fee
section

/-! # The physical load and sort are charged once in each direction, independently of group count -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open scoped Classical
variable {k l p w b κ τ N : ℕ}

theorem before_width (k l p w κ τ : ℕ) : width (Before k l p w κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + (k*(p+w+1)+l*(p+w+1)) := by
  change width (Header τ) + gridBits (2^p) (2^w) κ +
    (width (Source p w k) + width (Source p w l)) = _
  rw [source_width,source_width]

theorem after_width (k l p w b κ τ : ℕ) : width (After k l p w b κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + 2^p*width (Signals (2^w) κ τ) +
      (l*(p+w+1)+outputWidth p w k (2^p) (b^2)) := by
  change width (Header τ) + gridBits (2^p) (2^w) κ + width (Word p → Signals (2^w) κ τ) +
    (width (Source p w l) + width (PulseRoute.Layout p w k (2^p) (b^2))) = _
  rw [source_width,output_width,width_function,Fintype.card_fin]

theorem raw_width (k l p w κ : ℕ) : width (Tape p w κ × Words k l p w) =
    gridBits (2^p) (2^w) κ + (k*(p+w+1)+l*(p+w+1)) := by
  change width (Tape p w κ × Source p w k × Source p w l) = _
  rw [width_product,width_product,source_width,source_width]

theorem load_price (hm : 0 < b) (hn : k+2^p*b^2 ≤ N) (hl : l ≤ N) (κ τ : ℕ) :
    loadCost (Words k l p w) k l p w b κ τ ≤
      600030*PulseRoute.mass p w N + 12*gridBits (2^p) (2^w) κ +
      9*width (Header τ) + 3*(2^p*width (Signals (2^w) κ τ)) + 384 := by
  have hP := price_bound p w k (by positivity : 0 < 2^p) (by positivity) hn
  have hN : 0 < N := (show 0 < k+2^p*b^2 by positivity).trans_le hn
  have ht : p+w+1 ≤ 1*span p w N := by unfold span; omega
  have hx := mass_bound hN (show k ≤ N by omega) ht
  have hy := mass_bound hN hl ht
  unfold loadCost arrangeCost
  rw [raw_width,before_width,after_width]
  unfold PulseRoute.price inputWidth at hP
  omega

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Only Trace
section

/-! # The single chronological word produced by G.1 suffices for all repetitions -/
set_option autoImplicit false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid.Scheduled
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe w
variable {N price : ℕ}

theorem finite_trajectory
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD₁ : 1 ≤ D) (dual d : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D)
    (hs : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (hf : let m := (schedule L dual y).length
          let t := traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))
          m ≤ cap L countPower → (∀ i < m, |t i| ≤ duration L countPower) →
          finiteWordInput.{w} hg hr k l a ((A+1)+1) C m price dual d (traceLabels L dual y) t) :
    finiteTrajectory.{w} hg hr k l a A C price dual d y := by
  letI : NeZero g := ⟨by rw [hg,Moments.groupCount]; positivity⟩
  letI : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  let n := repetitions L (A+1) a
  let u := PaddedTime.scale y n
  let κ := wordBits a ((A+1)+1) L
  let m := (schedule L dual y).length
  have hgr : g*r = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hu : |u| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  have ht : ∀ i < m, |traceTimes L dual y u i| ≤ duration L countPower :=
    fun i _ => traceTimes_bound hL hu dual y i
  obtain ⟨M,e,V,hV,hv⟩ := hf (schedule_budget hL dual y).1 ht
  refine ⟨M,e,repetition V n,repeat_charge hL A a dual y V hV,?_⟩
  intro I dist x hd hk hk' hx hn Y
  let op := chosen r (chosen_count hg) dual
  have h₁ (w : I → States k l g r) (hw : ∀ i, SetZero (w i)) (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect V e
        (samplePrepared κ k l g r d dual dist (w i) z)
        (samplePrepared κ k l g r d dual dist (orbit dual y (w i) (u^4)) z))
        (2*Real.exp (-((A+1)+1)*L)) := by
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (w i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) m
    have h₀ := hv dist w hd hk hk' hn'
    have h₂ := orbit_reference (k:=k) (l:=l) (A:=(A+1)+1) κ d hg hr dual dist w hw hn' hL ha hl
      hD hC hd hk hk' y u hu
    rw [two_mul (Real.exp (-((A+1)+1)*L))]
    exact defect_trans (I:=I) (n:=dist.n) V e
      (fun i z => samplePrepared κ k l g r d dual dist (w i) z)
      (fun i z => initialGrid κ k l g r d (v i z))
      (fun i z => samplePrepared κ k l g r d dual dist (orbit dual y (w i) (u^4)) z)
      h₀ h₂
  have h₂ := seeded_repeat (k:=k) (l:=l) (g:=g) (r:=r) κ d dual dist V e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hs)⟩

end FourierSchur.PulseGrid.Scheduled

end
end

-- Pulse Slot General
section

/-! Single-vector consequences of the coherent circuit estimates. The
input need not be a Fock trajectory or be generated from any design. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact
open scoped Classical Real
variable {n M P s : ℕ} {α X : Type}

theorem executes.pointwise {f : X → Space n} {R : X → X} {D : α → List α → X → ℝ}
    (h : executes.{0} f R D s P) (budget : X → ℝ)
    (hb : ∀ x, 0 ≤ budget x) (he : ∀ a as x, (D a as x)^2 ≤ (budget x)^2) :
    ∃ M, ∃ e : n ≤ M, ∃ V : Circuit M, V.length ≤ P ∧
      ∀ x, ‖defect V e (f x) (f (R x))‖ ≤ s * budget x := by
  obtain ⟨M,e,V,hV,H⟩ := h
  refine ⟨M,e,V,hV,?_⟩
  intro x
  have h₁ (a : α) (as : List α) :
      let E := fun _ : Unit => ∑ _z : Fin 1, (D a as x)^2
      Summable E ∧ √(∑' i, E i) ≤ budget x := by
    intro E
    refine ⟨(hasSum_fintype _).summable,?_⟩
    simp only [E,tsum_fintype,Fintype.sum_unique]
    exact (Real.sqrt_le_iff.mpr ⟨hb x,he a as x⟩)
  have h₂ := (H (fun _ : Unit => fun _ : Fin 1 => x) (budget x) h₁).2
  simpa only [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] using h₂

theorem wrap_exact (e : n ≤ M) (B : Circuit n) (V : Circuit M) (x y : Space n) :
    ‖defect (wrap e B V) e x y‖ = ‖defect V e (run B x) (run B y)‖ := by
  rw [wrap,defect,run_append,run_append,extend_action,run_dagger,
    ← (run (extendCircuit e B)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    extend_action]
  rfl

theorem defect_shift (e : n ≤ M) (V : Circuit M) (x y z : Space n) :
    ‖defect V e x z‖ ≤ ‖defect V e x y‖ + ‖y-z‖ := by
  unfold defect
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad e y) _).trans_eq
    (by rw [← map_sub,LinearIsometry.norm_map])

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Counting
section

/-! # Exact row multiplicity in the physical table -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open scoped Classical
variable {K k l p w b κ τ N : ℕ}

theorem dense_calls (K k l p w b κ τ n : ℕ) :
    densePrice K k l p w b κ τ n = densePrice K k l p w b κ τ 0 + 2^p*n := by
  unfold densePrice
  simp only [Nat.add_zero,Nat.mul_add,add_assoc]

theorem bundle_calls (K k l p w b κ τ n : ℕ) :
    bundlePrice K k l p w b κ τ n = bundlePrice K k l p w b κ τ 0 + 2^p*n := by
  unfold bundlePrice
  rw [dense_calls K k l p w b κ τ n,dense_calls K l k p w b κ τ n]
  omega

def sorting (p w N κ τ : ℕ) :=
  600030*PulseRoute.mass p w N + 12*gridBits (2^p) (2^w) κ +
  9*width (Header τ) + 3*(2^p*width (Signals (2^w) κ τ)) + 384

def rowPrice (K k p w b κ τ : ℕ) :=
  fullPrice K (2^widthN (k+2^p)) (2^(w+1)) (2^w) b κ τ

theorem dense_charge (hm : 0 < b) (hn : k+2^p*b^2 ≤ N) (hl : l ≤ N) (K w κ τ : ℕ) :
    densePrice K k l p w b κ τ 0 ≤ 2*sorting p w N κ τ + 2^p*rowPrice K k p w b κ τ :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (load_price (w:=w) hm hn hl κ τ)) _

theorem bundle_charge (hm : 0 < b) (hk : k ≤ K) (hl : l ≤ K) (p w κ τ n : ℕ) :
    bundlePrice K k l p w b κ τ n ≤
      2*sorting p w (K+2^p*b^2) κ τ +
        2^p*(max (rowPrice K k p w b κ τ) (rowPrice K l p w b κ τ) + n) := by
  rw [bundle_calls,Nat.mul_add,← add_assoc]
  apply Nat.add_le_add_right
  apply max_le
  · exact (dense_charge (p:=p) hm (Nat.add_le_add_right hk _) (hl.trans (Nat.le_add_right _ _)) K w κ τ).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_left _ _)) _)
  · exact (dense_charge (p:=p) hm (Nat.add_le_add_right hl _) (hk.trans (Nat.le_add_right _ _)) K w κ τ).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_right _ _)) _)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Budget
section

/-! A table bound for arbitrary states, without a design, moment estimate
or prescribed preparation history. The spatial guard and the matrix
norm tail are quantified independently. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

def groupBudget (k l : ℕ) (op : Pulse g r) (b q τ : ℕ) (δ : ℝ) (v : W k l g r) :=
  ‖v‖ * penalty b q τ δ + 2 * ‖failed k l op (q/2) v‖

theorem budget_sq [NeZero r] (hg : ∃ e : ℕ, g = 2^e)
    (hk : k ≤ K) (hl : l ≤ K) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : works hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (a : Fin g) (as : List (Fin g)) (v : W k l g r) :
    let op := chosen r hg dual y
    let T := guardedBlock k l op b t
    (groupCost hr hb hw U hg a dual y hk hl t (groupProduct T as v))^2 ≤
      (groupBudget k l op b q τ δ v)^2 := by
  intro op T
  refine (groupCost_bound (k:=k) (l:=l) hu hg a dual y hk hl ht (groupProduct T as v)).trans ?_
  rw [LinearIsometryEquiv.norm_map,prefix_failure (k:=k) (l:=l) op b t _ as v]
  have he (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      x^2*y^2 + 4*z^2 ≤ (x*y+2*z)^2 := by nlinarith [mul_nonneg (mul_nonneg hx hy) hz]
  exact he _ _ _ (norm_nonneg _) (penalty_nonneg b q τ hδ) (norm_nonneg (failed k l op (q/2) v))

theorem groupBudget_nonneg (op : Pulse g r) (b q τ : ℕ) (hδ : 0 ≤ δ) (v : W k l g r) :
    0 ≤ groupBudget k l op b q τ δ v :=
  add_nonneg (mul_nonneg (norm_nonneg v) (penalty_nonneg b q τ hδ))
    (mul_nonneg (by norm_num) (norm_nonneg (failed k l op (q/2) v)))

end FourierSchur.PulseSlot

end
end

-- Pulse Slot General Step
section

/-! On the grid in the requested coordinates, the Walsh change of
the letters and its inverse are exact on every input vector. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

def letterStep (k l κ : ℕ) (hg : g = 2^p) (hr : r = 2^w) (y : PulseChoice) :=
  beside (gridBits g r κ) (routeCircuit k l hg hr y)

def letterCharge (k l p : ℕ) (y : PulseChoice) :=
  (if y.1 then l else k) * (if y.2.1 then p else 1)

theorem letterStep_charge (k l κ : ℕ) (hg : g = 2^p) (hr : r = 2^w) (y : PulseChoice) :
    (letterStep k l κ hg hr y).length = letterCharge k l p y := by
  rw [letterStep,beside_length,route_length,letterCharge]

theorem letterStep_exact (κ : ℕ) (hg : g = 2^p) (hr : r = 2^w)
    (dual : Bool) (y : PulseChoice) (v : W k l g r) :
    run (letterStep k l κ hg hr y) (initialGrid κ k l g r y.2.2.1 v) =
      inBasisCells κ k l (chosen r ⟨p,hg⟩ dual y) v :=
  run_changed κ hg hr dual y false (encodeBasis (2^κ) k l g r y.2.2.1 v)

theorem grid_step (hg : g = 2^p) (hr : r = 2^w) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (b : ℕ) (e : basisWidth κ k l g r ≤ M) (V : Circuit M)
    (v : W k l g r) :
    let op := chosen r ⟨p,hg⟩ dual y
    let B := letterStep k l κ hg hr y
    let f := initialGrid κ k l g r y.2.2.1
    let u := inBasisCells κ k l op
    ‖defect (wrap e B V) e (f v) (f ((op.groupH k l).U t v))‖ ≤
      ‖defect V e (u v) (u (groupedPulse k l op b t v))‖ +
      2 * ‖overflow k l op b v‖ := by
  intro op B f u
  rw [wrap_exact,letterStep_exact κ hg hr dual y,letterStep_exact κ hg hr dual y]
  refine (defect_shift e V _ (u (groupedPulse k l op b t v)) _).trans
    (add_le_add le_rfl ?_)
  exact (cells_contract (k:=k) (l:=l) κ op _ _).trans (groupedPulse_error op b t v)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Order
section

/-! Physical row order may differ from the order of the analytic product.
The error allowance is needed at intermediate prefixes, in either order. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.PulseSlot
open Model HaarTail PulseCompact
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {m n N : ℕ} {I : Type}
theorem product_order (T : I → E ≃ₗᵢ[ℂ] E) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    {l r : List I} (he : l.Perm r) (x : E) :
    groupProduct T l x = groupProduct T r x := by
  induction he with
  | nil => rfl
  | cons a h ih =>
    change T a _ = T a _
    exact congrArg (T a) ih
  | swap a b l => exact hc b a (groupProduct T l x)
  | trans _ _ ih hk => exact ih.trans hk

theorem sweep_error (h : n ≤ N) (A : E → Space n) (C : I → Circuit N)
    (T : I → E ≃ₗᵢ[ℂ] E) (x : E) (δ : ℝ)
    (he : ∀ i (l : List I), let u := groupProduct T l x
      ‖defect (C i) h (A u) (A (T i u))‖ ≤ δ) (l r : List I) :
    ‖defect (l.flatMap C) h (A (groupProduct T r x)) (A (groupProduct T (l.reverse ++ r) x))‖ ≤
      (l.length:ℝ)*δ := by
  induction l generalizing r with
  | nil =>
    simp only [List.flatMap_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.cast_zero,zero_mul]
    change ‖ReachPad h _ - ReachPad h _‖ ≤ 0
    rw [sub_self,norm_zero]
  | cons i l ih =>
    rw [List.flatMap_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (PulseRoutePlace.append_error h _ _ _ (A (groupProduct T (i::r) x)) _).trans
      (add_le_add (he i r) (ih (i::r)))

theorem sweep_all (h : n ≤ N) (A : E → Space n) (C : Fin m → Circuit N)
    (T : Fin m → E ≃ₗᵢ[ℂ] E) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (x : E) (δ : ℝ) (he : ∀ i (l : List (Fin m)), let u := groupProduct T l x
      ‖defect (C i) h (A u) (A (T i u))‖ ≤ δ) :
    ‖defect ((List.finRange m).flatMap C) h (A x) (A (groupProduct T Finset.univ.toList x))‖ ≤
      (m:ℝ)*δ := by
  have hp : (List.finRange m).reverse.Perm Finset.univ.toList := by
    apply (List.reverse_perm (List.finRange m)).trans
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange m) (Finset.nodup_toList _)).mpr
    simp
  have H := sweep_error h A C T x δ he (List.finRange m) []
  rw [List.append_nil,List.length_finRange,product_order T hc hp] at H
  exact H

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Unrestricted
section

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

theorem unrestricted (hg : g = 2^p) (hrg : r = 2^w) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : works hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := inBasisCells κ k l op
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ bundlePrice K k l p w b κ τ U.length ∧
        ∀ v : W k l g r, ‖defect V e (f v) (f (groupedPulse k l op b t v))‖ ≤
          g * groupBudget k l op b q τ δ v := by
  intro op f
  letI : NeZero r := ⟨by rw [hrg]; positivity⟩
  have hg' : ∃ i : ℕ, g = 2^i := ⟨p,hg⟩
  let T := guardedBlock k l op b t
  let D := fun j as v => groupCost hr hb hw U hg' j dual y hk hl t (groupProduct T as v)
  have H : executes.{0} f (fun v => groupedPulse k l op b t v) D g
      (bundlePrice K k l p w b κ τ U.length) := by
    subst g r
    exact dense_run.{0} (w:=w) (p:=p) hk hl hr hb hw U hg' dual y t
  exact executes.pointwise H (groupBudget k l op b q τ δ)
    (groupBudget_nonneg op b q τ hδ)
    (budget_sq hg' hk hl hr hb hw U hu dual y ht hδ)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Raw Run
section

/-! For an arbitrary oscillator state, the gate list and its inverse
letter change act in the physical binary word encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

def stepBudget (k l : ℕ) (op : Pulse g r) (b q τ : ℕ) (δ : ℝ) (v : W k l g r) :=
  g * groupBudget k l op b q τ δ v + 2 * ‖overflow k l op b v‖

theorem raw_run (hg : g = 2^p) (hr : r = 2^w)
    (hk : k ≤ K) (hl : l ≤ K) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : works hrb hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := initialGrid κ k l g r y.2.2.1
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*letterCharge k l p y + bundlePrice K k l p w b κ τ U.length ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          stepBudget k l op b q τ δ v := by
  intro op f
  obtain ⟨M,e,V,hV,hv⟩ :=
    unrestricted hg hr hk hl hrb hb hw U hu dual y ht hδ
  let B := letterStep k l κ hg hr y
  refine ⟨M,e,wrap e B V,?_,?_⟩
  · rw [wrap_length,show B.length = _ from letterStep_charge k l κ hg hr y]
    exact Nat.add_le_add_left hV _
  · intro v
    exact (grid_step hg hr dual y t b e V v).trans
      (add_le_add (hv v) le_rfl)

theorem step_good (op : Pulse g r) (b q τ : ℕ) (δ : ℝ) (v : W k l g r)
    (hl : overflow k l op b v = 0) (hm : failed k l op (q/2) v = 0) :
    stepBudget k l op b q τ δ v = g * (‖v‖ * penalty b q τ δ) := by
  have zero_norm {E : Type} [NormedAddCommGroup E] {x : E} (hx : x = 0) : ‖x‖ = 0 := by rw [hx,norm_zero]
  have hz := zero_norm (E:=Waves (States k l g r) g r) (x:=failed k l op (q/2) v) hm
  rw [stepBudget,groupBudget,hz,hl,norm_zero,mul_zero,add_zero,add_zero]

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Time Entries
section

/-! # Polynomial-time access to a single signed-angle gate

The position of a low digit and the fractional precision are binary.
An exact denominator is only formed if its exponent is at most the
working precision. All smaller angles already lie in the error budget. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Phase
open Model Model.Generation Control BinaryQFT
open EffectiveLibraryBits EffectiveLibraryTime EffectiveLibraryBinary
open A2TM SmallEraseTM
open TMPlaceCore (fast_unsigned)
open scoped Real
variable {α : Type} [Data α] {m j q : α → ℕ}

def rad (p i : ℕ) : ℝ := if p < i then -1 else ((2:ℝ)^(p-i))⁻¹

theorem rad_weight (p : ℕ) (i : Fin (p+2)) : rad p i.val = weight p i := by
  cases i using Fin.addCases (m:=p+1) (n:=1) with
  | left i =>
    rw [weight,Fin.append_left,rad,Fin.val_castAdd,if_neg (by omega)]
    have h : p = i.val+(p-i.val) := by omega
    conv => rhs; arg 2; arg 2; rw [h]
    rw [pow_add]
    field_simp
  | right i =>
    rw [weight,Fin.append_right,rad,Fin.val_natAdd,if_pos (by omega)]

theorem rad_bound (p i : ℕ) : |rad p i| ≤ 4 := by
  rw [rad]
  split
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    exact (err_one _).trans (by norm_num)

theorem clipped (hm : Fast m) (hq : Small q) :
    Small (fun a => if m a ≤ q a then m a else 0) := by
  obtain ⟨P,hP⟩ := hq.bound
  have h := A2TM.choose (nat_le.comp (hm.pair hq.binary)) hm (fast_const 0)
  apply EffectiveLibraryArithmetic.decode (n:=fun a => if m a ≤ q a then m a else 0)
    (fast_unsigned.comp h) P
  intro a
  split
  · exact le_trans (by assumption) (hP a)
  · exact Nat.zero_le _

theorem printable_rad (hm : Fast m) (hj : Fast j) :
    Printable (fun a => rad (m a) (j a)) := by
  intro q hq
  have hd := nat_sub.comp (hm.pair hj)
  have ht := Exact.branch (nat_le.comp (hd.pair hq.binary))
    (Exact.two.pow (clipped hd hq)).inv Exact.zero
  have hv := Exact.branch (nat_lt.comp (hm.pair hj)) Exact.one.neg ht
  refine ⟨_,hv,fun a => ?_⟩
  change |(if m a < j a then -1 else
    if m a-j a ≤ q a then ((2:ℝ)^(if m a-j a ≤ q a then m a-j a else 0))⁻¹ else 0)
      - rad (m a) (j a)| ≤ _
  by_cases ha : m a < j a
  · simp [rad,ha,err]
  by_cases hb : m a-j a ≤ q a
  · simp [rad,ha,hb,err]
  rw [rad,if_neg ha,if_neg ha,if_neg hb,zero_sub,abs_neg,abs_of_nonneg (by positivity),err]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^q a)
    (pow_le_pow_right₀ (by norm_num) (by omega : q a ≤ m a-j a))

def localAngle (s : ℝ) (x : Bits 2) := if x 0 && x 1 then s else 0

theorem matrix (hm : Fast m) (hj : Fast j) (hq : Small q) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ a, Accurate (diag (localAngle (rad (m a) (j a)))) (A a) (q a) := by
  apply matrix_printer _ hq
  intro x y
  have he (a : α) : entry 2 (diag (localAngle (rad (m a) (j a)))) x y =
      Complex.exp ((localAngle (rad (m a) (j a)) x : ℂ) * Complex.I) *
        (EuclideanSpace.single y 1 : Space 2) x := rfl
  by_cases h : x = y
  · subst y
    have hv : Printable (fun a => localAngle (rad (m a) (j a)) x) := by
      cases hx : (x 0 && x 1)
      · simp only [localAngle,hx,Bool.false_eq_true,if_false]
        exact @printable_exact α _ _ Exact.zero
      · simp only [localAngle,hx,if_true]
        exact printable_rad hm hj
    have hb (a : α) : |localAngle (rad (m a) (j a)) x| ≤ 4 := by
      unfold localAngle
      split
      · exact rad_bound _ _
      · norm_num
    simp only [he,PiLp.single_apply,if_true,mul_one,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨hv.cosine hb,hv.sine hb⟩
  · simp only [he,PiLp.single_apply,if_neg h,mul_zero,Complex.zero_re,Complex.zero_im]
    exact ⟨@printable_exact α _ _ Exact.zero,@printable_exact α _ _ Exact.zero⟩

end FourierSchur.OriginalAlphabet.Retained.Phase

end
end

-- Original Alphabet Opening TM
section

/-! # Algorithm 7.1 on the physical size inputs

The binary parameters are the two word lengths, L, the original
dimension d, and the orientation bit. The same tuple encoding is used
for the forward and inverse generators.
-/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot.Actual
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open HaarFinalParam
open PaddedPhysical (countPower)
open HaarPair (PairSpace)
open RationalPair (library)
open FourierSchur.OriginalAlphabet.Hot.Basis (Input parameters)
open VacuumGrid (opening walkPrice)
variable {s L d : ℕ}

def width (a : ℝ) (x : Input) := Basis.size (sizes a x)

def gates (a : ℝ) (x : Input) : Circuit (width a x) :=
  opening x.1 x.2.1 x.2.2.1 x.2.2.2.1 a x.2.2.2.2

theorem uniform (a : ℝ) : Generation.Uniform parameters (width a) (gates a) :=
  pull (fast_sizes a) Prelude.uniform

theorem inverse_uniform (a : ℝ) :
    Generation.Uniform parameters (width a) (fun x => dagger (gates a x)) :=
  TMAdjoint.uniform_dagger (uniform a)

theorem length (a : ℝ) (x : Input) :
    (gates a x).length = walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a :=
  VacuumGrid.opening_length _ _ _ _ _ _

theorem prepare_reset (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) (v : PairSpace k l s) :
    let b := bits L countPower d
    let n := library.length L d a
    let D := library.sampler e hL a
    let x := clean _ (n*library.choices b) (pairEncode k l e v.val)
    let y := packets e (key e hL a) (seededData dual D v)
    let c := gates a (k,l,L,d,dual)
    run c x = y ∧ run (dagger c) y = x :=
  prelude_action k l dual e hL a v

end FourierSchur.OriginalAlphabet.Hot.Actual

end
end

-- Original Alphabet Time Phase TM
section

/-! # A binary parameter printer for one controlled signed phase and its adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Phase
open Computability Model Model.Generation BinaryQFT
open EffectiveLibraryBits EffectiveLibraryTime A2TM SmallEraseTM
open EffectiveLibraryInteger (tuple)
open Polynomial (X eval_X)
open Printer

abbrev Item := Digit (id : ℕ → ℕ)
def tag := Function.Embedding.refl ℕ
def unitParam := binary (unit tag id)

def gate (s : ℝ) : Gate 2 :=
  localGate (pair 0 1 (by decide)) (.inr rfl) (diag (localAngle s))

def step (x : Item) : Circuit 2 := [gate (weight x.1 x.2)]

abbrev Arg := ℕ × ℕ × Ix

def arg (t : Item × ℕ) : Arg := (t.1.1,t.1.2.val,⟨t.2⟩)

theorem args : Writes (charge unitParam step) (query unitParam) (fun t => code (arg t)) := by
  have hk := read_key (unit tag id) step
  have hm := (TMPair.unpair.comp TMPair.unpair.fst).snd.apply
    (u:=fun t : Item × ℕ => unit tag id t.1) hk
  have hi := TMPair.unpair.snd.apply (u:=fun t : Item × ℕ => unit tag id t.1) hk
  have hq : Writes (charge unitParam step) (query unitParam) (fun t => code (Ix.mk t.2)) := by
    exact EffectiveLibraryArithmetic.decode (n:=fun t : Item × ℕ => t.2) (read_q _ _) X
      (fun t => by rw [eval_X,charge]; omega)
  refine TMList.writes_congr (tuple hm (tuple hi hq)) ?_
  intro t
  change code ((Nat.pair (Nat.pair t.1.1 t.1.1) t.1.2.val).unpair.1.unpair.2,
    (Nat.pair (full tag id t.1.1) t.1.2.val).unpair.2,Ix.mk t.2) = _
  simp only [Nat.unpair_pair,arg]

theorem unit_uniform : Generation.Uniform unitParam (fun _ => 2) step := by
  have h := fast_id (α:=Arg)
  obtain ⟨A,hA,ha⟩ := matrix h.fst h.snd.fst (Small.of_fast h.snd.snd)
  have hm := (fast_recordTwo (fast_const 0) (fast_const 1) hA).apply (u:=arg) args
  have hw := args.then_apply (Poly.const (unsigned 2))
  apply (uniform_iff _ _).mpr
  refine ⟨_,hw.append hm,?_⟩
  intro t
  have hv : Accurate (diag (localAngle (weight t.1.1 t.1.2))) (A (arg t)) t.2 := by
    rw [← rad_weight]
    exact ha (arg t)
  refine ⟨[recordTwo 0 1 (A (arg t))],List.Forall₂.cons
    (describe_two 0 1 (by decide : (0 : Fin 2) ≠ 1) _ _ hv) List.Forall₂.nil,?_⟩
  rw [List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

theorem unit_inverse : Generation.Uniform unitParam (fun _ => 2) (fun x => dagger (step x)) :=
  TMAdjoint.uniform_dagger unit_uniform

end FourierSchur.OriginalAlphabet.Retained.Phase

end
end

-- Original Alphabet Time Action
section

/-! # Forward and reverse semantics of the generated time table -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Printer
open Model Control
variable {ι : Type} {p N : ι → ℕ}

def Operates (C : ∀ x : Digit p, Circuit (N x.1+1))
    (U : ∀ x : Digit p, UnitaryOn (N x.1)) : Prop :=
  ∀ x ψ t, split (flat (N x.1) 1) (run (C x) ψ) t =
    if t 0 = true then U x (split (flat (N x.1) 1) ψ t) else split (flat (N x.1) 1) ψ t

theorem run_piece {C : ∀ x : Digit p, Circuit (N x.1+1)}
    {U : ∀ x : Digit p, UnitaryOn (N x.1)} (h : Operates C U) (x : Digit p) (ψ t) :
    split (front (p x.1+2) (N x.1)) (run (piece C x) ψ) t =
    if t x.2 then U x (split (front (p x.1+2) (N x.1)) ψ t)
    else split (front (p x.1+2) (N x.1)) ψ t := by
  rw [piece,layout,promote_control _ _ _ _ _ (h x),bitLayout_index]

theorem table_action {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (V : ∀ x : Digit p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (p x+2) (N x)) (run (table C x) ψ) t =
      run (selected (fun i => V ⟨x,i⟩) t (List.finRange (p x+2)))
        (split (front (p x+2) (N x)) ψ t) := by
  unfold table assemble
  generalize List.finRange (p x+2) = l
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    have hi := run_piece h ⟨x,i⟩ ψ t
    simp only at hi
    rw [List.flatMap_cons,run_append,ih,hi,selected_cons,run_append]
    cases t i <;> rfl

theorem table_reverse {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (V : ∀ x : Digit p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (p x+2) (N x)) (run (dagger (table C x)) ψ) t =
      run (dagger (selected (fun i => V ⟨x,i⟩) t (List.finRange (p x+2))))
        (split (front (p x+2) (N x)) ψ t) := by
  rw [run_dagger,run_dagger]
  apply (LinearIsometryEquiv.eq_symm_apply _).mpr
  rw [← table_action V h x,LinearIsometryEquiv.apply_symm_apply]

theorem table_rotation {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (R : ∀ x, ℝ → UnitaryOn (N x)) (h₀ : ∀ x v, R x 0 v = v)
    (hadd : ∀ x a b v, R x (a+b) v = R x a (R x b v))
    (h : Operates C (fun x => R x.1 (weight (p x.1) x.2))) (x : ι) (ψ t) :
    split (front (p x+2) (N x)) (run (table C x) ψ) t =
      R x (value (p x) t) (split (front (p x+2) (N x)) ψ t) := by
  have hv : value (p x) t = angle (weight (p x)) t (List.finRange (p x+2)) :=
    Fin.sum_univ_def _
  rw [hv,table,assemble]
  generalize List.finRange (p x+2) = l
  induction l generalizing ψ with
  | nil =>
    have he : angle (weight (p x)) t [] = 0 := rfl
    rw [he,h₀]
    rfl
  | cons i l ih =>
    have he : angle (weight (p x)) t (i::l) =
        angle (weight (p x)) t l + (if t i then weight (p x) i else 0) := by
      simp only [angle,List.map_cons,List.sum_cons,add_comm]
    have hi := run_piece h ⟨x,i⟩ ψ t
    simp only at hi
    rw [List.flatMap_cons,run_append,ih,hi,he,hadd]
    cases t i <;> simp only [Bool.false_eq_true,if_false,if_true,h₀]

theorem table_length (C : ∀ x : Digit p, Circuit (N x.1+1)) (x : ι) :
    (table C x).length = ∑ i : Fin (p x+2), (C ⟨x,i⟩).length := by
  rw [table,assemble,List.length_flatMap,Fin.sum_univ_def]
  simp only [piece,place_length]

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Original Alphabet Mod Shift
section

/-! # Exact cyclic subtraction by Fourier conjugation

Subtraction is used to convert the wrap of a linear phase into the
threshold sign of the original alphabet. All circuits have precisely
the width of the letter, with no extra work register. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold
open Model Model.Generation BinaryQFT
open scoped Real
variable {n j : ℕ}

def slope (n j : ℕ) : ℝ := -(2*π*j)/2^n

def subtract (n j : ℕ) : Circuit n :=
  transform n ++ ramp (Function.Embedding.refl _) (slope n j) ++ dagger (transform n)

theorem subtract_length (n j : ℕ) : (subtract n j).length ≤ 2*n^2+3*n := by
  rw [subtract,List.length_append,List.length_append,ramp_cost,dagger_cost]
  have := transform_cost n
  omega

theorem shifted (hj : j < 2^n) (x : Bits n) :
    ∃ y : Bits n, number y+j = number x + 2^n * (if j ≤ number x then 0 else 1) := by
  let k := number x + 2^n * (if j ≤ number x then 0 else 1) - j
  have hx := number_lt x
  have hk : k < 2^n ∧ k+j = number x + 2^n * (if j ≤ number x then 0 else 1) := by
    unfold k
    split <;> simp only [mul_zero,mul_one] <;> omega
  refine ⟨(label n).symm (k : ZMod (2^n)),?_⟩
  rw [← label_val,Equiv.apply_symm_apply,ZMod.val_natCast_of_lt hk.1,hk.2]

theorem kernel_shift (x y t a : ℕ) (h : y+j = x + 2^n*a) :
    Complex.exp (↑(slope n j * (t:ℝ)) * Complex.I) * Errors.kernel n x t =
      Errors.kernel n y t := by
  have h' : (y:ℂ)+j = x+(2:ℂ)^n*a := by exact_mod_cast h
  have he : 2*(π:ℂ)*Complex.I*y*t/2^n =
      (↑(slope n j * (t:ℝ)) * Complex.I + 2*(π:ℂ)*Complex.I*x*t/2^n) +
        ↑(a*t) * (2*(π:ℂ)*Complex.I) := by
    rw [show (y:ℂ) = x + (2:ℂ)^n*a - j by linear_combination h',slope]
    push_cast
    field_simp
    ring
  rw [Errors.kernel,Errors.kernel,Errors.phase,Errors.phase,he,Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I,mul_one,Complex.exp_add]
  ring

theorem subtract_single (x y : Bits n) (a : ℕ) (h : number y+j = number x+2^n*a) :
    run (subtract n j) (EuclideanSpace.single x 1) = EuclideanSpace.single y 1 := by
  rw [subtract,run_append,run_dagger,LinearIsometryEquiv.symm_apply_eq,run_append]
  apply PiLp.ext
  intro t
  rw [ramp_apply]
  change Complex.exp (↑(slope n j * (number t:ℝ)) * Complex.I) *
    entry n (run (transform n)) t x = entry n (run (transform n)) t y
  rw [transform_entry,transform_entry]
  exact kernel_shift _ _ _ _ h

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Time Phase
section

/-! # A uniformly printed, retained, signed time phase and its inverse

The program has exactly p+2 controlled gates on the p+2 time wires and
one data wire. Its action is stated on every branch of an arbitrary
joint state, including all bit strings outside the intended encoding.
The only size input is binary p. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Phase
open Computability Model Model.Generation Control BinaryQFT
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open TMPlaceCore (cat fast_unsigned)
open Printer

def freq (x : Bits 1) : ℝ := if x 0 then 1 else 0

theorem step_action : Operates (p:=id) (N:=fun _ : ℕ => 1) step
    (fun x => wave freq (weight x.1 x.2)) := by
  intro x ψ t
  apply PiLp.ext
  intro b
  change split (flat 1 1) ((gate (weight x.1 x.2)).act ψ) t b = _
  rw [split_pack,gate,diag_apply]
  let u := pack (flat 1 1) t b
  have h₀ : u 0 = b 0 := pack_left (flat 1 1) t b 0
  have h₁ : u 1 = t 0 := pack_right (flat 1 1) t b 0
  change Complex.exp (((if u 0 && u 1 then weight x.1 x.2 else 0 : ℝ) : ℂ) * Complex.I) *
    ψ u = _
  rw [h₀,h₁]
  cases ht : t 0 <;> cases hb : b 0 <;>
    simp [wave_apply,freq,hb,split_pack,u]

def gates (p : ℕ) : Circuit (p+2+1) := table (p:=id) (N:=fun _ : ℕ => 1) step p

theorem length (p : ℕ) : (gates p).length = p+2 := by
  rw [gates,table_length]
  simp [step]

theorem run_gates (p : ℕ) (ψ : Space (p+2+1)) (t : Bits (p+2)) :
    split (front (p+2) 1) (run (gates p) ψ) t =
      wave freq (value p t) (split (front (p+2) 1) ψ t) :=
  table_rotation (N:=fun _ : ℕ => 1) (p:=id) (fun _ => wave freq)
    (fun _ => wave_zero _) (fun _ => wave_add _) step_action p ψ t

theorem run_inverse (p : ℕ) (ψ : Space (p+2+1)) (t : Bits (p+2)) :
    split (front (p+2) 1) (run (dagger (gates p)) ψ) t =
      wave freq (-(value p t)) (split (front (p+2) 1) ψ t) := by
  apply (wave freq (value p t)).injective
  rw [← wave_add,add_neg_cancel,wave_zero,← run_gates p,run_dagger,
    LinearIsometryEquiv.apply_symm_apply]

theorem encoded (p : ℕ) (ψ : Space (p+2+1)) {s : ℝ} (hs : |s| ≤ 1) :
    split (front (p+2) 1) (run (gates p) ψ) (bits p s) =
      wave freq (QueryPrecision.time p s) (split (front (p+2) 1) ψ (bits p s)) := by
  rw [run_gates,bits_exact _ hs]

def rekey (s : Tape) :=
  unsigned (Nat.pair (TMParse.number s) (TMParse.number s)) ++ TMParse.rest s

theorem rekey_poly : Poly rekey :=
  cat (fast_unsigned.comp (TMPair.pair.comp (TMParse.number_fast.pair TMParse.number_fast)))
    TMParse.rest_fast

theorem uniform : Generation.Uniform parameters (fun p => p+2+1) gates := by
  have hu := Printer.uniform (tag:=tag) (N:=fun _ : ℕ => 1) (p:=id) (C:=step)
    unit_uniform (fun _ => by simp [step])
  refine uniform_pullback hu id parameters rekey rekey_poly ?_
  intro p q
  have h : query parameters (p,q) = unsigned p ++ unsigned q := by
    simp only [query,parameters,EffectiveLibraryOutput.request,unsigned,List.append_assoc]
  rw [rekey,h,TMParse.number_unsigned,TMParse.rest_unsigned,Printer.request]
  rfl

theorem inverse_uniform :
    Generation.Uniform parameters (fun p => p+2+1) (fun p => dagger (gates p)) :=
  TMAdjoint.uniform_dagger uniform

end FourierSchur.OriginalAlphabet.Retained.Phase

end
end

-- Original Alphabet Grid Bank Action
section

/-! # Intertwining the uniformly ordered grid wires with the physical samples

The order of the axes may be chosen freely. A register is one consecutive
κ-bit block. The change of coordinates below is on encodings alone.
It does not supply a permutation or a lookup table to the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter
open Model Control PulseGrid PulseCoordinate PulseCompact
open PulseRoutePlace (transport_apply extend_relabel liftWires)
open Hot (batch bankLayout bankLayout_at rows)
open scoped Classical
variable {s k n g r a b : ℕ}

def rename (e : Fin s ≃ Axis g r) (k : ℕ) : Fin (gridBits g r k) ≃ Fin (s*k) :=
  (BitCircuit.loc (Axis g r) k).symm.trans
    ((Equiv.prodCongr e.symm (Equiv.refl _)).trans finProdFinEquiv)

theorem rename_active (e : Fin s ≃ Axis g r) (i : Fin s) (j : Fin k) :
    rename e k ((BinaryQFT.localLayout (axisWires k (e i))) (.inl j)) =
      bankLayout (rows s k) i (.inl j) := by
  rw [BinaryQFT.layout_active,bankLayout_at]
  change rename e k (BitCircuit.loc (Axis g r) k (e i,j)) = finProdFinEquiv (i,j)
  simp [rename]

theorem intertwine (e : Fin s ≃ Axis g r) (i : Fin s) (ψ : Space (gridBits g r k)) :
    run (place (bankLayout (rows s k) i) (centered k)) (PulseRoutePlace.transport (rename e k) ψ) =
      PulseRoutePlace.transport (rename e k) (run (axisCircuit k (e i)) ψ) := by
  rw [axisCircuit,run_place,run_place,← extend_relabel]
  have he := extend_eq_of_active
    (e:=(BinaryQFT.localLayout (axisWires k (e i))).trans (rename e k))
    (f:=bankLayout (rows s k) i) (rename_active e i) (run (centered k))
  rw [he]

theorem sequence_append (l t : List (Axis g r)) :
    gridSequence k (l++t) = gridSequence k t ++ gridSequence k l := by
  induction l with
  | nil => simp [gridSequence]
  | cons i l ih => rw [List.cons_append,gridSequence,ih,gridSequence,List.append_assoc]

theorem batch_run (e : Fin s ≃ Axis g r) (l : List (Fin s)) (ψ : Space (gridBits g r k)) :
    run (batch (rows s k) (fun _ => centered k) l) (PulseRoutePlace.transport (rename e k) ψ) =
      PulseRoutePlace.transport (rename e k) (run (gridSequence k (l.reverse.map e)) ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    change run (place (bankLayout (rows s k) i) (centered k) ++ batch (rows s k)
      (fun _ => centered k) l) _ = _
    rw [run_append,intertwine,ih,List.reverse_cons,List.map_append,sequence_append,run_append]
    rfl

theorem split_lift (e : Fin a ≃ Fin b) (ψ : Space (a+n)) (t : Bits n) :
    split (flat b n) (PulseRoutePlace.transport (liftWires e n) ψ) t =
      PulseRoutePlace.transport e (split (flat a n) ψ t) := by
  apply PiLp.ext
  intro u
  rw [split_pack,transport_apply,transport_apply,split_pack]
  apply congrArg ψ
  funext j
  obtain ⟨v,rfl⟩ := (flat a n).surjective j
  cases v with
  | inl v =>
    have h : liftWires e n (flat a n (.inl v)) = flat b n (.inl (e v)) := by
      simp [liftWires,flat]
    rw [Function.comp_apply,h,pack_left,pack_left]
    rfl
  | inr v =>
    have h : liftWires e n (flat a n (.inr v)) = flat b n (.inr v) := by
      simp [liftWires,flat]
    rw [Function.comp_apply,h,pack_right,pack_right]

def order (e : Fin s ≃ Axis g r) := (List.finRange s).reverse.map e

theorem order_nodup (e : Fin s ≃ Axis g r) : (order e).Nodup :=
  List.Nodup.map e.injective (List.nodup_reverse.mpr (List.nodup_finRange s))

theorem order_full (e : Fin s ≃ Axis g r) : (order e).toFinset = Finset.univ := by
  ext i
  simp only [Finset.mem_univ,iff_true,List.mem_toFinset,order,List.mem_map]
  exact ⟨e.symm i,by simp,e.apply_symm_apply _⟩

def encoding (e : Fin s ≃ Axis g r) (k n : ℕ) :=
  PulseRoutePlace.transport (liftWires (rename e k) n)

theorem forward_run (e : Fin s ≃ Axis g r) (ψ : Space (gridBits g r k+n)) :
    run (forward s k n) (encoding e k n ψ) =
      encoding e k n (run (forwardCircuit k n (order e)) ψ) := by
  apply (split (flat (s*k) n)).injective
  apply PiLp.ext
  intro t
  rw [forward,place_run,encoding,split_lift,split_lift,forwardCircuit,place_run]
  exact batch_run e (List.finRange s) _

theorem backward_run (e : Fin s ≃ Axis g r) (ψ : Space (gridBits g r k+n)) :
    run (dagger (forward s k n)) (encoding e k n ψ) =
      encoding e k n (run (dagger (forwardCircuit k n (order e))) ψ) := by
  rw [run_dagger,run_dagger]
  apply (run (forward s k n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,forward_run,LinearIsometryEquiv.apply_symm_apply]

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Original Alphabet Threshold Exact
section

/-! # A clean sign at an arbitrary binary threshold by a cyclic phase difference -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold
open Model Model.Generation BinaryQFT
open scoped Real
variable {n j : ℕ}

def down (n : ℕ) := ramp (Function.Embedding.refl (Fin n)) (-π / 2^n)

def offset (n j : ℕ) := π - π*((j % 2^n : ℕ):ℝ)/2^n

def close (b j : ℕ) : Circuit (b+1) :=
  [localGate (oneWire 0) (.inl rfl) (diag (fun _ => offset (b+1) j))]

def letter (b j : ℕ) : Circuit (b+1) :=
  subtract (b+1) j ++ down (b+1) ++ dagger (subtract (b+1) j) ++
    dagger (down (b+1)) ++ close b j

theorem length_formula (b j : ℕ) : (letter b j).length =
    2*(subtract (b+1) j).length + 2*(b+1) + 1 := by
  simp only [letter,List.length_append,dagger_cost,down,ramp_cost,close,List.length_singleton]
  omega

theorem letter_cost (b j : ℕ) (hb : 1 ≤ b) :
    (letter b j).length ≤ (b+1)*(4*(b+1)^4) := by
  rw [length_formula]
  have h := subtract_length (b+1) j
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hb
  subst b
  have he : 2*(2*(1+d+1)^2+3*(1+d+1)) + 2*(1+d+1)+1 ≤
      (1+d+1)*(4*(1+d+1)^4) := by
    ring_nf
    omega
  omega

def arg (n i : ℕ) := ((-π / 2^n * (i:ℝ):ℝ):ℂ)*Complex.I

theorem down_ket (x : Bits n) :
    run (down n) (EuclideanSpace.single x 1) =
      Complex.exp (arg n (number x)) • EuclideanSpace.single x 1 :=
  diagonal_single _ (fun y => Complex.exp (arg n (number y))) (fun ψ y =>
    ramp_apply (Function.Embedding.refl (Fin n)) _ ψ y) x

theorem up_ket (x : Bits n) :
    run (dagger (down n)) (EuclideanSpace.single x 1) =
      Complex.exp (-arg n (number x)) • EuclideanSpace.single x 1 := by
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq,map_smul,down_ket,smul_smul,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_smul]

theorem close_ket (b j : ℕ) (x : Bits (b+1)) :
    run (close b j) (EuclideanSpace.single x 1) =
      Complex.exp ((offset (b+1) j : ℂ)*Complex.I) • EuclideanSpace.single x 1 := by
  refine diagonal_single _ (fun _ => Complex.exp ((offset (b+1) j : ℂ)*Complex.I)) ?_ x
  intro ψ y
  rw [close,run,LinearIsometryEquiv.trans_apply]
  exact diag_apply _ _ _ ψ y

theorem sign_scalar (hj : j < 2^n) (x y a : ℕ) (hy : y+j = x+2^n*a) :
    arg n y + -arg n x + (offset n j:ℂ)*Complex.I = (π:ℂ)*Complex.I - a*((π:ℂ)*Complex.I) := by
  have h : (y:ℂ)+j = x+(2:ℂ)^n*a := by exact_mod_cast hy
  rw [arg,arg,offset,Nat.mod_eq_of_lt hj]
  push_cast
  rw [show (y:ℂ) = x + (2:ℂ)^n*a - j by linear_combination h]
  field_simp
  ring

theorem letter_ket (hj : j < 2^(n+1)) (x : Bits (n+1)) :
    run (letter n j) (EuclideanSpace.single x 1) =
      (if j ≤ number x then (-1:ℂ) else 1) • EuclideanSpace.single x 1 := by
  obtain ⟨y,hy⟩ := shifted hj x
  have h := subtract_single x y _ hy
  have he : run (dagger (subtract (n+1) j)) (EuclideanSpace.single y 1) =
      EuclideanSpace.single x 1 := by rw [run_dagger,← h,LinearIsometryEquiv.symm_apply_apply]
  simp only [letter,run_append,h,down_ket,map_smul,he,up_ket,close_ket,smul_smul]
  rw [← Complex.exp_add,← Complex.exp_add,sign_scalar hj _ _ _ hy]
  split <;> simp [Complex.exp_pi_mul_I]

theorem letter_action (hj : j < 2^(n+1)) (v : Space (n+1)) (x : Bits (n+1)) :
    run (letter n j) v x = if j ≤ number x then -v x else v x := by
  rw [run_at]
  simp only [entry,letter_ket hj,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply]
  rw [Finset.sum_eq_single x]
  · split <;> simp_all
  · intro y _ h
    simp [h.symm]
  · simp

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Grid Switch TM
section

/-! # The actual change of measurement basis in the finite grid simulation

The machine uses consecutive little-endian blocks in the explicit product
order of the modes. The old and new encodings are intertwined as linear
isometries. This gives the same physical defect and decoded state for the
ordered circuit as for the coordinate-wise grid switch. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter.Request
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open PulseGrid PulseCoordinate PulseCompact HaarLoops HaarPulse HaarPulse.Pulse
open HaarQuadrature HaarDynamics FockUnitary
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
open TMPlaceCore (fast_unsigned)

def boolIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def coord (g r : ℕ) : Fin (4*g*r*r) ≃ Axis g r :=
  let group : (Fin g × Fin r × Fin r) ≃ Fin (g*(r*r)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let mode : Mode g r ≃ Fin (2*(g*(r*r))) :=
    (Equiv.prodCongr boolIndex group).trans finProdFinEquiv
  let a : Axis g r ≃ Fin (2*(g*(r*r))*2) :=
    (Equiv.prodCongr mode boolIndex).trans finProdFinEquiv
  (finCongr (by ring : 4*g*r*r = 2*(g*(r*r))*2)).trans a.symm

def axesOrder (x : Input) := GridPrinter.order (coord (groups x) (rank x))

theorem axes_once (x : Input) : (axesOrder x).Nodup ∧ (axesOrder x).toFinset = Finset.univ :=
  ⟨order_nodup _,order_full _⟩

def packGrid (x : Input) : Space (gridBits (groups x) (rank x) (precision x) +
    pairBits x.1 x.2.1 (groups x) (rank x)) ≃ₗᵢ[ℂ] Space (width x) := encoding (coord (groups x) (rank x)) (precision x) (words x)

def switchGates (q q' : Bool) (x : Input) : Circuit (width x) :=
  if q=q' then [] else if q' then gates x else dagger (gates x)

theorem idle_uniform : Generation.Uniform parameters width (fun _ => []) := by
  have hk := Retained.Printer.read_key tag (n:=width) (fun _ => [])
  have he := (fast_unsigned.comp (width_fast.comp parse_fast)).apply
    (u:=fun t : Input × ℕ => key t.1) hk
  apply (uniform_iff _ _).mpr
  refine ⟨_,he,?_⟩
  intro t
  refine ⟨[],List.Forall₂.nil,?_⟩
  rw [parse_key,List.flatten_nil,List.append_nil]
  rfl

theorem switch_uniform (q q' : Bool) :
    Generation.Uniform parameters width (switchGates q q') := by
  cases q <;> cases q'
  · exact idle_uniform
  · exact uniform
  · exact inverse_uniform
  · exact idle_uniform

theorem cost (q q' : Bool) (x : Input) :
    (switchGates q q' x).length ≤ axes x * (precision x ^ 2 + 3 * precision x + 2) := by
  rw [switchGates]
  split_ifs
  · exact Nat.zero_le _
  · exact forward_length _ _ _
  · rw [dagger_cost]
    exact forward_length _ _ _

theorem switch_run (q q' : Bool) (x : Input)
    (ψ : Space (gridBits (groups x) (rank x) (precision x) + pairBits x.1 x.2.1 (groups x) (rank x))) :
    run (switchGates q q' x) (packGrid x ψ) = packGrid x
      (run (switchCircuit (precision x) (pairBits x.1 x.2.1 (groups x) (rank x)) (axesOrder x) q q') ψ) := by
  rw [switchGates,switchCircuit]
  split_ifs
  · rfl
  · exact forward_run (coord (groups x) (rank x)) ψ
  · exact backward_run (coord (groups x) (rank x)) ψ

theorem physical_run (q q' : Bool) (x : Input)
    (v : Digital (2^precision x) x.1 x.2.1 (groups x) (rank x)) :
    let W := digitalWires (precision x) x.1 x.2.1 (groups x) (rank x)
    let U := gridDFTList (2^precision x) (States x.1 x.2.1 (groups x) (rank x)) (axesOrder x)
    run (switchGates q q' x) (packGrid x (W v)) = packGrid x (W (switch U q q' v)) := by
  intro J U
  rw [switch_run]
  exact congrArg (packGrid x) (run_wires (Nat.succ_pos _) (axesOrder x) q q' v)

theorem initial_error (q q' : Bool) (x : Input) (v : W x.1 x.2.1 (groups x) (rank x)) :
    let y := fun b => packGrid x (initialGrid (precision x) x.1 x.2.1 (groups x) (rank x) b v)
    ‖run (switchGates q q' x) (y q) - y q'‖ =
      ‖changeDefect (k:=x.1) (l:=x.2.1) (2^precision x) (axesOrder x) q q' v‖ := by
  dsimp only
  rw [switch_run,← map_sub,LinearIsometryEquiv.norm_map]
  exact circuit_defect (Nat.succ_pos _) (axesOrder x) q q' v

end FourierSchur.OriginalAlphabet.GridPrinter.Request

end
end

-- Original Alphabet Threshold Entries
section

/-! # The subtractor phases at arbitrary precision

Before evaluation the printer computes a binary remainder. The active
angle is reduced to [-π,π] and the compensating minus sign is retained.
This avoids a dependence on the value of the threshold in the runtime.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold
open Model Model.Generation BinaryQFT EffectiveLibraryBits EffectiveLibraryBinary
open A2TM SmallEraseTM
open scoped Real
variable {α : Type} [Data α] {n j q : α → ℕ}

def part (n j : ℕ) : ℝ := ((j % 2^n : ℕ):ℝ)/2^n
def turn (n j : ℕ) : ℝ := offset n j - π*part n j

theorem fraction (n j : ℕ) : 0 ≤ part n j ∧ part n j < 1 := by
  rw [part]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr
    (by exact_mod_cast Nat.mod_lt j (by positivity : 0 < 2^n))⟩

theorem offset_eq (n j : ℕ) : offset n j = π - π*part n j := by
  rw [part,offset,mul_div_assoc]

theorem bounds (n j : ℕ) : |offset n j| ≤ 4 ∧ |turn n j| ≤ 4 := by
  obtain ⟨h₀,h₁⟩ := fraction n j
  have h₂ := mul_nonneg Real.pi_pos.le h₀
  have h₃ : π*part n j ≤ π := mul_le_of_le_one_right Real.pi_pos.le h₁.le
  rw [turn,offset_eq,abs_le,abs_le]
  exact ⟨⟨by linarith [Real.pi_le_four],by linarith [Real.pi_le_four]⟩,
    by constructor <;> linarith [Real.pi_le_four]⟩

theorem part_exact (hn : Small n) (hj : Fast j) : Exact (fun z => part (n z) (j z)) := by
  have hm := TMDiv.nat_mod.comp (hj.pair (WalkPrinter.power_fast (fast_const 2) hn))
  have hr : Exact (fun z => ((j z % 2^(n z) : ℕ):ℝ)) := by
    simpa only [Int.cast_natCast] using Exact.integer (nat_cast.comp hm)
  exact hr.div (Exact.two.pow hn)

theorem product (hn : Small n) (hj : Fast j) :
    Printable (fun z => π*part (n z) (j z)) := by
  refine @Printable.mul α _ _ _ _ (@printable_pi α _) (@printable_exact α _ _ (part_exact hn hj))
    (Small.const 2) ?_ ?_
  · intro z
    rw [abs_of_pos Real.pi_pos]
    exact Real.pi_le_four.trans (by norm_num)
  · intro z
    obtain ⟨h₁,h₂⟩ := fraction (n z) (j z)
    rw [abs_of_nonneg h₁]
    exact h₂.le.trans (by norm_num)

theorem offset_print (hn : Small n) (hj : Fast j) :
    Printable (fun z => offset (n z) (j z)) := by
  simp only [offset_eq]
  exact @Printable.sub α _ _ _ (@printable_pi α _) (@product α _ _ _ hn hj)

theorem turn_print (hn : Small n) (hj : Fast j) :
    Printable (fun z => turn (n z) (j z)) :=
  @Printable.sub α _ _ _ (@offset_print α _ _ _ hn hj) (@product α _ _ _ hn hj)

theorem reduced (n j : ℕ) :
    Complex.exp ((slope n j:ℂ) * Complex.I) = -Complex.exp ((turn n j:ℂ) * Complex.I) := by
  have he : ((turn n j:ℂ)*Complex.I) =
      ((slope n j:ℂ)*Complex.I) + (π:ℂ)*Complex.I +
        ↑(j/2^n : ℕ)*(2*(π:ℂ)*Complex.I) := by
    have hd : ((j%2^n : ℕ):ℂ) + (2:ℂ)^n * ↑(j/2^n : ℕ) = j := by
      exact_mod_cast Nat.mod_add_div j (2^n)
    rw [turn,offset_eq,part,slope]
    push_cast
    field_simp
    linear_combination -2*hd
  rw [he,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,Complex.exp_add,Complex.exp_pi_mul_I]
  ring

def pulse (n j : ℕ) (x : Bits 1) := slope n j * (x 0).toNat

theorem slope_printer (hn : Small n) (hj : Fast j) (hq : Small q) :
    ∃ A : α → Numerators 1, Fast A ∧
      ∀ z, Accurate (diag (pulse (n z) (j z))) (A z) (q z) := by
  apply matrix_printer _ hq
  intro x y
  have he (z : α) : entry 1 (diag (pulse (n z) (j z))) x y =
      Complex.exp ((pulse (n z) (j z) x : ℂ) * Complex.I) *
        (EuclideanSpace.single y 1 : Space 1) x := rfl
  by_cases h : x = y
  · subst y
    simp only [he,PiLp.single_apply,if_true,mul_one]
    cases hx : x 0
    · simp only [pulse,hx,Bool.toNat_false,Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul,
        Complex.exp_zero,Complex.one_re,Complex.one_im]
      exact ⟨@printable_exact α _ _ Exact.one,@printable_exact α _ _ Exact.zero⟩
    · simp only [pulse,hx,Bool.toNat_true,Nat.cast_one,mul_one,reduced,
        Complex.neg_re,Complex.neg_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
      have ht : Printable (fun z => turn (n z) (j z)) := turn_print hn hj
      have hb : ∀ z, |turn (n z) (j z)| ≤ 4 := fun z => (bounds _ _).2
      exact ⟨@Printable.neg α _ _ (@Printable.cosine α _ _ ht hb),
        @Printable.neg α _ _ (@Printable.sine α _ _ ht hb)⟩
  · simp only [he,PiLp.single_apply,if_neg h,mul_zero,Complex.zero_re,Complex.zero_im]
    exact ⟨@printable_exact α _ _ Exact.zero,@printable_exact α _ _ Exact.zero⟩

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold Tape
section

/-! # Gate streams for the modular subtractor and the scalar correction -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold
open Model Model.Generation BinaryQFT EffectiveLibraryBits EffectiveLibraryBinary
open A2TM SmallEraseTM
open scoped Real
variable {n k p j : ℕ}

abbrev Arg := Ix × ℕ × Ix

structure Matrices where
  S : Arg → Numerators 1
  C : Arg → Numerators 1
  fast_s : Fast S
  fast_c : Fast C
  acc_s : ∀ x, Accurate (diag (pulse x.1.val x.2.1)) (S x) x.2.2.val
  acc_c : ∀ x, Accurate (diag (fun _ => offset x.1.val x.2.1)) (C x) x.2.2.val

theorem matrices : Nonempty Matrices := by
  have h := fast_id (α:=Arg)
  have hn := Small.of_fast h.fst
  have hq := Small.of_fast h.snd.snd
  obtain ⟨S,hS,hs⟩ := slope_printer hn h.snd.fst hq
  obtain ⟨C,hC,hc⟩ := GridPrinter.diagonal (fun x : Arg => fun _ => offset x.1.val x.2.1) hq
    (fun _ => @offset_print Arg _ _ _ hn h.snd.fst) (fun x _ => (bounds _ _).1)
  exact ⟨S,C,hS,hC,hs,hc⟩

theorem ramp_stream (T : Matrices) (w : Fin k ↪ Fin n) (f : ℕ → Tape)
    (hf : ∀ i : Fin k, f i.val = recordOne (w i).val (T.S (⟨k-i.val⟩,j,⟨p⟩))) :
    Stream p (ramp w (slope k j)) ((List.range k).flatMap f) := by
  induction k generalizing f with
  | zero => exact Stream.empty _ _
  | succ k ih =>
    rw [ramp,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    apply Stream.cons
    · have h := hf 0
      simp only [Fin.val_zero,Nat.sub_zero] at h
      rw [h]
      exact GridPrinter.record (w 0) (diag (pulse (k+1) j)) _ (T.acc_s (⟨k+1⟩,j,⟨p⟩))
    · rw [show 2 * slope (k+1) j = slope k j by rw [slope,slope,pow_succ]; field_simp]
      apply ih
      intro i
      rw [tail_at,← Nat.succ_sub_succ_eq_sub k i.val]
      exact hf i.succ

def sweep (n j : ℕ) := ramp (Function.Embedding.refl (Fin n)) (slope n j)

def sweepTape (T : Matrices) (x : Arg) :=
  (List.range x.1.val).flatMap (fun i =>
    recordOne i (T.S (⟨x.1.val-i⟩,x.2.1,x.2.2)))

def downTape (T : GridPrinter.Tables) (x : Arg) :=
  (List.range x.1.val).flatMap (GridPrinter.slopeTape T x.1.val x.2.2.val)

def closeTape (T : Matrices) (x : Arg) := recordOne 0 (T.C x)

theorem sweep_fast (T : Matrices) : Fast (sweepTape T) := by
  have hn := Small.of_fast (fast_id (α:=Arg)).fst
  apply fast_range hn (fun x i => recordOne i (T.S (⟨x.1.val-i⟩,x.2.1,x.2.2)))
  have h := fast_id (α:=Arg × Ix)
  have hi := Small.of_fast h.snd
  have hd := (hn.comp h.fst).sub hi
  exact fast_recordOne hi.binary (T.fast_s.comp (Fast.pair (show Fast _ from hd) h.fst.snd))

theorem down_fast (T : GridPrinter.Tables) : Fast (downTape T) := by
  have hn := Small.of_fast (fast_id (α:=Arg)).fst
  apply fast_range hn (fun x => GridPrinter.slopeTape T x.1.val x.2.2.val)
  have h := fast_id (α:=Arg × Ix)
  have hi := Small.of_fast h.snd
  have hd := (hn.comp h.fst).sub hi
  exact fast_recordOne hi.binary (T.row_fast.comp (Fast.pair (show Fast _ from hd) h.fst.snd.snd))

theorem close_fast (T : Matrices) : Fast (closeTape T) :=
  fast_recordOne (fast_const 0) T.fast_c

theorem sweep_stream (T : Matrices) (n j p : ℕ) :
    Stream p (sweep n j) (sweepTape T (⟨n⟩,j,⟨p⟩)) :=
  ramp_stream T (Function.Embedding.refl (Fin n)) _ (fun _ => rfl)

theorem down_stream (T : GridPrinter.Tables) (n j p : ℕ) :
    Stream p (down n) (downTape T (⟨n⟩,j,⟨p⟩)) :=
  GridPrinter.ramp_stream T (Function.Embedding.refl (Fin n)) _ (fun _ => rfl)

theorem close_stream (T : Matrices) (b j p : ℕ) :
    Stream p (close b j) (closeTape T (⟨b+1⟩,j,⟨p⟩)) :=
  Stream.single (GridPrinter.record (0 : Fin (b+1)) _ _ (T.acc_c (⟨b+1⟩,j,⟨p⟩)))

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold TM
section

/-! # Uniform generation of the entire threshold-sign circuit

The input is the binary pair (b,j). The last gate is charged together
with the phase difference so the width b+1 is never expanded in unary
at the expense of a constant-length output. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold
open Model Model.Generation BinaryQFT EffectiveLibraryBits EffectiveLibraryTime
open A2TM SmallEraseTM
open TMPlaceCore (fast_unsigned cat)
open Polynomial (X eval_X)
open GridPrinter (fadd)
open EffectiveLibraryInteger (tuple)

abbrev width (x : ℕ) := x.unpair.1+1
def limit (x : ℕ) := x.unpair.2
def argAt (t : ℕ × ℕ) : Arg := (⟨width t.1⟩,limit t.1,⟨t.2⟩)
def program (x : ℕ) : Circuit (width x) := letter x.unpair.1 (limit x)

theorem width_fast : Fast width := fadd TMPair.unpair.fst (fast_const 1)

theorem read (C : ∀ x, Circuit (width x)) (hc : ∀ x, width x ≤ (C x).length) :
    Writes (charge parameters C) (query parameters) (fun t => code (argAt t)) := by
  have hk : Writes (charge parameters C) (query parameters) (fun t => code t.1) := by
    have h := Poly.apply (show Poly (fun s => code (TMParse.number s)) from TMParse.number_fast)
      (query_bound parameters C)
    simpa only [query_eq,TMParse.number_unsigned] using h
  have hn := (fast_unsigned.comp width_fast).apply (u:=fun t : ℕ × ℕ => t.1) hk
  have hj := TMPair.unpair.snd.apply (u:=fun t : ℕ × ℕ => t.1) hk
  have hp : Writes (charge parameters C) (query parameters) (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters C)
    simpa only [query_eq,TMParse.rest_unsigned] using h
  have hm : Writes (charge parameters C) (query parameters)
      (fun t => code (Ix.mk (width t.1))) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => width t.1) hn X
      (fun t => by rw [eval_X,charge]; have := hc t.1; omega)
  have hq : Writes (charge parameters C) (query parameters) (fun t => code (Ix.mk t.2)) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.2) hp X
      (fun t => by rw [eval_X,charge]; omega)
  exact tuple hm (tuple hj hq)

theorem uniform_stream {C : ∀ x, Circuit (width x)} (hc : ∀ x, width x ≤ (C x).length)
    {f : Arg → Tape} (hf : Fast f) (he : ∀ t, Stream t.2 (C t.1) (f (argAt t))) :
    Generation.Uniform parameters width C := by
  have h := fast_id (α:=Arg)
  have ht := cat (fast_unsigned.comp (Small.of_fast h.fst).binary) hf
  apply (uniform_iff _ _).mpr
  refine ⟨_,ht.apply (u:=argAt) (read C hc),?_⟩
  intro t
  obtain ⟨ts,hs,ht⟩ := he t
  exact ⟨ts,hs,congrArg (fun s => unsigned (width t.1) ++ s) ht⟩

theorem sweep_uniform : Generation.Uniform parameters width (fun x => sweep (width x) (limit x)) := by
  obtain ⟨T⟩ := matrices
  exact uniform_stream (fun _ => (ramp_cost _ _).symm.le) (sweep_fast T) (fun _ => sweep_stream T _ _ _)

theorem down_uniform : Generation.Uniform parameters width (fun x => down (width x)) := by
  obtain ⟨T⟩ := GridPrinter.tables
  exact uniform_stream (fun _ => (ramp_cost _ _).symm.le) (down_fast T) (fun _ => down_stream T _ _ _)

theorem qft_uniform : Generation.Uniform parameters width (fun x => transform (width x)) := by
  let f := fun s => unsigned (width (TMParse.number s)) ++ TMParse.rest s
  have hf : Poly f := cat (fast_unsigned.comp (width_fast.comp TMParse.number_fast)) TMParse.rest_fast
  refine uniform_pullback uniform_binary width parameters f hf ?_
  intro x q
  simp only [f,query_eq,TMParse.number_unsigned,TMParse.rest_unsigned]

theorem subtract_uniform : Generation.Uniform parameters width
    (fun x => subtract (width x) (limit x)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append qft_uniform sweep_uniform)
    (TMAdjoint.uniform_dagger qft_uniform)

def core (x : ℕ) : Circuit (width x) :=
  subtract (width x) (limit x) ++ down (width x) ++ dagger (subtract (width x) (limit x)) ++
    dagger (down (width x))

theorem core_uniform : Generation.Uniform parameters width core :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append subtract_uniform down_uniform)
    (TMAdjoint.uniform_dagger subtract_uniform)) (TMAdjoint.uniform_dagger down_uniform)

theorem charged (x : ℕ) : width x ≤ (program x).length := by
  change x.unpair.1+1 ≤ (letter x.unpair.1 (limit x)).length
  rw [length_formula]
  omega

theorem uniform : Generation.Uniform parameters width program := by
  obtain ⟨T⟩ := matrices
  obtain ⟨y,hy,hc⟩ := (uniform_iff _ _).mp core_uniform
  have hw : Writes (charge parameters program) (query parameters) y := by
    refine hy.reindex id X ?_
    intro t
    rw [eval_X,charge,charge]
    have e : program t.1 = core t.1 ++ close t.1.unpair.1 (limit t.1) := rfl
    rw [e,List.length_append,id_eq]
    omega
  have hs := (close_fast T).apply (u:=argAt) (read program charged)
  apply (uniform_iff _ _).mpr
  refine ⟨_,hw.append hs,?_⟩
  intro t
  obtain ⟨xs,hx,ex⟩ := hc t
  obtain ⟨zs,hz,ez⟩ := close_stream T t.1.unpair.1 (limit t.1) t.2
  refine ⟨xs++zs,List.rel_append hx hz,?_⟩
  change y t ++ closeTape T (⟨t.1.unpair.1+1⟩,limit t.1,⟨t.2⟩) = _
  rw [ex,ez,List.flatten_append,List.append_assoc]

theorem inverse_uniform :
    Generation.Uniform parameters width (fun x => dagger (program x)) :=
  TMAdjoint.uniform_dagger uniform

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold Word
section

/-! # Ancilla-free parity on the actual ordered pair of words -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold
open Model Model.Generation Control GridTensorCore
open Hot (bankLayout bankLayout_at)
open HaarPair (PairSpace)
open scoped Classical
variable {k l b s j : ℕ}

def slotAt (b l : ℕ) (i : Fin k) := bankLayout (dataWires k l b) (.inl i)

def atSite (l b j : ℕ) (i : Fin k) := place (slotAt b l i) (letter b j)

def word (k l b j : ℕ) := (List.finRange k).flatMap (atSite l b j)

theorem slot_address (i : Fin k) (z : Fin (b+1)) :
    (slotAt b l i (.inl z)).val = z.val+(b+1)*i.val := by
  rw [slotAt,bankLayout_at]
  rfl

theorem word_length (k l b j : ℕ) : (word k l b j).length = k*(letter b j).length := by
  rw [word,List.length_flatMap]
  simp only [atSite,place_length]
  simp

theorem cost (k l b j : ℕ) (hb : 1 ≤ b) : (word k l b j).length ≤ parityCost k b := by
  rw [word_length,parityCost]
  exact Nat.mul_le_mul_left _ (letter_cost b j hb)

theorem sign_letter (e : s = 2^b) (h : j ≤ s) (v : Space (b+1)) (x : Bits (b+1)) :
    run (letter b j) v x = sign (inside h) (letterIndex e x) * v x := by
  have hj : j < 2^(b+1) := by
    have hs : 0 < s := by rw [e]; positivity
    rw [pow_succ,← e]
    omega
  rw [letter_action hj]
  simp only [sign,inside_range,letterIndex_val]
  by_cases ht : j ≤ BinaryQFT.number x <;>
    simp [ht,show (BinaryQFT.number x < j) ↔ ¬ j ≤ BinaryQFT.number x by omega]

theorem sign_site (e : s = 2^b) (h : j ≤ s) (i : Fin k)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (atSite l b j i) v x = sign (inside h) ((pairIndex k l e x).1 i) * v x := by
  let f := slotAt b l i
  have hx : (splitBits f x).2 = GridTensorCore.read (dataWires k l b) x (.inl i) := by
    funext u
    rw [splitBits_active,read_at]
    exact congrArg x (bankLayout_at _ _ _)
  have hv : split f v (splitBits f x).1 (splitBits f x).2 = v x := by
    rw [split_apply]
    exact congrArg v ((splitBits f).symm_apply_apply _)
  change run (place f (letter b j)) v x = _
  rw [run_place,extend_apply,sign_letter e h,hv,hx,pairIndex_left]

theorem sign_list (e : s = 2^b) (h : j ≤ s) (t : List (Fin k)) (ht : t.Nodup)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (t.flatMap (atSite l b j)) v x =
      (∏ i ∈ t.toFinset, sign (inside h) ((pairIndex k l e x).1 i)) * v x := by
  induction t generalizing v with
  | nil => simp [run]
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
    rw [List.flatMap_cons,run_append,ih ht,sign_site e h,List.toFinset_cons,
      Finset.prod_insert (by simpa using hi),mul_left_comm,← mul_assoc]

theorem word_run (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (v : PairSpace k l s) :
    run (word k l b j) (pairEncode k l e v.val) =
      pairEncode k l e (parity k l s (inside h) v).val := by
  have ha : (List.finRange k).toFinset = Finset.univ := by ext; simp
  apply PiLp.ext
  intro x
  rw [word,sign_list e h _ (List.nodup_finRange k),ha,pairEncode_apply,pairEncode_apply]
  obtain ⟨u,w⟩ := pairIndex k l e x
  exact (parity_read (inside h) v u w).symm

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold Request
section

/-! # The binary word request and the shared one-letter subroutine

When the first word is empty no letter circuit is requested at a large
width. The subroutine then receives the fixed pair (0,0), its records
are discarded, and the full width is still printed in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold.Parity
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_eq)
open EffectiveLibraryInteger (tuple)
open A2TM
open TMPlaceCore (fast_unsigned cat)
open Retained.Printer (binary request read_key)
open Polynomial (X eval_X)
open SKInput TMList

abbrev Input := ℕ × ℕ × ℕ × ℕ
def key (x : Input) := Nat.pair (Nat.pair x.1 x.2.1) (Nat.pair x.2.2.1 x.2.2.2)
def parse (u : ℕ) : Input :=
  (u.unpair.1.unpair.1,u.unpair.1.unpair.2,u.unpair.2.unpair.1,u.unpair.2.unpair.2)

theorem parse_key (x : Input) : parse (key x) = x := by simp [parse,key]

def tag : Input ↪ ℕ := ⟨key,Function.LeftInverse.injective parse_key⟩
def parameters := binary tag
def size (x : Input) := dataSize x.1 x.2.1 x.2.2.1
def program (x : Input) : Circuit (size x) := word x.1 x.2.1 x.2.2.1 x.2.2.2

def localKey (x : Input) := if x.1 = 0 then Nat.pair 0 0 else Nat.pair x.2.2.1 x.2.2.2
def localWidth (x : Input) := Threshold.width (localKey x)
def part (x : Input) : Circuit (localWidth x) := Threshold.program (localKey x)

theorem fast_parse : Fast parse := by
  have l := TMPair.unpair.comp TMPair.unpair.fst
  have r := TMPair.unpair.comp TMPair.unpair.snd
  exact l.fst.pair (l.snd.pair (r.fst.pair r.snd))

theorem fast_size : Fast size := by
  have h := fast_id (α:=Input)
  exact fmul (fadd h.fst h.snd.fst) (fadd h.snd.snd.fst (fast_const 1))

theorem fast_key : Fast localKey := by
  have h := fast_id (α:=Input)
  exact A2TM.choose (nat_eq.comp (h.fst.pair (fast_const 0))) (fast_const (Nat.pair 0 0))
    (pair_nat h.snd.snd.fst h.snd.snd.snd)

theorem part_uniform : Generation.Uniform parameters localWidth part := by
  let f := fun t => unsigned (localKey (parse (TMParse.number t))) ++ TMParse.rest t
  have hf : Poly f :=
    cat (fast_unsigned.comp (fast_key.comp (fast_parse.comp TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback Threshold.uniform localKey parameters f hf ?_
  intro x p
  change unsigned (localKey (parse (TMParse.number (query (binary tag) (x,p))))) ++
    TMParse.rest (query (binary tag) (x,p)) = _
  rw [Retained.Printer.request,TMParse.number_unsigned,TMParse.rest_unsigned,SmallEraseTM.query_eq]
  change unsigned (localKey (parse (key x))) ++ _ = unsigned (localKey x) ++ _
  rw [parse_key]

theorem length_bound (f : ℕ → ℕ → ℕ) (x : Input) :
    f (localKey x).unpair.1 (localKey x).unpair.2 ≤ x.1*f x.2.2.1 x.2.2.2 + f 0 0 := by
  rw [localKey]
  split
  · simp only [Nat.unpair_pair]; exact Nat.le_add_left _ _
  · simp only [Nat.unpair_pair]
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by assumption))).trans
      (Nat.le_add_right _ _)

theorem part_size (x : Input) : (part x).length ≤ (program x).length + (letter 0 0).length := by
  have h := length_bound (fun b j => (letter b j).length) x
  rw [← word_length] at h
  exact h

theorem count_bound (x : Input) : x.1 ≤ (program x).length := by
  change x.1 ≤ (word x.1 x.2.1 x.2.2.1 x.2.2.2).length
  rw [word_length]
  apply Nat.le_mul_of_pos_right
  rw [length_formula]
  omega

abbrev W := charge parameters program
abbrev Q := query parameters

theorem read_header : Writes W Q (fun t => code t.1) := by
  have h := fast_parse.apply (u:=fun t : Input × ℕ => key t.1) (read_key tag program)
  simp only [parse_key] at h
  exact h

theorem read_count : Writes W Q (fun t => code (Ix.mk t.1.1)) := by
  have hk := (fast_unsigned.comp (fast_id (α:=Input)).fst).apply
    (u:=fun t : Input × ℕ => t.1) read_header
  apply EffectiveLibraryArithmetic.decode (n:=fun t : Input × ℕ => t.1.1) hk X
  intro t
  rw [eval_X,W,charge]
  have := count_bound t.1
  omega

theorem read_rows : ∃ L : ∀ x, List (Slot (localWidth x)), (∀ x, (L x).map Slot.g = part x) ∧
    Writes W Q (fun t => code (TMAdjoint.rows (L t.1) t.2).2) := by
  obtain ⟨L,hL,hw⟩ := SKInput.input part part_uniform
  have hf : Writes W Q (fun t => description (L t.1) t.2) := by
    refine hw.reindex id (X+Polynomial.C (letter 0 0).length) ?_
    intro t
    rw [id_eq,Polynomial.eval_add,Polynomial.eval_C,eval_X,W,charge,charge]
    have h := part_size t.1
    omega
  have ht := TMParse.split_writes (N:=fun t : Input × ℕ => localWidth t.1)
    (fun t => L t.1) Prod.snd hf
  have hr : Writes W Q (fun t => code (TMAdjoint.rows (L t.1) t.2)) :=
    writes_congr ht (fun _ => TMAdjoint.code_rows _ _)
  exact ⟨L,hL,(fast_id (α:=ℕ × Rows TMAdjointGate.Entry)).snd.apply
    (u:=fun t : Input × ℕ => TMAdjoint.rows (L t.1) t.2) hr⟩

end FourierSchur.OriginalAlphabet.Threshold.Parity

end
end

-- Pulse Slot Copy
section

/-! Keep the signal in a second register through an arbitrary physical gate list.
The zero-work compression is exactly block diagonal, even for an approximate list. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot
open Model NandCompiler BitCircuit
open Control (flat place pack)
open PulseSparseBridge (coeff entry defect_square)
open scoped Classical InnerProductSpace
variable {n M s : ℕ}

theorem copy_selected (e : Fin s → Fin M) :
    ∃ C : Circuit (M+s), C.length ≤ s ∧ ∀ x : Bits M,
      run C (ket (join x (zeros s))) = ket (join x (x ∘ e)) := by
  obtain ⟨C,hC,g⟩ := (Bennett.physical_library (M+s)).copy
    (left M s ∘ e) (right M s) (right_inj M s) (fun i j => separate M s (e i) j)
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨y,hy,hr,hf⟩ := g (join x (zeros s))
  rw [hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [hf _ (fun j => (separate M s i j).symm),join_left,join_left]
  · intro i
    rw [hr,Function.comp_apply,join_left,join_right,join_right]
    exact Bool.false_xor _

theorem marked_element (V : Circuit M) (x y : Bits M) (a b : Bits s) :
    ⟪ket (join y b),run (place (flat M s) V) (ket (join x a))⟫_ℂ =
      if b = a then ⟪ket y,run V (ket x)⟫_ℂ else 0 := by
  have read {n : ℕ} (u : Bits n) (v : Space n) : ⟪ket u,v⟫_ℂ = v u := ExactThree.ket_inner _ _
  rw [read,read]
  change run _ (ket (pack (flat M s) a x)) (pack (flat M s) b y) = _
  rw [← Control.split_pack,Control.place_run,GridFlagAux.split_ket]
  split
  · rfl
  · rw [map_zero]; rfl

def protectedRow (e : Fin s → Fin M) (V : Circuit M) (W : Circuit (M+s)) : Prop :=
  ∀ x y : Bits M, ⟪ket (join y (zeros s)),run W (ket (join x (zeros s)))⟫_ℂ =
    if y ∘ e = x ∘ e then ⟪ket y,run V (ket x)⟫_ℂ else 0

theorem protect_row (e : Fin s → Fin M) (V : Circuit M) :
    ∃ W : Circuit (M+s), W.length ≤ V.length + 2*s ∧ protectedRow e V W := by
  obtain ⟨C,hC,g⟩ := copy_selected e
  refine ⟨C ++ place (flat M s) V ++ dagger C,?_,fun x y => ?_⟩
  · rw [append_cost,append_cost,dagger_cost,Control.place_length]
    omega
  rw [run_append,run_append,run_dagger,← LinearIsometryEquiv.inner_map_eq_flip,g,g]
  exact marked_element _ _ _ _ _

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Threshold Parity TM
section

/-! # Definition 2.1 for the parity conjugation in the contraction simulation

The threshold subroutine runs on each of the first word's consecutive
letter blocks. The same machine prints every active address and gate
matrix. The second word contributes width only. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Threshold.Parity
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryInteger (tuple)
open A2TM
open TMPlaceCore (fast_unsigned)
open SKInput TMList
open TMAdjointGate (Entry)
open SmallEraseTM (Stream)
open HaarPair (PairSpace)

abbrev Args := Ix × ℕ × Rows Entry
def addr (x : ℕ × ℕ) (i : ℕ) := i+(x.1+1)*x.2

def cell (b i : ℕ) (l : Rows Entry) :=
  l.vals.flatMap (fun e => Rewire.gateTape addr ((b,i),e))

def tape (x : Args) := (List.range x.1.val).flatMap (fun i => cell x.2.1 i x.2.2)

theorem cell_fast : Fast (fun x : (ℕ × ℕ) × Rows Entry => cell x.1.1 x.1.2 x.2) := by
  have h := fast_id (α:=(ℕ × ℕ) × ℕ)
  have ha : Fast (fun x : (ℕ × ℕ) × ℕ => addr x.1 x.2) :=
    fadd h.snd (fmul (fadd h.fst.fst (fast_const 1)) h.fst.snd)
  exact fast_emit (Rewire.fast_gate ha)

theorem tape_fast : Fast tape := by
  have hr := Small.of_fast (fast_id (α:=Args)).fst
  apply SmallEraseTM.fast_range hr (fun x i => cell x.2.1 i x.2.2)
  have h := fast_id (α:=Args × Ix)
  have hx : Fast (fun x : Args × Ix => ((x.1.2.1,x.2.val),x.1.2.2)) :=
    (h.fst.snd.fst.pair (Small.of_fast h.snd).binary).pair h.fst.snd.snd
  have he := cell_fast.comp hx
  simpa only using he

theorem cell_stream {b j m k : ℕ} (l : ℕ) (i : Fin k) (L : List (Slot m))
    (hm : m=b+1) (hL : HEq (L.map Slot.g) (letter b j)) (q : ℕ) :
    Stream q (atSite l b j i) (cell b i.val (TMAdjoint.rows L q).2) := by
  subst m
  have hc := eq_of_heq hL
  rw [atSite,← hc]
  refine ⟨L.map (fun s => Rewire.gateTape addr ((b,i.val),TMAdjoint.packet s q)),?_,?_⟩
  · exact Rewire.records (slotAt b l i) addr (b,i.val) (fun z => (slot_address i z).symm) L q
  · simp only [cell,TMAdjoint.rows,List.flatMap_def,List.map_map,Function.comp_def]

theorem stream (x : Input) (L : List (Slot (localWidth x))) (hL : L.map Slot.g = part x) (q : ℕ) :
    Stream q (program x) (tape (⟨x.1⟩,x.2.2.1,(TMAdjoint.rows L q).2)) := by
  change Stream q (word x.1 x.2.1 x.2.2.1 x.2.2.2)
    ((List.range x.1).flatMap (fun i => cell x.2.2.1 i (TMAdjoint.rows L q).2))
  rw [word]
  apply Hot.stream_range (m:=dataSize x.1 x.2.1 x.2.2.1)
  intro i
  have hk : x.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hm : localWidth x = x.2.2.1+1 := by
    simp only [localWidth,Threshold.width,localKey,if_neg hk,Nat.unpair_pair]
  apply cell_stream x.2.1 i L hm
  rw [hL]
  change HEq (letter (localKey x).unpair.1 (localKey x).unpair.2) (letter x.2.2.1 x.2.2.2)
  rw [localKey,if_neg hk,Nat.unpair_pair]

theorem uniform : Generation.Uniform parameters size program := by
  obtain ⟨L,hL,hr⟩ := read_rows
  have hb := (fast_id (α:=Input)).snd.snd.fst.apply (u:=fun t : Input × ℕ => t.1) read_header
  have hw := (fast_unsigned.comp fast_size).apply (u:=fun t : Input × ℕ => t.1) read_header
  have ht := tape_fast.apply (u:=fun t : Input × ℕ =>
    (Ix.mk t.1.1,t.1.2.2.1,(TMAdjoint.rows (L t.1) t.2).2)) (tuple read_count (tuple hb hr))
  apply (uniform_iff _ _).mpr
  refine ⟨_,hw.append ht,?_⟩
  intro t
  obtain ⟨ts,hs,he⟩ := stream t.1 (L t.1) (hL t.1) t.2
  exact ⟨ts,hs,congrArg (fun s => unsigned (size t.1) ++ s) he⟩

theorem inverse_uniform :
    Generation.Uniform parameters size (fun x => dagger (program x)) :=
  TMAdjoint.uniform_dagger uniform

theorem realization (k l : ℕ) {s b j : ℕ} (e : s=2^b) (h : j ≤ s) (hb : 1 ≤ b) :
    let c := program (k,l,b,j)
    c.length ≤ parityCost k b ∧ ∀ v : PairSpace k l s,
      run c (pairEncode k l e v.val) = pairEncode k l e (parity k l s (inside h) v).val :=
  ⟨cost k l b j hb,word_run k l e h⟩

end FourierSchur.OriginalAlphabet.Threshold.Parity

end
end

-- Pulse Slot Copy Entry
section

/-! Compression with the complete signal as a retained label. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot
open Model NandCompiler BitCircuit
open Control (flat place pack)
open PulseSparseBridge (coeff entry defect_square)
open scoped Classical InnerProductSpace
variable {n M s : ℕ}

variable {S R : Type} [Encoding S] [Encoding R]

def signalWire (h : width (S × R) ≤ M) : Fin (width S) → Fin M :=
  Fin.castLE ((Nat.le_add_right (width S) (width R)).trans h)

def padInput (_h : n ≤ M) (x : Bits n) : Bits M :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

theorem read_signal (h : width (S × R) ≤ M) (x : S × R) :
    padInput h (code x) ∘ signalWire h = code x.1 := by
  rcases x with ⟨a,b⟩
  funext i
  have hi : (signalWire h i).val < width (S × R) :=
    i.isLt.trans_le (Nat.le_add_right (width S) (width R))
  rw [Function.comp_apply,padInput,dif_pos hi,GridFlagAux.code_pair]
  exact Control.pack_left (flat (width S) (width R)) (code b) (code a) i

theorem copied_entry (h : width (S × R) ≤ M) (V : Circuit M)
    (W : Circuit (M+width S)) (hp : protectedRow (signalWire h) V W) (x y : S × R) :
    entry (h.trans (Nat.le_add_right _ _)) W x y =
      if y.1 = x.1 then entry h V x y else 0 := by
  unfold PulseSparseBridge.entry PulseSparseBridge.coeff
  rw [← ReachPad_comp h (Nat.le_add_right M (width S)) (ket (code y)),
    ← ReachPad_comp h (Nat.le_add_right M (width S)) (ket (code x)),ReachPad_add,
    ReachPad_ket h (code x),ReachPad_ket h (code y),clean_ket,clean_ket]
  refine (hp (padInput h (code x)) (padInput h (code y))).trans ?_
  rw [read_signal,read_signal]
  have ha : code y.1 = code x.1 ↔ y.1 = x.1 := Encoding.inj.eq_iff
  by_cases hy : y.1 = x.1
  · rw [if_pos (ha.mpr hy),if_pos hy]; rfl
  · rw [if_neg (mt ha.mp hy),if_neg hy]

theorem copied_sum {I J : Type} [Fintype I] [Fintype J] (h : width (S × R) ≤ M)
    (V : Circuit M) (W : Circuit (M+width S)) (hp : protectedRow (signalWire h) V W)
    (x : I → S × R) (y : J → S × R) (hx : ∀ i j, (y j).1 = (x i).1)
    (a : I → ℂ) (b : J → ℂ) :
    let u := ∑ i, a i • ket (code (x i))
    let v := ∑ j, b j • ket (code (y j))
    ‖PulseCompact.defect W (h.trans (Nat.le_add_right _ _)) u v‖ =
      ‖PulseCompact.defect V h u v‖ := by
  intro u v
  have he : coeff (h.trans (Nat.le_add_right _ _)) W u v = coeff h V u v := by
    simp only [coeff,u,v,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hh := copied_entry h V W hp (x i) (y j)
    rw [if_pos (hx i j)] at hh
    exact congrArg (fun z : ℂ => (starRingEnd ℂ) (b j) * z) hh
  nlinarith [defect_square (h.trans (Nat.le_add_right _ _)) W u v,defect_square h V u v,
    congrArg Complex.re he,norm_nonneg (PulseCompact.defect W (h.trans (Nat.le_add_right _ _)) u v),
    norm_nonneg (PulseCompact.defect V h u v)]
end FourierSchur.PulseSlot

end
end

-- Original Alphabet Opening Request
section

/-! # Opening subroutines on the five original size fields

The binary sizes are k, l, L, d, j. The padded alphabet width and the
length of the calibrated design walk are computed from L and d. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Opening
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters key parse parse_key parse_fast)
open Hot.Actual (pair_nat fast_bits fast_length fast_choices)
open TMPlaceCore (fast_unsigned cat)
open Retained.Printer (binary request read_key)
open RationalPair (library)
open PaddedPhysical (countPower)
open Control (flat place)

def b (x : Input) := HaarFinalParam.bits x.2.2.1 countPower x.2.2.2.1
def n (a : ℝ) (x : Input) := library.length x.2.2.1 x.2.2.2.1 a
def label (x : Input) : Threshold.Parity.Input := (x.1,x.2.1,b x,x.2.2.2.2)
def setup (dual : Bool) (x : Input) : Hot.Basis.Input :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,dual)

def data (x : Input) := dataSize x.1 x.2.1 (b x)
def seed (a : ℝ) (x : Input) := n a x * library.choices (b x)
def width (a : ℝ) (x : Input) := data x + seed a x

def signGates (x : Input) : Circuit (data x) := Threshold.Parity.program (label x)
def signBlock (a : ℝ) (x : Input) : Circuit (width a x) :=
  place (flat (data x) (seed a x)) (signGates x)

def openGates (a : ℝ) (dual : Bool) (x : Input) : Circuit (width a x) :=
  Hot.Actual.gates a (setup dual x)

theorem fast_b : Fast b := by
  have h := fast_id (α:=Input)
  exact fast_bits countPower h.snd.snd.fst h.snd.snd.snd.fst

theorem fast_n (a : ℝ) : Fast (n a) := by
  have h := fast_id (α:=Input)
  exact fast_length a h.snd.snd.fst h.snd.snd.snd.fst

theorem fast_label : Fast label := by
  have h := fast_id (α:=Input)
  exact h.fst.pair (h.snd.fst.pair (fast_b.pair h.snd.snd.snd.snd))

theorem fast_setup (dual : Bool) : Fast (setup dual) := by
  have h := fast_id (α:=Input)
  exact h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair (h.snd.snd.snd.fst.pair (fast_const dual))))

theorem fast_width (a : ℝ) : Fast (width a) := by
  have hd : Fast data := Threshold.Parity.fast_size.comp fast_label
  exact GridPrinter.fadd hd (GridPrinter.fmul (fast_n a) (fast_choices fast_b))

theorem fast_local : Fast Threshold.Parity.key := by
  have h := fast_id (α:=Threshold.Parity.Input)
  exact pair_nat (pair_nat h.fst h.snd.fst) (pair_nat h.snd.snd.fst h.snd.snd.snd)

theorem sign_uniform : Generation.Uniform parameters data signGates := by
  let f := fun t => unsigned (Threshold.Parity.key (label (parse (TMParse.number t)))) ++ TMParse.rest t
  have hf : Poly f :=
    cat (fast_unsigned.comp (fast_local.comp (fast_label.comp (parse_fast.comp TMParse.number_fast))))
      TMParse.rest_fast
  refine uniform_pullback Threshold.Parity.uniform label parameters f hf ?_
  intro x p
  unfold f parameters Threshold.Parity.parameters
  rw [request,TMParse.number_unsigned,TMParse.rest_unsigned,request]
  change unsigned (Threshold.Parity.key (label (parse (key x)))) ++ _ =
    unsigned (Threshold.Parity.key (label x)) ++ _
  rw [parse_key]

theorem read_input : Writes (charge parameters signGates) (query parameters) (fun t => code t.1) := by
  have h := parse_fast.apply (u:=fun t : Input × ℕ => key t.1)
    (read_key GridPrinter.Request.tag signGates)
  simp only [parse_key] at h
  exact h

theorem block_uniform (a : ℝ) : Generation.Uniform parameters (width a) (signBlock a) :=
  Rewire.uniform (M:=width a) sign_uniform (fun x => flat (data x) (seed a x)) id read_input
    _ (fast_width a) (fun _ => rfl) (fun _ i => i) (fast_id (α:=Input × ℕ)).snd
    (fun _ _ => rfl)

theorem open_uniform (a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (width a) (openGates a dual) := by
  let f := fun t => unsigned (Hot.Basis.toNum (setup dual (parse (TMParse.number t)))) ++ TMParse.rest t
  have hf : Poly f := cat (fast_unsigned.comp (Hot.Actual.fast_toNum.comp
    ((fast_setup dual).comp (parse_fast.comp TMParse.number_fast)))) TMParse.rest_fast
  refine uniform_pullback (Hot.Actual.uniform a) (setup dual) parameters f hf ?_
  intro x p
  change f (query parameters (x,p)) = Hot.Basis.Query (setup dual x,p)
  unfold f parameters
  rw [request,TMParse.number_unsigned,TMParse.rest_unsigned,Hot.Basis.query_eq]
  change unsigned (Hot.Basis.toNum (setup dual (parse (key x)))) ++ _ =
    unsigned (Hot.Basis.toNum (setup dual x)) ++ _
  rw [parse_key]

end FourierSchur.OriginalAlphabet.Opening

end
end

-- Pulse Slot Copy Faithful
section

/-! A single copied signal register suffices for every admissible row of a pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot
open Model NandCompiler BitCircuit
open Control (flat place pack)
open PulseSparseBridge (coeff entry defect_square)
open scoped Classical InnerProductSpace
variable {n M s : ℕ}

open PulseCompact RoutingRecord
variable {K k l p w m b N κ τ d u r : ℕ}

theorem copied_start (h : width (Port d u r b κ τ) ≤ M) (V : Circuit M)
    (W : Circuit (M+width (Signals r κ τ))) (hp : protectedRow (signalWire h) V W)
    (x y : Slice K d r κ τ) (he : x.control = y.control) (hu : 2*r ≤ u) (hu' : 0 < u) :
    ‖defect W (h.trans (Nat.le_add_right _ _)) (x.start b hu hu') (y.start b hu hu')‖ =
      ‖defect V h (x.start b hu hu') (y.start b hu hu')‖ := by
  apply copied_sum h V W hp (fun i => ports ((x.row i).src b hu hu'))
    (fun j => ports ((y.row j).src b hu hu')) _ (branch b x.values x.label)
    (branch b y.values y.label)
  intro i j
  change (y.control.1.2,y.control.2) = (x.control.1.2,x.control.2)
  rw [he]

theorem protected_faithful (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) :
    ∃ W : Circuit (M+width (Signals (2^w) κ τ)),
      W.length ≤ V.length + 2*width (Signals (2^w) κ τ) ∧
      protectedRow (signalWire e) V W ∧
      faithful hr hb h U (e.trans (Nat.le_add_right _ _)) W := by
  obtain ⟨W,hW,hp⟩ := protect_row (signalWire e) V
  refine ⟨W,hW,hp,fun x y hx hy he => ?_⟩
  exact (copied_start e V W hp x y he (cap_letters w) (by positivity)).trans
    (hf x y hx hy he)
end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Frame
section

/-! # Spectator test without any sparse tables or row numbers -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (Frame occupied blocked selected opened opened_rep visible rows
  key key_inj selected_iff Requests Modes)
open PulseSparsePlace (wired Spare signal read)
open PulseSlot (Header)
open PulseRoute (Source slots slots_iff slots_complete packed mask spill body)
variable {p m k l K B κ τ u : ℕ}

def saved (B : ℕ) (q : Requests p K) (x : Source p 0 k) (i : Fin k) : Word 1 :=
  if mask x i ∈ occupied q ∧ (packed (mask x i) x).1.card ≤ B then 0 else body (x i)

theorem saved_eq (B : ℕ) (z : Frame p u m K) (hz : blocked z = false) (x : Source p 0 k) :
    spill B (slots z) x = saved B z.q x := by
  funext i
  rw [saved]
  split
  next h =>
    obtain ⟨t,ht,_⟩ := slots_complete z hz _ h.1
    exact PulseRoute.no_spill _ (PulseRoute.slots_unique z) x t i ht h.2
  next h =>
    have hn : (PulseRoute.back B (slots z) x i).1 ≠ true := by
      rw [Ne,PulseRoute.flag_iff]
      rintro ⟨j,hj⟩
      obtain ⟨⟨s,j⟩,rfl⟩ := finProdFinEquiv.surjective j
      rw [PulseRoute.cells_at] at hj
      obtain ⟨hs,hl,_⟩ := (PulseRoute.destination_iff _ _ _ _ _).mp hj.symm
      refine h ⟨?_,?_⟩
      · obtain ⟨hf,hk⟩ := (slots_iff _ _ _).mp hs
        obtain ⟨_,a,ha,he⟩ := (selected_iff _ _).mp hf
        exact key_inj (he.symm.trans hk) ▸ ha
      · exact (PulseRoute.length_exact _ (PulseRoute.slots_unique z) x _ _ hs).ge.trans hl
    exact if_neg hn

theorem passive_rows {z w : Frame p u m K} (hz : blocked z = false) (hv : visible z = visible w)
    (ho : ∀ a, a ∉ occupied z.q → z.x a = w.x a) (t : Fin m) (ht : selected z t = false) :
    (opened z).2.1 t = (opened w).2.1 t := by
  change rows m z.x (visible z) t = rows m w.x (visible w) t
  rw [← hv]
  unfold rows
  split
  next h =>
    let a := (visible z).orderEmbOfFin rfl ⟨t.val,h⟩
    have ha : a ∉ occupied z.q := by
      intro he
      have hk : ((opened z).2.1 t).1 = key a := by
        change (rows m z.x (visible z) t).1 = _
        rw [rows,dif_pos h]
      exact Bool.false_ne_true (ht.symm.trans ((selected_iff _ _).mpr ⟨hz,a,he,hk⟩))
    exact Prod.ext rfl (ho a ha)
  · rfl

theorem opened_keys {z w : Frame p u m K} (hv : visible z = visible w) :
    (fun t => ((opened z).2.1 t).1) = (fun t => ((opened w).2.1 t).1) := by
  funext t
  change (rows m z.x (visible z) t).1 = (rows m w.x (visible w) t).1
  rw [hv]
  unfold rows
  split <;> rfl

def Compatible (B : ℕ) (q : Requests p K) (z w : Modes p u) (x y : Source p 0 k) : Prop :=
  (∀ a, a ∉ occupied q → z a = w a) ∧ mask x = mask y ∧ saved B q x = saved B q y

theorem frame_iff (B : ℕ) (c d : Header τ) (z w : Frame p (4*κ) m K)
    (v v' : Spare p l) (x y : Source p 0 k) (hz : blocked z = false)
    (hq : mask x = mask y → z.q = w.q) :
    Agree (wired B c z v x) (wired B d w v' y) ↔
      c = d ∧ v = v' ∧ Compatible B z.q z.x w.x x y := by
  constructor
  · intro ha
    have ho := outside ha
    have hm : mask x = mask y :=
      funext fun i => congrArg (fun a => (a.2.2.2 i).1) ha.1
    have hq' := hq hm
    obtain ⟨hw,_,_,_⟩ := PulseRoute.slots_stable hq' hz ho
    refine ⟨congrArg (fun a => a.1.2.1) ha.1,congrArg (fun a => a.2.1) ha.1,ho,hm,?_⟩
    calc
      saved B z.q x = spill B (slots z) x := (saved_eq _ _ hz _).symm
      _ = spill B (slots w) y := funext fun i => congrArg (fun a => (a.2.2.2 i).2.2) ha.1
      _ = saved B z.q y := (saved_eq _ _ hw _).trans (by rw [hq'])
  · rintro ⟨rfl,rfl,ho,hm,hs⟩
    have hq' := hq hm
    obtain ⟨hw,hv,hf,hr⟩ := PulseRoute.slots_stable hq' hz ho
    have hp := (PulseRoute.mask_congr B (slots z) hm).1
    have hb : spill B (slots z) x = spill B (slots w) y := by
      rw [saved_eq _ _ hz,saved_eq _ _ hw,hs,hq']
    refine ⟨Prod.ext (Prod.ext hf (Prod.ext rfl (Prod.ext (hz.trans hw.symm) (opened_keys hv))))
      (Prod.ext rfl ?_),?_⟩
    · change (PulseRoute.bank B (slots z) x).1 = (PulseRoute.bank B (slots w) y).1
      rw [hr] at hp hb ⊢
      simp only [PulseRoute.bank,hp,hm,hb]
    · intro t ht
      change selected z t = false at ht
      have h₁ : slots z t = none := by simp [slots,ht]
      have h₂ : slots w t = none := by rw [← hr,h₁]
      refine Prod.ext (congrArg (signal c) (congrArg Prod.snd (passive_rows hz hv ho t ht))) ?_
      exact (PulseRoute.sparse_none B z x t h₁).trans (PulseRoute.sparse_none B w y t h₂).symm

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Opening Combined TM
section

/-! # The actual signed preparation and its uncomputation

The four fixed choices of parity and orientation share a single size
encoding. There is no additional qubit for the threshold comparison,
and no unaccounted global phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Opening
open Model Model.Generation
open GridPrinter.Request (Input parameters)
open RationalPair (library)
open PaddedPhysical (countPower)
open HaarPair (PairSpace)
open Control (run_place flat)
open VacuumGrid (walkPrice)
variable {k l j L d s : ℕ}

def gates (a : ℝ) (dual flip : Bool) (x : Input) : Circuit (width a x) :=
  if flip then signBlock a x ++ openGates a dual x else openGates a dual x

theorem uniform (a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (width a) (gates a dual flip) := by
  cases flip
  · exact open_uniform a dual
  · exact TMAdjoint.uniform_append (block_uniform a) (open_uniform a dual)

theorem inverse_uniform (a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (width a) (fun x => dagger (gates a dual flip x)) :=
  TMAdjoint.uniform_dagger (uniform a dual flip)

theorem charge (a : ℝ) (dual flip : Bool) (x : Input) (hb : 1 ≤ b x) :
    (gates a dual flip x).length ≤
      (if flip then parityCost x.1 (b x) else 0) +
        walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a := by
  have ho : (openGates a dual x).length = walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a :=
    Hot.Actual.length a (setup dual x)
  cases flip
  · simp only [gates,Bool.false_eq_true,if_false,zero_add,ho,le_refl]
  · have h : (signBlock a x).length ≤ parityCost x.1 (b x) := by
      erw [signBlock,Control.place_length]
      exact Threshold.cost x.1 x.2.1 (b x) x.2.2.2.2 hb
    simp only [gates,if_true,List.length_append,ho]
    exact Nat.add_le_add_right h _

def dressed (h : j ≤ s) (flip : Bool) (v : PairSpace k l s) :=
  if flip then parity k l s (inside h) v else v

theorem prepare_reset (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (h : j ≤ s) (a : ℝ) (dual flip : Bool) (v : PairSpace k l s) :
    let x := (k,l,L,d,j)
    let D := library.sampler e hL a
    let start := clean _ (seed a x) (pairEncode k l e v.val)
    let target := packets e (Hot.key e hL a) (seededData dual D (dressed h flip v))
    let C := gates a dual flip x
    run C start = target ∧ run (dagger C) target = start := by
  intro x D start target C
  have h₁ : run C start = target := by
    have ho := (Hot.Actual.prepare_reset k l dual e hL a (dressed h flip v)).1
    refine Eq.trans ?_ ho
    unfold C gates start
    cases flip
    · rfl
    · erw [if_pos rfl,run_append,signBlock,run_place]
      have hs := Threshold.word_run k l e h v
      change run (openGates a dual x)
        (extend finSumFinEquiv (run (Threshold.word k l (HaarFinalParam.bits L countPower d) j))
          (clean _ (seed a x) (pairEncode k l e v.val))) = _
      erw [extend_clean,hs]
      rfl
  exact ⟨h₁,by erw [← h₁,run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.OriginalAlphabet.Opening

end
end

-- Pulse Slot Sparse Elements
section

/-! Exact compressed coefficients with front spectators and rear scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot
open Model NandCompiler BitCircuit
open Control (flat place pack)
open PulseSparseBridge (coeff entry defect_square)
open scoped Classical InnerProductSpace
variable {n M s : ℕ}
open PulseCompact (concat beside defect)
open PulseSparsePlace (tailBits)
open PulseSparseBridge (transfer)
open ShuffleLift (slot)
open GridFlagAux (turn)
variable {m N a : ℕ}

theorem tail_clean (h : n+a = N) (x : Bits n) :
    ReachPad (show n ≤ N by omega) (ket x) = ket (tailBits h x (zeros a)) := by
  subst N
  rw [ReachPad_add,clean_ket]
  rfl

theorem one_transfer {S R : Type} [Encoding S] [Encoding R] (e : width (S × R) ≤ M)
    (V : Circuit M) (x y : S × R) :
    transfer e V [(x,y)] (zeros _) (zeros _) = entry e V x y := by
  rw [transfer,Finset.sum_eq_single (zeros _)]
  · rw [transfer,if_pos rfl,mul_one,entry,coeff,tail_clean (Nat.add_sub_of_le e) (code x),
      tail_clean (Nat.add_sub_of_le e) (code y)]
    exact (ExactThree.ket_inner _ _).symm
  · intro z _ hz
    rw [transfer,if_neg (Ne.symm hz),mul_zero]
  · simp

theorem slot_cross (e : Model.Layout N n a) (r s : Bits a) (v w : Space n) :
    ⟪slot e r v,slot e s w⟫_ℂ = if r = s then ⟪v,w⟫_ℂ else 0 := by
  by_cases he : r = s
  · subst s
    rw [if_pos rfl,LinearIsometry.inner_map_map]
  rw [if_neg he,← (split e).inner_map_map,PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [ShuffleLift.slot_block,ShuffleLift.slot_block]
  by_cases ht : t = r
  · subst t
    rw [if_neg he,inner_zero_right]
  rw [if_neg ht,inner_zero_left]

theorem front_coeff (e : n ≤ M) (V : Circuit M) (x y : Bits n) (r s : Bits m) :
    coeff (Nat.add_le_add_left e m) (beside m V) (ket (concat r x)) (ket (concat s y)) =
      if s = r then coeff e V (ket x) (ket y) else 0 := by
  have hf (i : Bits m) (j : Bits n) :
      ket (concat i j) = slot (turn (flat m n)) i (ket j) := by
    rw [ShuffleLift.slot_ket,GridFlagAux.pack_turn]; rfl
  rw [hf,hf,coeff,Reach.pad_front,Reach.pad_front,beside,ShuffleLift.slot_run,slot_cross]
  rfl

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Dense
section

/-!
# Full logical kernel of a pulse in the occupation basis

The definition uses every logical oscillator and has no table, truncation, or
overflow case. It projects out the physical work bits only at the two ends.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (Frame Requests Modes request occupied support acquired domain_le blocked domain)
open PulseSparsePlace (wired Spare rowWidth)
open PulseSlot (Header)
open PulseRoute (Source mask)
variable {p m k l K B κ τ M : ℕ}

theorem request_eq {x y : Source p 0 k} (K : ℕ) (h : mask x = mask y) :
    request K x = request K y := by
  funext i
  unfold request
  split
  next hv => exact congrArg some (congrFun h ⟨i.val,hv⟩)
  · rfl

def rowKernel (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) (z w : Modes p (4*κ)) (x y : Source p 0 k) : ℂ :=
  if Compatible B (request K x) z w x y then
    transfer h U ((addresses (request K x)).map fun a =>
      (addressPort m B c z x a,addressPort m B c w y a)) (zeros _) (zeros _)
  else 0

theorem logical (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) (q r : Frame p (4*κ) m K) (v w : Spare p l) (x y : Source p 0 k)
    (hz : blocked q = false) (hx : q.q = request K x) (hy : r.q = request K y) :
    formula h U (wired B c q v x) (wired B c r w y) =
      if v = w then rowKernel K h U c q.x r.x x y else 0 := by
  have ht : mask x = mask y → q.q = r.q :=
    fun hm => hx.trans ((request_eq K hm).trans hy.symm)
  unfold formula
  rw [frame_iff B c c q r v w x y hz ht, hx, and_iff_right rfl]
  by_cases he : v = w
  · rw [if_pos he, and_iff_right he,rowKernel]
    by_cases ha : Compatible B (request K x) q.x r.x x y
    · have ho : ∀ a, a ∉ occupied q.q → q.x a = r.x a := hx.symm ▸ ha.1
      have hs := (PulseRoute.slots_stable (ht ha.2.1) hz ho).2.2.2
      rw [if_pos ha,if_pos ha,trace_ordered _ _ _ _ _ _ _ _ _ hz hs,hx]
    · rw [if_neg ha,if_neg ha]
  · rw [if_neg he,if_neg (fun hc => he hc.1)]

abbrev Dense (p k l κ : ℕ) :=
  Modes p (4*κ) × HaarTail.PairWords k l (2^p) 1

def ordinary (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) (i j : Dense p k l κ) : ℂ :=
  if i.2.2 = j.2.2 then rowKernel K h U c i.1 j.1 i.2.1 j.2.1 else 0

def other (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) (i j : Dense p k l κ) : ℂ :=
  if i.2.1 = j.2.1 then rowKernel K h U c i.1 j.1 i.2.2 j.2.2 else 0

def Growth (K : ℕ) (A : Dense p k l κ → Dense p k l κ → ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → (support j.1).card ≤ (support i.1).card + K

theorem row_growth (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) (z w : Modes p (4*κ)) (x y : Source p 0 k)
    (ha : rowKernel K h U c z w x y ≠ 0) :
    (support w).card ≤ (support z).card + K := by
  have hs : Compatible B (request K x) z w x y := by
    by_contra hn
    exact ha (if_neg hn)
  exact (Finset.card_le_card (acquired _ _ _ hs.1)).trans (domain_le _ _)

theorem ordinary_growth (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) : Growth K (ordinary p l K h U c) := by
  intro i j he
  unfold ordinary at he
  split at he
  · exact row_growth _ _ _ _ _ _ _ _ he
  · contradiction

theorem other_growth (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) : Growth K (other p k K h U c) := by
  intro i j he
  unfold other at he
  split at he
  · exact row_growth _ _ _ _ _ _ _ _ he
  · contradiction

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Raw Shuffle
section

/-! # Static permutation for zero-extending a binary word

The data arrive in consecutive little-endian blocks. Unused high bits
come from a single clean tail. No state-dependent wire address or
externally supplied permutation enters this construction. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RawShuffle
open Model Control PulseRoutePlace
variable {m n u v a N : ℕ}

def separate (m : ℕ) (h : u+v = n) : Fin (m*n) ≃ Fin (m*u + m*v) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin m))
    ((finCongr h.symm).trans finSumFinEquiv.symm)).trans
    ((Equiv.prodSumDistrib _ _ _).trans ((Equiv.sumCongr finProdFinEquiv
      finProdFinEquiv).trans finSumFinEquiv)))

theorem left (h : u+v = n) (i : Fin m) (q : Fin u) :
    separate m h (finProdFinEquiv (i,finCongr h (Fin.castAdd v q))) =
      Fin.castAdd (m*v) (finProdFinEquiv (i,q)) := by
  simp [separate]

theorem right (h : u+v = n) (i : Fin m) (q : Fin v) :
    separate m h (finProdFinEquiv (i,finCongr h (Fin.natAdd u q))) =
      Fin.natAdd (m*u) (finProdFinEquiv (i,q)) := by
  simp [separate]

def address (m n u v q : ℕ) : ℕ :=
  if q < m*n then
    if q%n < u then q%n + u*(q/n)
    else m*u + ((q%n-u)+v*(q/n))
  else q

theorem inside (h : u+v = n) (i : Fin (m*n)) :
    address m n u v i.val = (separate m h i).val := by
  unfold address
  rw [if_pos i.isLt]
  let t := finProdFinEquiv.symm i
  have hx : i.val%n = t.2.val := rfl
  have hy : i.val/n = t.1.val := rfl
  rw [hx,hy]
  have eq : i = finProdFinEquiv (t.1,t.2) :=
    (finProdFinEquiv.apply_symm_apply i).symm
  rw [eq]
  generalize t.1 = p
  generalize t.2 = q
  obtain ⟨y,rfl⟩ := (finCongr h).surjective q
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective y
  cases z with
  | inl j =>
    change (if j.val < u then _ else _) =
      (separate m h (finProdFinEquiv (p,finCongr h (Fin.castAdd v j)))).val
    rw [if_pos j.isLt,left]
    rfl
  | inr j =>
    change (if u+j.val < u then (u+j.val)+u*p.val else
      m*u + (((u+j.val)-u)+v*p.val)) =
      (separate m h (finProdFinEquiv (p,finCongr h (Fin.natAdd u j)))).val
    rw [if_neg (by omega),Nat.add_sub_cancel_left,right]
    rfl

theorem plus (h : u+v = n) : m*u + m*v = m*n := by rw [← Nat.mul_add,h]

def wires (m a : ℕ) (h : u+v = n) : Equiv.Perm (Fin (m*n+a)) :=
  padWires (separate m h) a rfl (congrArg (· + a) (plus h))

theorem wires_address (h : u+v = n) (i : Fin (m*n+a)) :
    address m n u v i.val = (wires m a h i).val := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    have hw : (wires m a h (Fin.castAdd a j)).val = (separate m h j).val := by
      simp [wires,padWires,liftWires]
    exact (inside h j).trans hw.symm
  | inr j =>
    have hw : (wires m a h (Fin.natAdd (m*n) j)).val = m*u + m*v + j.val := by
      simp [wires,padWires,liftWires]
      exact (plus h).symm
    change address m n u v (m*n+j.val) = (wires m a h (Fin.natAdd (m*n) j)).val
    rw [hw,plus h,address,if_neg (by omega)]

def layout (e : Equiv.Perm (Fin N)) : Layout N N 0 :=
  (Equiv.sumEmpty _ _).trans e

theorem place_eq (e : Equiv.Perm (Fin N)) (C : Circuit N) :
    place (layout e) C = relabel e C := by
  unfold place relabel
  refine List.map_congr_left ?_
  intro g _
  have hw : nest (layout e) g.wires = g.wires.trans e := by
    apply Equiv.ext
    intro i
    cases i with
    | inl i => rfl
    | inr i =>
      change nest (layout e) g.wires (.inr (Fin.castAdd 0 i)) = _
      have h : finSumFinEquiv.symm (Fin.castAdd 0 i) = (.inl i : Fin g.inactive ⊕ Fin 0) :=
        finSumFinEquiv.symm_apply_apply (.inl i)
      simp only [nest,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,h]
      rfl
  unfold placeGate onGate
  rw [hw]
  rfl

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Slot Sparse Sum
section

/-! Comparison lemma for skipping fixed points, permitting leakage in the
unskipped implementation. No work register is discarded. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot
open Model NandCompiler BitCircuit
open Control (flat place pack)
open PulseSparseBridge (coeff entry defect_square)
open scoped Classical InnerProductSpace
variable {n M s : ℕ}
open PulseCompact (concat beside defect)
open PulseSparsePlace (tailBits)
open PulseSparseBridge (transfer)
open ShuffleLift (slot)
open GridFlagAux (turn)
variable {m N a : ℕ}
variable {I : Type} [Fintype I]

def ketSum (f : I → Bits n) (x : I → ℂ) : Space n := ∑ i, x i • ket (f i)

theorem ketSum_sq {f : I → Bits n} (hf : Function.Injective f) (x : I → ℂ) :
    ‖ketSum f x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [ketSum,UniformDigit.pythagoras]
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul,show ‖ket (f i)‖ = 1 from ExactThree.ket_norm _,mul_one]
  · intro i j hij
    rw [inner_smul_left,inner_smul_right,show ⟪ket (f i),ket (f j)⟫_ℂ =
      ket (f j) (f i) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,hf.ne hij]

theorem ketSum_coeff (e : n ≤ N) (U : Circuit N) (f : I → Bits n) (x y : I → ℂ) :
    (coeff e U (ketSum f x) (ketSum f y)).re =
      ∑ j, ∑ i, (star (y j) * (x i * coeff e U (ket (f i)) (ket (f j)))).re := by
  rw [coeff,ketSum,ketSum,map_sum,map_sum,map_sum,sum_inner,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right]
  rfl

theorem kept_bound (h : n ≤ N) (e : m ≤ M) (U : Circuit N) (V : Circuit M)
    (u : Bits n) (v : Bits m) (z : ℂ) (hh : run U (ReachPad h (ket u)) = ReachPad h (ket u)) :
    (star z * (z * coeff e V (ket v) (ket v))).re ≤
      (star z * (z * coeff h U (ket u) (ket u))).re := by
  have scale {r R : ℕ} (a : r ≤ R) (W : Circuit R) (x : Bits r) :
      star z * (z * coeff a W (ket x) (ket x)) = coeff a W (z • ket x) (z • ket x) := by
    rw [coeff,coeff,map_smul,map_smul,inner_smul_left,inner_smul_right]
    rfl
  rw [scale,scale]
  have hu : defect U h (z • ket u) (z • ket u) = 0 := by
    rw [defect,map_smul,map_smul,hh,sub_self]
  have ha := defect_square h U (z • ket u) (z • ket u)
  have hb := defect_square e V (z • ket v) (z • ket v)
  rw [hu,norm_zero,norm_smul,show ‖ket u‖ = 1 from ExactThree.ket_norm _] at ha
  rw [norm_smul,show ‖ket v‖ = 1 from ExactThree.ket_norm _] at hb
  linarith [sq_nonneg ‖defect V e (z • ket v) (z • ket v)‖]

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Code
section

/-! # A common physical code for both orientations of every pulse -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open RoutingCircuit
open PulseSparse (Frame occupied blocked support rows domain_le frame)
open PulseSparsePlace (Executes SameError start Input rowWidth first second first_wired second_wired Raw)
open PulseSlot (Header)
variable {p m k l K B κ τ M N : ℕ}

abbrev Basis (p m k l κ : ℕ) :=
  PulseSparse.Table p (4*κ) m × HaarTail.PairWords k l (2^p) 1

def fits (m : ℕ) (i : Dense p k l κ) := (support i.1).card ≤ m

def compress (m : ℕ) (i : Dense p k l κ) : Basis p m k l κ :=
  (rows m i.1 (support i.1),i.2)

def preset (c : Header τ) (side : Bool) (a : Basis p m k l κ) : Raw p m k l κ τ :=
  (c,a.1,side,a.2)

def actual (c : Header τ) (side : Bool) (i : Dense p k l κ) (hi : fits m i) :
    Input p m k l κ τ := (c,⟨i.1,(side,i.2),hi⟩)

theorem start_eq (c : Header τ) (side : Bool) (i : Dense p k l κ) (hi : fits m i) :
    start (actual c side i hi) = preset c side (compress m i) := rfl

theorem compress_inj {i j : Dense p k l κ} (hi : fits m i) (hj : fits m j)
    (he : compress m i = compress m j) : i = j := by
  let c : Header 0 := (false,false,false,false,0)
  have hn := congrArg (preset c false) he
  rw [← start_eq c false i hi,← start_eq c false j hj] at hn
  have hs := PulseSparse.src_inj (congrArg Prod.snd hn)
  exact Prod.ext (congrArg PulseSparse.Carrier.x hs)
    (congrArg (fun a => a.data.2) hs)

theorem no_overflow (c : Header τ) (side : Bool) (i : Dense p k l κ) (hi : fits m i)
    (hc : (support i.1).card + K ≤ m) :
    blocked (frame K (actual c side i hi).2) = false := by
  apply decide_eq_false
  exact Nat.not_lt.mpr ((domain_le _ _).trans hc)

def setupPrice (p m k l κ τ : ℕ) :=
  192*(2+(0+(2+0))+0) + 3*(width (Basis p m k l κ) + width (Raw p m k l κ τ))

theorem setup (p m k l κ : ℕ) (c : Header τ) (side : Bool) :
    Reach (fun i : Basis p m k l κ => ket (code i))
      (fun i => ket (code (preset c side i))) (setupPrice p m k l κ τ) := by
  let u := fun a : Basis p m k l κ => a
  let v := preset (p:=p) (m:=m) (k:=k) (l:=l) (κ:=κ) c side
  have hf : From u v (2+(0+(2+0))) :=
    (PulseSparse.constant u c).pair ((From.self u).fst.pair
      ((PulseSparse.constant u side).pair (From.self u).snd))
  have hb : From v u 0 := (From.self v).snd.fst.pair (From.self v).snd.snd.snd
  exact Reach.of_from hf hb

def Represents (m K : ℕ) (A : Dense p k l κ → Dense p k l κ → ℂ)
    (e : width (Basis p m k l κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ i j, (support i.1).card + K ≤ m → fits m j →
    entry e C (compress m i) (compress m j) = A i j

theorem raw_first {h : rowWidth k m B κ τ ≤ M} {U : Circuit M}
    {e : width (Raw p m k l κ τ) ≤ N} {C : Circuit N}
    (hc : Executes (start (p:=p) (k:=k) (l:=l)) (first K B) h U e C)
    (c : Header τ) (i j : Dense p k l κ) (hi : (support i.1).card + K ≤ m) (hj : fits m j) :
    entry e C (preset c false (compress m i)) (preset c false (compress m j)) =
      ordinary p l K h U c i j := by
  have hs : fits m i := (Nat.le_add_right _ _).trans hi
  rw [← start_eq _ _ _ hs,← start_eq _ _ _ hj,compiled hc,first_wired,first_wired]
  simpa only [ordinary,actual,frame,Prod.mk.injEq,true_and] using
    logical K h U c (frame K (actual c false i hs).2) (frame K (actual c false j hj).2)
      (false,i.2.2) (false,j.2.2) i.2.1 j.2.1 (no_overflow c false i hs hi) rfl rfl

theorem raw_second {h : rowWidth l m B κ τ ≤ M} {U : Circuit M}
    {e : width (Raw p m k l κ τ) ≤ N} {C : Circuit N}
    (hc : Executes (start (p:=p) (k:=k) (l:=l)) (second K B) h U e C)
    (c : Header τ) (i j : Dense p k l κ) (hi : (support i.1).card + K ≤ m) (hj : fits m j) :
    entry e C (preset c true (compress m i)) (preset c true (compress m j)) =
      other p k K h U c i j := by
  have hs : fits m i := (Nat.le_add_right _ _).trans hi
  rw [← start_eq _ _ _ hs,← start_eq _ _ _ hj,compiled hc,second_wired,second_wired]
  simpa only [other,actual,frame,Prod.mk.injEq,true_and] using
    logical K h U c (frame K (actual c true i hs).2) (frame K (actual c true j hj).2)
      (true,i.2.1) (true,j.2.1) i.2.2 j.2.2 (no_overflow c true i hs hi) rfl rfl

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Raw Shuffle TM
section

/-! # Definition 2.1 for the actual little-endian input wiring

Each of the one or two active addresses is transformed by binary
quotient, remainder, comparisons, products and sums. The machine
receives only the five size fields and the precision. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RawShuffle
open Model Model.Generation PulseRoutePlace Computability
open EffectiveLibraryBits EffectiveLibraryTime EffectiveLibraryBinary
open GridPrinter (fadd fmul)
open GridPrinter.Request (Input parameters parse_fast parse_key key)
open Retained.Printer (read_key)
open Opening (b width seed fast_b fast_width)
open TMDiv (nat_div nat_mod)
variable {α : Type} [Data α] {m n u v q : α → ℕ}

theorem fast_address (hm : Fast m) (hn : Fast n) (hu : Fast u) (hv : Fast v) (hq : Fast q) :
    Fast (fun x => address (m x) (n x) (u x) (v x) (q x)) := by
  have hi := nat_div.comp (hq.pair hn)
  have hj := nat_mod.comp (hq.pair hn)
  exact A2TM.choose (nat_lt.comp (hq.pair (fmul hm hn)))
    (A2TM.choose (nat_lt.comp (hj.pair hu))
      (fadd hj (fmul hu hi))
      (fadd (fmul hm hu) (fadd (nat_sub.comp (hj.pair hu)) (fmul hv hi)))) hq

def bits (x : Input) := min (Nat.clog 2 x.2.2.2.2) (b x+1)
def spare (x : Input) := b x+1-bits x

theorem row (x : Input) : bits x + spare x = b x+1 :=
  Nat.add_sub_of_le (min_le_right _ _)

def perm (a : ℝ) (x : Input) : Equiv.Perm (Fin (width a x)) :=
  wires (x.1+x.2.1) (seed a x) (row x)

def gateAddress (x : Input) (q : ℕ) :=
  address (x.1+x.2.1) (b x+1) (bits x) (spare x) q

theorem fast_bits : Fast bits := by
  have hc := Hot.Actual.fast_clog.comp (fast_id (α:=Input)).snd.snd.snd.snd
  have hw := fadd fast_b (fast_const 1)
  unfold bits
  simp only [min_def]
  exact A2TM.choose (nat_le.comp (hc.pair hw)) hc hw

theorem fast_n : Fast (fun x : Input => b x+1) :=
  fadd fast_b (fast_const 1)

theorem difference (hn : Fast n) (hu : Fast u) : Fast (fun x => n x - u x) :=
  nat_sub.comp (hn.pair hu)

theorem fast_spare : Fast spare :=
  difference fast_n fast_bits

theorem fast_count : Fast (fun x : Input => x.1+x.2.1) :=
  fadd (fast_id (α:=Input)).fst (fast_id (α:=Input)).snd.fst

theorem fast_gateAddress : Fast (fun y : Input × ℕ => gateAddress y.1 y.2) := by
  have h := fast_id (α:=Input × ℕ)
  unfold gateAddress
  exact fast_address (fast_count.comp h.fst) (fast_n.comp h.fst) (fast_bits.comp h.fst)
    (fast_spare.comp h.fst) h.snd

theorem read_input {N : Input → ℕ} (C : ∀ x, Circuit (N x)) :
    Writes (charge parameters C) (query parameters) (fun t => code t.1) := by
  have h := parse_fast.apply (u:=fun t : Input × ℕ => key t.1)
    (read_key GridPrinter.Request.tag C)
  simp only [parse_key] at h
  exact h

theorem uniform_relabel {N : Input → ℕ} {C : ∀ x, Circuit (N x)}
    (e : ∀ x, Equiv.Perm (Fin (N x))) (f : Input → ℕ → ℕ)
    (hf : Fast (fun y : Input × ℕ => f y.1 y.2))
    (he : ∀ x, ∀ i : Fin (N x), f x i.val = (e x i).val)
    (hN : Fast N) (h : Generation.Uniform parameters N C) :
    Generation.Uniform parameters N (fun x => relabel (e x) (C x)) := by
  have hu := Rewire.uniform (M:=N) h (fun x => layout (e x)) id
    (read_input C) _ hN (fun _ => rfl) f hf he
  simp only [place_eq] at hu
  exact hu

def program (a : ℝ) (dual flip : Bool) (x : Input) : Circuit (width a x) :=
  relabel (perm a x) (Opening.gates a dual flip x)

theorem uniform (a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (width a) (program a dual flip) :=
  uniform_relabel (perm a) gateAddress fast_gateAddress
    (fun x i => wires_address (row x) i) (fast_width a) (Opening.uniform a dual flip)

theorem inverse_uniform (a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (width a) (fun x => dagger (program a dual flip x)) :=
  TMAdjoint.uniform_dagger (uniform a dual flip)

theorem length (a : ℝ) (dual flip : Bool) (x : Input) :
    (program a dual flip x).length = (Opening.gates a dual flip x).length :=
  relabel_length _ _

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Original Alphabet Raw Encoding
section

/-! # Consecutive little-endian blocks for the two original words -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RawShuffle
open Model Control PulseRoutePlace VacuumGrid BitCircuit
open NandCompiler (ket zeros join join_left join_right clean_ket)
open HaarPair (Joint)
open GridTensorCore (read read_at)
variable {k l j s b : ℕ}

abbrev letters (k l j : ℕ) := (k+l)*width (Fin j)

def sequenced (k l j : ℕ) : Fin (rawBits k l j) ≃ Fin (letters k l j) :=
  (rawWires k l j).symm.trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv))

def packed (x : Words k l j) : Bits (letters k l j) :=
  code x ∘ (sequenced k l j).symm

def original (x : Joint k l j) : Space (letters k l j) :=
  PulseRoutePlace.transport (sequenced k l j) (raw k l j x)

theorem numbered (x : Bits (rawBits k l j)) (i : Site k l) (q : Fin (width (Fin j))) :
    (x ∘ (sequenced k l j).symm) (finProdFinEquiv (finSumFinEquiv i,q)) =
      read (rawWires k l j) x i q := by
  rw [read_at,Function.comp_apply]
  apply congrArg x
  simp [sequenced]

theorem packed_left (x : Words k l j) (i : Fin k) (q : Fin (width (Fin j))) :
    packed x (finProdFinEquiv (Fin.castAdd l i,q)) = code (x.1 i) q := by
  exact (numbered (code x) (.inl i) q).trans (congrFun (read_left x i) q)

theorem packed_right (x : Words k l j) (i : Fin l) (q : Fin (width (Fin j))) :
    packed x (finProdFinEquiv (Fin.natAdd k i,q)) = code (x.2 i) q := by
  exact (numbered (code x) (.inr i) q).trans (congrFun (read_right x i) q)

theorem original_expansion (x : Joint k l j) :
    original x = ∑ i, x i • ket (packed i) := by
  change PulseRoutePlace.transport _ (∑ i, x i • ket (code i)) = _
  simp only [map_sum,map_smul,transport_ket,packed]

theorem binary (e : s = 2^b) (h : j ≤ s) (x : Bits (rawBits k l j)) :
    (join x (zeros (zeroBitsCount k l j b)) ∘ (expandWires k l e h).symm) ∘
      (separate (k+l) (extra_eq e h)).symm =
    join (x ∘ (sequenced k l j).symm) (zeros ((k+l)*extra j b)) := by
  let y := join x (zeros (zeroBitsCount k l j b)) ∘ (expandWires k l e h).symm
  have hn (i : Site k l) (q : Fin (width (Fin j) + extra j b)) :
      y (finProdFinEquiv (finSumFinEquiv i,finCongr (extra_eq e h) q)) =
      join (read (rawWires k l j) x i) (zeros (extra j b)) q := by
    have hp := congrFun (expand_read e h x i) (finCongr (extra_eq e h) q)
    rw [Function.comp_apply,show finCongr (extra_eq e h).symm (finCongr (extra_eq e h) q) = q from rfl] at hp
    exact hp
  apply NandCompiler.bits_ext
  · intro t
    obtain ⟨⟨i,q⟩,rfl⟩ := finProdFinEquiv.surjective t
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [join_left,numbered]
    change y ((separate (k+l) (extra_eq e h)).symm
      (Fin.castAdd _ (finProdFinEquiv (finSumFinEquiv i,q)))) = _
    rw [← left (extra_eq e h),Equiv.symm_apply_apply,hn]
    exact join_left _ _ _
  · intro t
    obtain ⟨⟨i,q⟩,rfl⟩ := finProdFinEquiv.surjective t
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [join_right]
    change y ((separate (k+l) (extra_eq e h)).symm
      (Fin.natAdd _ (finProdFinEquiv (finSumFinEquiv i,q)))) = false
    rw [← right (extra_eq e h),Equiv.symm_apply_apply,hn]
    exact join_right _ _ _

theorem separate_state (e : s = 2^b) (h : j ≤ s) (x : Space (rawBits k l j)) :
    PulseRoutePlace.transport (separate (k+l) (extra_eq e h))
      (PulseRoutePlace.transport (expandWires k l e h)
        (clean _ (zeroBitsCount k l j b) x)) =
    clean _ ((k+l)*extra j b) (PulseRoutePlace.transport (sequenced k l j) x) := by
  let V : Fin (dataSize k l b) ≃ Fin (letters k l j + (k+l)*extra j b) :=
    separate (k+l) (extra_eq e h)
  change PulseRoutePlace.transport V (PulseRoutePlace.transport (expandWires k l e h)
    (clean _ (zeroBitsCount k l j b) x)) = _
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,clean_ket,transport_ket]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun u => x i • ket u) (binary e h i)

theorem separate_encode (e : s = 2^b) (h : j ≤ s) (x : Joint k l j) :
    PulseRoutePlace.transport (separate (k+l) (extra_eq e h))
      (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) x)) =
    clean _ ((k+l)*extra j b) (original x) := by
  exact (congrArg (PulseRoutePlace.transport (separate (k+l) (extra_eq e h)))
    (expand_state e h x).symm).trans (separate_state e h (raw k l j x))

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Slot Sparse Skip
section

/-! Removing gates on inactive rows cannot increase the clean output error
when all active compressed matrix elements agree. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot
open Model NandCompiler BitCircuit
open Control (flat place pack)
open PulseSparseBridge (coeff entry defect_square)
open scoped Classical InnerProductSpace
variable {n M s : ℕ}
open PulseCompact (concat beside defect)
open PulseSparsePlace (tailBits)
open PulseSparseBridge (transfer)
open ShuffleLift (slot)
open GridFlagAux (turn)
variable {m N a : ℕ}
variable {I : Type} [Fintype I]

theorem compare_skips {f : I → Bits n} {g : I → Bits m} {x y : I → ℂ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : n ≤ N) (e : m ≤ M) (U : Circuit N) (V : Circuit M) (P : I → Prop)
    (on : ∀ i, P i → ∀ j, coeff h U (ket (f i)) (ket (f j)) =
      coeff e V (ket (g i)) (ket (g j)))
    (off : ∀ i, ¬ P i → run U (ReachPad h (ket (f i))) = ReachPad h (ket (f i)))
    (hd : ∀ i, ¬ P i → ∀ j, i ≠ j → coeff e V (ket (g i)) (ket (g j)) = 0)
    (fix : ∀ i, ¬ P i → y i = x i) :
    ‖defect U h (ketSum f x) (ketSum f y)‖ ≤ ‖defect V e (ketSum g x) (ketSum g y)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [defect_square,defect_square,ketSum_sq hf,ketSum_sq hf,ketSum_sq hg,ketSum_sq hg,
    ketSum_coeff,ketSum_coeff]
  refine add_le_add_left ?_ _
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : P i
  · rw [on i ha j]
  by_cases hij : i = j
  · subst j
    rw [fix i ha]
    exact kept_bound h e U V _ _ _ (off i ha)
  have hx : coeff h U (ket (f i)) (ket (f j)) = 0 := by
    rw [coeff,off i ha,LinearIsometry.inner_map_map,show ⟪ket (f j),ket (f i)⟫_ℂ =
      ket (f i) (f j) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,hf.ne (Ne.symm hij)]
  rw [hd i ha j hij,hx]

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Space
section

/-!
# Full oscillator space, truncation and the sparse code

The amplitudes may be entangled with all word positions. Truncating a
general vector loses exactly its squared mass outside capacity.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (support)
open PulseCompact (defect)
variable {p m k l K κ N : ℕ}

abbrev Vec (p k l κ : ℕ) := EuclideanSpace ℂ (Dense p k l κ)
abbrev Kernel (p k l κ : ℕ) := Dense p k l κ → Dense p k l κ → ℂ
abbrev HW (p m k l κ : ℕ) := Space (width (Basis p m k l κ))

def Small (m : ℕ) (x : Vec p k l κ) : Prop := ∀ i, x i ≠ 0 → fits m i

theorem Small.mono {x : Vec p k l κ} {a b : ℕ} (hx : Small a x) (hab : a ≤ b) : Small b x :=
  fun i hi => (hx i hi).trans hab

def project (m : ℕ) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun i => if fits m i then x i else 0

theorem project_apply (m : ℕ) (x : Vec p k l κ) (i : Dense p k l κ) :
    project m x i = if fits m i then x i else 0 := rfl

theorem project_small (m : ℕ) (x : Vec p k l κ) : Small m (project m x) := by
  intro i hi
  by_contra hn
  exact hi (if_neg hn)

theorem project_eq {x : Vec p k l κ} (hx : Small m x) : project m x = x := by
  ext i
  rw [project_apply]
  split
  · rfl
  · by_contra hn
    exact absurd (hx i (Ne.symm hn)) (by assumption)

def encode (m : ℕ) (x : Vec p k l κ) : HW p m k l κ :=
  ∑ i, x i • ket (code (compress m i))

def storeVec (m : ℕ) (x : Vec p k l κ) : HW p m k l κ := encode m (project m x)

theorem encode_norm_sq {x : Vec p k l κ} (hx : Small m x) :
    ‖encode m x‖^2 = ‖x‖^2 := by
  rw [encode,UniformDigit.pythagoras,EuclideanSpace.norm_sq_eq]
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul,show ‖ket (code (compress m i))‖ = 1 from ExactThree.ket_norm _,mul_one]
  · intro i j hij
    by_cases hi : x i = 0
    · simp [hi]
    by_cases hj : x j = 0
    · simp [hj]
    have hne : code (compress m i) ≠ code (compress m j) :=
      fun he => hij (compress_inj (hx i hi) (hx j hj) (Encoding.inj he))
    rw [inner_smul_left,inner_smul_right,show
      ⟪ket (code (compress m i)), ket (code (compress m j))⟫_ℂ =
        ket (code (compress m j)) (code (compress m i)) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,hne]

theorem encode_norm {x : Vec p k l κ} (hx : Small m x) : ‖encode m x‖ = ‖x‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (encode_norm_sq hx)

theorem capacity_loss (m : ℕ) (x : Vec p k l κ) :
    ‖storeVec m x‖^2 + ‖x-project m x‖^2 = ‖x‖^2 := by
  rw [storeVec,encode_norm_sq (project_small _ _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : fits m i <;> simp [project_apply,hi]

theorem encode_inner {x y : Vec p k l κ} (hx : Small m x) (hy : Small m y) :
    ⟪encode m y,encode m x⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [encode,encode,sum_inner,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : y i = 0
  · simp [hi]
  rw [inner_smul_left,inner_sum,Finset.sum_eq_single i]
  · rw [inner_smul_right,show
      ⟪ket (code (compress m i)),ket (code (compress m i))⟫_ℂ =
        ket (code (compress m i)) (code (compress m i)) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,mul_comm]
  · intro j _ hj
    by_cases he : x j = 0
    · simp [he]
    have hne : code (compress m j) ≠ code (compress m i) :=
      fun hn => hj (compress_inj (hx j he) (hy i hi) (Encoding.inj hn))
    rw [inner_smul_right,show
      ⟪ket (code (compress m i)),ket (code (compress m j))⟫_ℂ =
        ket (code (compress m j)) (code (compress m i)) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,Ne.symm hne]
  · simp

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Address
section

/-! # Definition 2.1 for the physical two's-complement time register

The p+1 low bits each occur once. The sign is used twice, at the same
wire 2*p+3, without copying or measuring the register. The width of the
data part is read from the subroutine header emitted by its machine. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_add nat_sub nat_mul nat_lt)
open Printer (Digit Info binary unit full facts addr size)
open GridPrinter (fadd fmul)
open PulseSlot.Signed (addresses weights decode)
variable {ι : Type} {p N : ι → ℕ} {tag : ι ↪ ℕ}

abbrev count (p : ι → ℕ) (x : ι) := p x + 1
abbrev Item (p : ι → ℕ) := Digit (count p)

def index (x : Item p) : Digit (fun y => 2*p y+2) :=
  ⟨x.1,addresses (p x.1) x.2⟩

def info (N : ι → ℕ) (x : Item p) := facts N (index x)

def convert (z : Info) : Info :=
  let p := z.1-3
  (2*p+4,if z.2.1 < p+1 then z.2.1 else 2*p+3,z.2.2)

theorem fast_convert : Fast convert := by
  have ht := fast_id (α:=Info)
  have hp := nat_sub.comp (ht.fst.pair (fast_const 3))
  have hm := fmul (fast_const 2) hp
  have hi := A2TM.choose (nat_lt.comp (ht.snd.fst.pair (fadd hp (fast_const 1))))
    ht.snd.fst (fadd hm (fast_const 3))
  exact (fadd hm (fast_const 4)).pair (hi.pair ht.snd.snd)

theorem convert_facts (N : ι → ℕ) (x : Item p) : convert (facts N x) = info N x := by
  rcases x with ⟨x,i⟩
  cases i using Fin.addCases (m:=p x+1) (n:=2) with
  | left i =>
    change (2*(p x+1+2-3)+4,if i.val < (p x+1+2-3)+1 then i.val else
      2*(p x+1+2-3)+3,N x) =
      (2*p x+4,(addresses (p x) (i.castAdd 2)).val,N x)
    rw [addresses,Fin.append_left]
    simp [i.isLt]
  | right i =>
    change (2*(p x+1+2-3)+4,if p x+1+i.val < (p x+1+2-3)+1 then p x+1+i.val else
      2*(p x+1+2-3)+3,N x) =
      (2*p x+4,(addresses (p x) (i.natAdd (p x+1))).val,N x)
    rw [addresses,Fin.append_right]
    simp
    omega

def layout (N : ι → ℕ) (x : Item p) :=
  promote (front (2*p x.1+4) (N x.1)) (bitLayout (addresses (p x.1) x.2))

def piece (C : ∀ x : Item p, Circuit (N x.1+1)) (x : Item p) :=
  place (layout N x) (C x)

theorem piece_uniform {C : ∀ x : Item p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag (count p))) _ C) :
    Generation.Uniform (binary (unit tag (count p))) _ (piece C) := by
  have hw := fast_convert.apply (u:=fun t : Item p × ℕ => facts N t.1) (Printer.obtain_info h)
  simp only [convert_facts] at hw
  exact Rewire.uniform h (layout N) (info N) hw Printer.size Printer.fast_size
    (fun _ => rfl) addr Printer.fast_address (fun x => Printer.address N (index x))

def table (C : ∀ x : Item p, Circuit (N x.1+1)) (x : ι) : Circuit (2*p x+4+N x) :=
  Printer.assemble (N:=fun y => 2*p y+4+N y) (piece C) x

theorem uniform {C : ∀ x : Item p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag (count p))) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag (count p))) _ (table C) := by
  apply Printer.assemble_uniform (N:=fun x => 2*p x+4+N x) (piece_uniform h)
  apply Printer.total_bound
  intro x
  rw [piece,place_length]
  exact hc x

theorem inverse_uniform {C : ∀ x : Item p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag (count p))) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag (count p))) _ (fun x => dagger (table C x)) :=
  TMAdjoint.uniform_dagger (uniform h hc)

end FourierSchur.OriginalAlphabet.Retained.Twos

end
end
