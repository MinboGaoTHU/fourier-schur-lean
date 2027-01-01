import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.SparsePulses.Resources
import Reference.AlphabetCircuits.HotControl
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.Interactions.PriceChecked
import Reference.SparsePulses.PlaceProgram
import Reference.AlphabetCircuits.Generators
import Reference.CircuitPrimitives.SmallUniformBoost
import Reference.AlphabetCircuits.GridSurround
import Reference.PulseCircuits.Run
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.PhaseLogCalls
import Reference.QueryCircuits.QueryScanSort

-- Digital Pulse Edge Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      dataLeft (k:=k) (l:=l) p a w := by sorry

theorem missingRight (hr : 2*r ≤ b) (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (q j : ℕ) (t : ℝ) (u : Point g r) (v : States k l g r) :
    let w := if u ∈ violation hr p q j t a then routeFlag k l p 0 a v else 0
    distributionLoss hr p q j t u (dataRight (k:=k) (l:=l) p a v) =
      dataRight (k:=k) (l:=l) p a w := by sorry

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
            routeFlag k l (chosen r hg dual y) 0 a v else 0)‖^2 := by sorry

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
            routeFlag k l (chosen r hg dual y) 0 a v else 0)‖^2 := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Route Place Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (U : Circuit M) : (rowGate H S p w κ k l B t h U).length = U.length := by sorry

theorem register_width (p w κ k l m B : ℕ) :
    width (Register H S p w κ k l m B) =
      (width H + 4*(2^p)*(2^w)*(2^w)*κ + m*width S) +
        (l*(p+w+1) + PulseRoute.outputWidth p w k m B) := by sorry

theorem data_width (w k m B : ℕ) :
    width (S × DataRow w k m B) = width S + (widthN (k+m) + B*(w+1)) := by sorry

def sequence (p w κ k l B : ℕ) (h : width (S × DataRow w k m B) ≤ M)
    (U : Circuit M) (ts : List (Fin m)) :=
  ts.flatMap (fun t => rowGate H S p w κ k l B t h U)

theorem sequence_length (p w κ k l B : ℕ) (h : width (S × DataRow w k m B) ≤ M)
    (U : Circuit M) (ts : List (Fin m)) :
    (sequence H S p w κ k l B h U ts).length = ts.length * U.length := by sorry

theorem all_rows_length (p w κ k l B : ℕ) (h : width (S × DataRow w k m B) ≤ M)
    (U : Circuit M) :
    (sequence H S p w κ k l B h U (List.finRange m)).length = m * U.length := by sorry

theorem dense_length (p w κ k l B : ℕ) (h : width (S × DataRow w k (2^p) B) ≤ M)
    (U : Circuit M) :
    (sequence H S p w κ k l B h U (List.finRange (2^p))).length = 2^p * U.length := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Pulse Route Place Multi
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖defect (c ++ d) h x z‖ ≤ ‖defect c h x y‖ + ‖defect d h y z‖ := by sorry

noncomputable def total {X : Type} (c : Fin m → X → X → ℝ) (F : X → Fin m → X) :
    List (Fin m) → X → ℝ
  | [],_ => 0
  | t :: ts,x => c t x (F x t) + total c F ts (F x t)

theorem fold_error {X : Type} (h : n ≤ N) (A : X → Space n) (C : Fin m → Circuit N)
    (F : X → Fin m → X) (ts : List (Fin m)) (x : X) :
    ‖defect (ts.flatMap C) h (A x) (A (ts.foldl F x))‖ ≤
      total (fun t x y => ‖defect (C t) h (A x) (A y)‖) F ts x := by sorry

theorem fold_compare {X : Type} (h : n ≤ N) (A : X → Space n) (C : Fin m → Circuit N)
    (cost : Fin m → X → X → ℝ)
    (hcost : ∀ t x y, ‖defect (C t) h (A x) (A y)‖ = cost t x y)
    (F : X → Fin m → X) (ts : List (Fin m)) (x : X) :
    ‖defect (ts.flatMap C) h (A x) (A (ts.foldl F x))‖ ≤ total cost F ts x := by sorry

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
        total (charge h U f d) F ts x := by sorry

end FourierSchur.PulseRoutePlace

end
end

-- Digital Pulse Edge TM Grid Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    gridWires p f (finProdFinEquiv (j,i)) = axisWires (p+1) (f j) i := by sorry

theorem row_active (j : Fin (n+1)) (i : Fin (p+1)) :
    SmallUniform.localLayout ((n-j.val)*(p+1)) (row_fit n p j.val) (.inl i) =
      finProdFinEquiv (j.rev,i) := by sorry

theorem row_exact (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (j : Fin (n+1))
    (ψ : Space ((n+1)*(p+1))) :
    run (axisCircuit (p+1) (f j.rev)) (transport (gridWires p f) ψ) =
      transport (gridWires p f) (run (axisRow n p j.val) ψ) := by sorry

theorem sequence_reverse (p : ℕ) (ms : List (Axis g r)) :
    gridSequence p ms = ms.reverse.flatMap (axisCircuit p) := by sorry

theorem flat_exact (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (l : List (Fin (n+1)))
    (ψ : Space ((n+1)*(p+1))) :
    run (l.flatMap (fun j => axisCircuit (p+1) (f j.rev))) (transport (gridWires p f) ψ) =
      transport (gridWires p f) (run (l.flatMap (fun j => axisRow n p j.val)) ψ) := by sorry

theorem bank_exact (p : ℕ) (f : Fin (n+1) ≃ Axis g r)
    (ψ : Space ((n+1)*(p+1))) :
    run (gridSequence (p+1) (List.ofFn f)) (transport (gridWires p f) ψ) =
      transport (gridWires p f) (run (gridBank n p) ψ) := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pack (flat v m) y z ∘ liftWires e m = pack (flat u m) y (z ∘ e) := by sorry

theorem split_lift {u v : ℕ} (e : Fin u ≃ Fin v) (ψ : Space (u+m)) (y : Bits m) :
    split (flat v m) (transport (liftWires e m) ψ) y = transport e (split (flat u m) ψ y) := by sorry

def gridForward (n p m : ℕ) : Circuit ((n+1)*(p+1)+m) :=
  place (flat _ _) (gridBank n p)

theorem gridForward_exact (p m : ℕ) (f : Fin (n+1) ≃ Axis g r)
    (ψ : Space ((n+1)*(p+1)+m)) :
    run (forwardCircuit (p+1) m (List.ofFn f)) (transport (liftWires (gridWires p f) m) ψ) =
      transport (liftWires (gridWires p f) m) (run (gridForward n p m) ψ) := by sorry

def gridSwitch (n p m : ℕ) (q q' : Bool) : Circuit ((n+1)*(p+1)+m) :=
  if q = q' then [] else if q' then gridForward n p m else dagger (gridForward n p m)

theorem gridSwitch_exact (p m : ℕ) (f : Fin (n+1) ≃ Axis g r) (q q' : Bool)
    (ψ : Space ((n+1)*(p+1)+m)) :
    run (switchCircuit (p+1) m (List.ofFn f) q q') (transport (liftWires (gridWires p f) m) ψ) =
      transport (liftWires (gridWires p f) m) (run (gridSwitch n p m q q') ψ) := by sorry

theorem gridSwitch_length (n p m : ℕ) (q q' : Bool) :
    (gridSwitch n p m q q').length ≤ (n+1)*((p+1)^2+3*(p+1)+2) := by sorry

theorem uniform_blank {u : ℕ → ℕ} (hu : Fast u) :
    Generation.Uniform parameters u (fun i => ([] : Circuit (u i))) := by sorry

theorem uniform_gridSwitch {u v w : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (q q' : Bool) : Generation.Uniform parameters (fun i => (u i+1)*(v i+1)+w i)
      (fun i => gridSwitch (u i) (v i) (w i) q q') := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge TM Grid Validity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    gridCode z ∘ gridWires p f = linearBits p f z := by sorry

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def orderedGrid (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m) :
    SamplesOn (Axis g r) (2^(p+1)) V →ₗᵢ[ℂ] Space ((n+1)*(p+1)+m) :=
  (transport (liftWires (gridWires p f) m)).symm.toLinearIsometry.comp (onGrid g r (p+1) J)

theorem ordered_transport (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m)
    (u : SamplesOn (Axis g r) (2^(p+1)) V) :
    transport (liftWires (gridWires p f) m) (orderedGrid p f J u) = onGrid g r (p+1) J u := by sorry

theorem orderedGrid_at (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m)
    (u : SamplesOn (Axis g r) (2^(p+1)) V) (z : Axis g r → ZMod (2^(p+1))) (y : Bits m) :
    orderedGrid p f J u (Control.pack (Control.flat _ m) y (linearBits p f z)) = J (u z) y := by sorry

theorem orderedGrid_action (p : ℕ) (f : Fin (n+1) ≃ Axis g r) (J : V →ₗᵢ[ℂ] Space m)
    (q q' : Bool) (u : SamplesOn (Axis g r) (2^(p+1)) V) :
    run (gridSwitch n p m q q') (orderedGrid p f J u) =
      orderedGrid p f J (switch (gridDFTList (2^(p+1)) V (List.ofFn f)) q q' u) := by sorry

theorem list_order {X : Type} [Fintype X] (l : List X) (hl : l.Nodup)
    (hc : l.length = Fintype.card X) {d : ℕ} (hd : l.length = d) :
    ∃ f : Fin d ≃ X, List.ofFn f = l := by sorry

theorem full_order (hg : 0 < g) (hr : 0 < r) :
    ∃ f : Fin (4*g*r*r-1+1) ≃ Axis g r, List.ofFn f = (Finset.univ : Finset (Axis g r)).toList := by sorry

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Sparse Sample Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hn : n = 0) : PulseCompact.tensor n op a u x = 1 := by sorry

theorem unused_empty (a : Word p) (x : Source p w k) (ha : ∀ j, mask x j ≠ a) :
    (packed a x).1.card = 0 := by sorry

theorem projected {M E : Type} [Fintype M]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (F : E →ₗ[ℂ] ℂ) (v w : PulseGrid.Field M E)
    (he : ∀ᵐ u ∂volume, F (v u) = F (w u)) {N : ℕ} [NeZero N] (z : M → ZMod N) :
    F (average v z) = F (average w z) := by sorry

theorem route_left (a : Word p) (op : Pulse (2^p) (2^w)) (ho : op.which = false)
    (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w)) (i : PairWords k l (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    let T := basisMap k l (2^p) (2^w) op.momentum
    ∀ᵐ x ∂volume, (routeBasis k l op (T (guardedBlock k l op b u a v) x)).val i =
      (routeBasis k l op (T v x)).val i := by sorry

theorem route_right (a : Word p) (op : Pulse (2^p) (2^w)) (ho : op.which = true)
    (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w)) (i : PairWords l k (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    let T := basisMap k l (2^p) (2^w) op.momentum
    ∀ᵐ x ∂volume, (routeBasis k l op (T (guardedBlock k l op b u a v) x)).val i.swap =
      (routeBasis k l op (T v x)).val i.swap := by sorry

def readWord (op : Pulse g r) (i : PairWords k l g r) : States k l g r →ₗ[ℂ] ℂ :=
  ((PiLp.proj 2 (𝕜:=ℂ) (fun _ : PairWords k l g r => ℂ) i).toLinearMap.comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtype).comp (routeBasis k l op).toLinearMap

theorem wavesLeft_idle (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (a : Word p) (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (i : PairWords k l (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    wavesLeft (w:=w) κ hg dual y (guardedBlock k l (chosen (2^w) hg dual y) b u a v) z i =
      wavesLeft (w:=w) κ hg dual y v z i := by sorry

theorem wavesRight_idle (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (a : Word p) (b : ℕ) (u : ℝ) (v : W k l (2^p) (2^w))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (i : PairWords l k (2^p) (2^w))
    (ha : ∀ j, mask i.1 j ≠ a) :
    wavesRight (w:=w) κ hg dual y (guardedBlock k l (chosen (2^w) hg dual y) b u a v) z i =
      wavesRight (w:=w) κ hg dual y v z i := by sorry

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      PulseCompact.Program.costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by sorry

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
      PulseCompact.Program.costRight (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Play Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by sorry

theorem stepRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y sample
    ‖defect (put (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Grid Chain Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Summable e ∧ √(∑' i, e i) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical load and sort are charged once in each direction, independently of group count -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open scoped Classical
variable {k l p w b κ τ N : ℕ}

theorem before_width (k l p w κ τ : ℕ) : width (Before k l p w κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + (k*(p+w+1)+l*(p+w+1)) := by sorry

theorem after_width (k l p w b κ τ : ℕ) : width (After k l p w b κ τ) =
    width (Header τ) + gridBits (2^p) (2^w) κ + 2^p*width (Signals (2^w) κ τ) +
      (l*(p+w+1)+outputWidth p w k (2^p) (b^2)) := by sorry

theorem raw_width (k l p w κ : ℕ) : width (Tape p w κ × Words k l p w) =
    gridBits (2^p) (2^w) κ + (k*(p+w+1)+l*(p+w+1)) := by sorry

theorem load_price (hm : 0 < b) (hn : k+2^p*b^2 ≤ N) (hl : l ≤ N) (κ τ : ℕ) :
    loadCost (Words k l p w) k l p w b κ τ ≤
      600030*PulseRoute.mass p w N + 12*gridBits (2^p) (2^w) κ +
      9*width (Header τ) + 3*(2^p*width (Signals (2^w) κ τ)) + 384 := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Only Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    finiteTrajectory.{w} hg hr k l a A C price dual d y := by sorry

end FourierSchur.PulseGrid.Scheduled

end
end

-- Pulse Slot General
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∀ x, ‖defect V e (f x) (f (R x))‖ ≤ s * budget x := by sorry

theorem wrap_exact (e : n ≤ M) (B : Circuit n) (V : Circuit M) (x y : Space n) :
    ‖defect (wrap e B V) e x y‖ = ‖defect V e (run B x) (run B y)‖ := by sorry

theorem defect_shift (e : n ≤ M) (V : Circuit M) (x y z : Space n) :
    ‖defect V e x z‖ ≤ ‖defect V e x y‖ + ‖y-z‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Counting
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact row multiplicity in the physical table -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open scoped Classical
variable {K k l p w b κ τ N : ℕ}

theorem dense_calls (K k l p w b κ τ n : ℕ) :
    densePrice K k l p w b κ τ n = densePrice K k l p w b κ τ 0 + 2^p*n := by sorry

theorem bundle_calls (K k l p w b κ τ n : ℕ) :
    bundlePrice K k l p w b κ τ n = bundlePrice K k l p w b κ τ 0 + 2^p*n := by sorry

def sorting (p w N κ τ : ℕ) :=
  600030*PulseRoute.mass p w N + 12*gridBits (2^p) (2^w) κ +
  9*width (Header τ) + 3*(2^p*width (Signals (2^w) κ τ)) + 384

def rowPrice (K k p w b κ τ : ℕ) :=
  fullPrice K (2^widthN (k+2^p)) (2^(w+1)) (2^w) b κ τ

theorem dense_charge (hm : 0 < b) (hn : k+2^p*b^2 ≤ N) (hl : l ≤ N) (K w κ τ : ℕ) :
    densePrice K k l p w b κ τ 0 ≤ 2*sorting p w N κ τ + 2^p*rowPrice K k p w b κ τ := by sorry

theorem bundle_charge (hm : 0 < b) (hk : k ≤ K) (hl : l ≤ K) (p w κ τ n : ℕ) :
    bundlePrice K k l p w b κ τ n ≤
      2*sorting p w (K+2^p*b^2) κ τ +
        2^p*(max (rowPrice K k p w b κ τ) (rowPrice K l p w b κ τ) + n) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (groupBudget k l op b q τ δ v)^2 := by sorry

theorem groupBudget_nonneg (op : Pulse g r) (b q τ : ℕ) (hδ : 0 ≤ δ) (v : W k l g r) :
    0 ≤ groupBudget k l op b q τ δ v := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot General Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (letterStep k l κ hg hr y).length = letterCharge k l p y := by sorry

theorem letterStep_exact (κ : ℕ) (hg : g = 2^p) (hr : r = 2^w)
    (dual : Bool) (y : PulseChoice) (v : W k l g r) :
    run (letterStep k l κ hg hr y) (initialGrid κ k l g r y.2.2.1 v) =
      inBasisCells κ k l (chosen r ⟨p,hg⟩ dual y) v := by sorry

theorem grid_step (hg : g = 2^p) (hr : r = 2^w) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (b : ℕ) (e : basisWidth κ k l g r ≤ M) (V : Circuit M)
    (v : W k l g r) :
    let op := chosen r ⟨p,hg⟩ dual y
    let B := letterStep k l κ hg hr y
    let f := initialGrid κ k l g r y.2.2.1
    let u := inBasisCells κ k l op
    ‖defect (wrap e B V) e (f v) (f ((op.groupH k l).U t v))‖ ≤
      ‖defect V e (u v) (u (groupedPulse k l op b t v))‖ +
      2 * ‖overflow k l op b v‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    groupProduct T l x = groupProduct T r x := by sorry

theorem sweep_error (h : n ≤ N) (A : E → Space n) (C : I → Circuit N)
    (T : I → E ≃ₗᵢ[ℂ] E) (x : E) (δ : ℝ)
    (he : ∀ i (l : List I), let u := groupProduct T l x
      ‖defect (C i) h (A u) (A (T i u))‖ ≤ δ) (l r : List I) :
    ‖defect (l.flatMap C) h (A (groupProduct T r x)) (A (groupProduct T (l.reverse ++ r) x))‖ ≤
      (l.length:ℝ)*δ := by sorry

theorem sweep_all (h : n ≤ N) (A : E → Space n) (C : Fin m → Circuit N)
    (T : Fin m → E ≃ₗᵢ[ℂ] E) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (x : E) (δ : ℝ) (he : ∀ i (l : List (Fin m)), let u := groupProduct T l x
      ‖defect (C i) h (A u) (A (T i u))‖ ≤ δ) :
    ‖defect ((List.finRange m).flatMap C) h (A x) (A (groupProduct T Finset.univ.toList x))‖ ≤
      (m:ℝ)*δ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Unrestricted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          g * groupBudget k l op b q τ δ v := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Raw Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          stepBudget k l op b q τ δ v := by sorry

theorem step_good (op : Pulse g r) (b q τ : ℕ) (δ : ℝ) (v : W k l g r)
    (hl : overflow k l op b v = 0) (hm : failed k l op (q/2) v = 0) :
    stepBudget k l op b q τ δ v = g * (‖v‖ * penalty b q τ δ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Time Entries
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem rad_weight (p : ℕ) (i : Fin (p+2)) : rad p i.val = weight p i := by sorry

theorem rad_bound (p i : ℕ) : |rad p i| ≤ 4 := by sorry

theorem clipped (hm : Fast m) (hq : Small q) :
    Small (fun a => if m a ≤ q a then m a else 0) := by sorry

theorem printable_rad (hm : Fast m) (hj : Fast j) :
    Printable (fun a => rad (m a) (j a)) := by sorry

def localAngle (s : ℝ) (x : Bits 2) := if x 0 && x 1 then s else 0

theorem matrix (hm : Fast m) (hj : Fast j) (hq : Small q) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ a, Accurate (diag (localAngle (rad (m a) (j a)))) (A a) (q a) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Phase

end
end

-- Original Alphabet Opening TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem uniform (a : ℝ) : Generation.Uniform parameters (width a) (gates a) := by sorry

theorem inverse_uniform (a : ℝ) :
    Generation.Uniform parameters (width a) (fun x => dagger (gates a x)) := by sorry

theorem length (a : ℝ) (x : Input) :
    (gates a x).length = walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a := by sorry

theorem prepare_reset (k l : ℕ) (dual : Bool) (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (a : ℝ) (v : PairSpace k l s) :
    let b := bits L countPower d
    let n := library.length L d a
    let D := library.sampler e hL a
    let x := clean _ (n*library.choices b) (pairEncode k l e v.val)
    let y := packets e (key e hL a) (seededData dual D v)
    let c := gates a (k,l,L,d,dual)
    run c x = y ∧ run (dagger c) y = x := by sorry

end FourierSchur.OriginalAlphabet.Hot.Actual

end
end

-- Original Alphabet Time Phase TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem args : Writes (charge unitParam step) (query unitParam) (fun t => code (arg t)) := by sorry

theorem unit_uniform : Generation.Uniform unitParam (fun _ => 2) step := by sorry

theorem unit_inverse : Generation.Uniform unitParam (fun _ => 2) (fun x => dagger (step x)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Phase

end
end

-- Original Alphabet Time Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    else split (front (p x.1+2) (N x.1)) ψ t := by sorry

theorem table_action {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (V : ∀ x : Digit p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (p x+2) (N x)) (run (table C x) ψ) t =
      run (selected (fun i => V ⟨x,i⟩) t (List.finRange (p x+2)))
        (split (front (p x+2) (N x)) ψ t) := by sorry

theorem table_reverse {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (V : ∀ x : Digit p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (p x+2) (N x)) (run (dagger (table C x)) ψ) t =
      run (dagger (selected (fun i => V ⟨x,i⟩) t (List.finRange (p x+2))))
        (split (front (p x+2) (N x)) ψ t) := by sorry

theorem table_rotation {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (R : ∀ x, ℝ → UnitaryOn (N x)) (h₀ : ∀ x v, R x 0 v = v)
    (hadd : ∀ x a b v, R x (a+b) v = R x a (R x b v))
    (h : Operates C (fun x => R x.1 (weight (p x.1) x.2))) (x : ι) (ψ t) :
    split (front (p x+2) (N x)) (run (table C x) ψ) t =
      R x (value (p x) t) (split (front (p x+2) (N x)) ψ t) := by sorry

theorem table_length (C : ∀ x : Digit p, Circuit (N x.1+1)) (x : ι) :
    (table C x).length = ∑ i : Fin (p x+2), (C ⟨x,i⟩).length := by sorry

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Original Alphabet Mod Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem subtract_length (n j : ℕ) : (subtract n j).length ≤ 2*n^2+3*n := by sorry

theorem shifted (hj : j < 2^n) (x : Bits n) :
    ∃ y : Bits n, number y+j = number x + 2^n * (if j ≤ number x then 0 else 1) := by sorry

theorem kernel_shift (x y t a : ℕ) (h : y+j = x + 2^n*a) :
    Complex.exp (↑(slope n j * (t:ℝ)) * Complex.I) * Errors.kernel n x t =
      Errors.kernel n y t := by sorry

theorem subtract_single (x y : Bits n) (a : ℕ) (h : number y+j = number x+2^n*a) :
    run (subtract n j) (EuclideanSpace.single x 1) = EuclideanSpace.single y 1 := by sorry

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Time Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (fun x => wave freq (weight x.1 x.2)) := by sorry

def gates (p : ℕ) : Circuit (p+2+1) := table (p:=id) (N:=fun _ : ℕ => 1) step p

theorem length (p : ℕ) : (gates p).length = p+2 := by sorry

theorem run_gates (p : ℕ) (ψ : Space (p+2+1)) (t : Bits (p+2)) :
    split (front (p+2) 1) (run (gates p) ψ) t =
      wave freq (value p t) (split (front (p+2) 1) ψ t) := by sorry

theorem run_inverse (p : ℕ) (ψ : Space (p+2+1)) (t : Bits (p+2)) :
    split (front (p+2) 1) (run (dagger (gates p)) ψ) t =
      wave freq (-(value p t)) (split (front (p+2) 1) ψ t) := by sorry

theorem encoded (p : ℕ) (ψ : Space (p+2+1)) {s : ℝ} (hs : |s| ≤ 1) :
    split (front (p+2) 1) (run (gates p) ψ) (bits p s) =
      wave freq (QueryPrecision.time p s) (split (front (p+2) 1) ψ (bits p s)) := by sorry

def rekey (s : Tape) :=
  unsigned (Nat.pair (TMParse.number s) (TMParse.number s)) ++ TMParse.rest s

theorem rekey_poly : Poly rekey := by sorry

theorem uniform : Generation.Uniform parameters (fun p => p+2+1) gates := by sorry

theorem inverse_uniform :
    Generation.Uniform parameters (fun p => p+2+1) (fun p => dagger (gates p)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Phase

end
end

-- Original Alphabet Grid Bank Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      bankLayout (rows s k) i (.inl j) := by sorry

theorem intertwine (e : Fin s ≃ Axis g r) (i : Fin s) (ψ : Space (gridBits g r k)) :
    run (place (bankLayout (rows s k) i) (centered k)) (PulseRoutePlace.transport (rename e k) ψ) =
      PulseRoutePlace.transport (rename e k) (run (axisCircuit k (e i)) ψ) := by sorry

theorem sequence_append (l t : List (Axis g r)) :
    gridSequence k (l++t) = gridSequence k t ++ gridSequence k l := by sorry

theorem batch_run (e : Fin s ≃ Axis g r) (l : List (Fin s)) (ψ : Space (gridBits g r k)) :
    run (batch (rows s k) (fun _ => centered k) l) (PulseRoutePlace.transport (rename e k) ψ) =
      PulseRoutePlace.transport (rename e k) (run (gridSequence k (l.reverse.map e)) ψ) := by sorry

theorem split_lift (e : Fin a ≃ Fin b) (ψ : Space (a+n)) (t : Bits n) :
    split (flat b n) (PulseRoutePlace.transport (liftWires e n) ψ) t =
      PulseRoutePlace.transport e (split (flat a n) ψ t) := by sorry

def order (e : Fin s ≃ Axis g r) := (List.finRange s).reverse.map e

theorem order_nodup (e : Fin s ≃ Axis g r) : (order e).Nodup := by sorry

theorem order_full (e : Fin s ≃ Axis g r) : (order e).toFinset = Finset.univ := by sorry

def encoding (e : Fin s ≃ Axis g r) (k n : ℕ) :=
  PulseRoutePlace.transport (liftWires (rename e k) n)

theorem forward_run (e : Fin s ≃ Axis g r) (ψ : Space (gridBits g r k+n)) :
    run (forward s k n) (encoding e k n ψ) =
      encoding e k n (run (forwardCircuit k n (order e)) ψ) := by sorry

theorem backward_run (e : Fin s ≃ Axis g r) (ψ : Space (gridBits g r k+n)) :
    run (dagger (forward s k n)) (encoding e k n ψ) =
      encoding e k n (run (dagger (forwardCircuit k n (order e))) ψ) := by sorry

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Original Alphabet Threshold Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    2*(subtract (b+1) j).length + 2*(b+1) + 1 := by sorry

theorem letter_cost (b j : ℕ) (hb : 1 ≤ b) :
    (letter b j).length ≤ (b+1)*(4*(b+1)^4) := by sorry

def arg (n i : ℕ) := ((-π / 2^n * (i:ℝ):ℝ):ℂ)*Complex.I

theorem down_ket (x : Bits n) :
    run (down n) (EuclideanSpace.single x 1) =
      Complex.exp (arg n (number x)) • EuclideanSpace.single x 1 := by sorry

theorem up_ket (x : Bits n) :
    run (dagger (down n)) (EuclideanSpace.single x 1) =
      Complex.exp (-arg n (number x)) • EuclideanSpace.single x 1 := by sorry

theorem close_ket (b j : ℕ) (x : Bits (b+1)) :
    run (close b j) (EuclideanSpace.single x 1) =
      Complex.exp ((offset (b+1) j : ℂ)*Complex.I) • EuclideanSpace.single x 1 := by sorry

theorem sign_scalar (hj : j < 2^n) (x y a : ℕ) (hy : y+j = x+2^n*a) :
    arg n y + -arg n x + (offset n j:ℂ)*Complex.I = (π:ℂ)*Complex.I - a*((π:ℂ)*Complex.I) := by sorry

theorem letter_ket (hj : j < 2^(n+1)) (x : Bits (n+1)) :
    run (letter n j) (EuclideanSpace.single x 1) =
      (if j ≤ number x then (-1:ℂ) else 1) • EuclideanSpace.single x 1 := by sorry

theorem letter_action (hj : j < 2^(n+1)) (v : Space (n+1)) (x : Bits (n+1)) :
    run (letter n j) v x = if j ≤ number x then -v x else v x := by sorry

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Grid Switch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem axes_once (x : Input) : (axesOrder x).Nodup ∧ (axesOrder x).toFinset = Finset.univ := by sorry

def packGrid (x : Input) : Space (gridBits (groups x) (rank x) (precision x) +
    pairBits x.1 x.2.1 (groups x) (rank x)) ≃ₗᵢ[ℂ] Space (width x) := encoding (coord (groups x) (rank x)) (precision x) (words x)

def switchGates (q q' : Bool) (x : Input) : Circuit (width x) :=
  if q=q' then [] else if q' then gates x else dagger (gates x)

theorem idle_uniform : Generation.Uniform parameters width (fun _ => []) := by sorry

theorem switch_uniform (q q' : Bool) :
    Generation.Uniform parameters width (switchGates q q') := by sorry

theorem cost (q q' : Bool) (x : Input) :
    (switchGates q q' x).length ≤ axes x * (precision x ^ 2 + 3 * precision x + 2) := by sorry

theorem switch_run (q q' : Bool) (x : Input)
    (ψ : Space (gridBits (groups x) (rank x) (precision x) + pairBits x.1 x.2.1 (groups x) (rank x))) :
    run (switchGates q q' x) (packGrid x ψ) = packGrid x
      (run (switchCircuit (precision x) (pairBits x.1 x.2.1 (groups x) (rank x)) (axesOrder x) q q') ψ) := by sorry

theorem physical_run (q q' : Bool) (x : Input)
    (v : Digital (2^precision x) x.1 x.2.1 (groups x) (rank x)) :
    let W := digitalWires (precision x) x.1 x.2.1 (groups x) (rank x)
    let U := gridDFTList (2^precision x) (States x.1 x.2.1 (groups x) (rank x)) (axesOrder x)
    run (switchGates q q' x) (packGrid x (W v)) = packGrid x (W (switch U q q' v)) := by sorry

theorem initial_error (q q' : Bool) (x : Input) (v : W x.1 x.2.1 (groups x) (rank x)) :
    let y := fun b => packGrid x (initialGrid (precision x) x.1 x.2.1 (groups x) (rank x) b v)
    ‖run (switchGates q q' x) (y q) - y q'‖ =
      ‖changeDefect (k:=x.1) (l:=x.2.1) (2^precision x) (axesOrder x) q q' v‖ := by sorry

end FourierSchur.OriginalAlphabet.GridPrinter.Request

end
end

-- Original Alphabet Threshold Entries
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fraction (n j : ℕ) : 0 ≤ part n j ∧ part n j < 1 := by sorry

theorem offset_eq (n j : ℕ) : offset n j = π - π*part n j := by sorry

theorem bounds (n j : ℕ) : |offset n j| ≤ 4 ∧ |turn n j| ≤ 4 := by sorry

theorem part_exact (hn : Small n) (hj : Fast j) : Exact (fun z => part (n z) (j z)) := by sorry

theorem product (hn : Small n) (hj : Fast j) :
    Printable (fun z => π*part (n z) (j z)) := by sorry

theorem offset_print (hn : Small n) (hj : Fast j) :
    Printable (fun z => offset (n z) (j z)) := by sorry

theorem turn_print (hn : Small n) (hj : Fast j) :
    Printable (fun z => turn (n z) (j z)) := by sorry

theorem reduced (n j : ℕ) :
    Complex.exp ((slope n j:ℂ) * Complex.I) = -Complex.exp ((turn n j:ℂ) * Complex.I) := by sorry

def pulse (n j : ℕ) (x : Bits 1) := slope n j * (x 0).toNat

theorem slope_printer (hn : Small n) (hj : Fast j) (hq : Small q) :
    ∃ A : α → Numerators 1, Fast A ∧
      ∀ z, Accurate (diag (pulse (n z) (j z))) (A z) (q z) := by sorry

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem matrices : Nonempty Matrices := by sorry

theorem ramp_stream (T : Matrices) (w : Fin k ↪ Fin n) (f : ℕ → Tape)
    (hf : ∀ i : Fin k, f i.val = recordOne (w i).val (T.S (⟨k-i.val⟩,j,⟨p⟩))) :
    Stream p (ramp w (slope k j)) ((List.range k).flatMap f) := by sorry

def sweep (n j : ℕ) := ramp (Function.Embedding.refl (Fin n)) (slope n j)

def sweepTape (T : Matrices) (x : Arg) :=
  (List.range x.1.val).flatMap (fun i =>
    recordOne i (T.S (⟨x.1.val-i⟩,x.2.1,x.2.2)))

def downTape (T : GridPrinter.Tables) (x : Arg) :=
  (List.range x.1.val).flatMap (GridPrinter.slopeTape T x.1.val x.2.2.val)

def closeTape (T : Matrices) (x : Arg) := recordOne 0 (T.C x)

theorem sweep_fast (T : Matrices) : Fast (sweepTape T) := by sorry

theorem down_fast (T : GridPrinter.Tables) : Fast (downTape T) := by sorry

theorem close_fast (T : Matrices) : Fast (closeTape T) := by sorry

theorem sweep_stream (T : Matrices) (n j p : ℕ) :
    Stream p (sweep n j) (sweepTape T (⟨n⟩,j,⟨p⟩)) := by sorry

theorem down_stream (T : GridPrinter.Tables) (n j p : ℕ) :
    Stream p (down n) (downTape T (⟨n⟩,j,⟨p⟩)) := by sorry

theorem close_stream (T : Matrices) (b j p : ℕ) :
    Stream p (close b j) (closeTape T (⟨b+1⟩,j,⟨p⟩)) := by sorry

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem width_fast : Fast width := by sorry

theorem read (C : ∀ x, Circuit (width x)) (hc : ∀ x, width x ≤ (C x).length) :
    Writes (charge parameters C) (query parameters) (fun t => code (argAt t)) := by sorry

theorem uniform_stream {C : ∀ x, Circuit (width x)} (hc : ∀ x, width x ≤ (C x).length)
    {f : Arg → Tape} (hf : Fast f) (he : ∀ t, Stream t.2 (C t.1) (f (argAt t))) :
    Generation.Uniform parameters width C := by sorry

theorem sweep_uniform : Generation.Uniform parameters width (fun x => sweep (width x) (limit x)) := by sorry

theorem down_uniform : Generation.Uniform parameters width (fun x => down (width x)) := by sorry

theorem qft_uniform : Generation.Uniform parameters width (fun x => transform (width x)) := by sorry

theorem subtract_uniform : Generation.Uniform parameters width
    (fun x => subtract (width x) (limit x)) := by sorry

def core (x : ℕ) : Circuit (width x) :=
  subtract (width x) (limit x) ++ down (width x) ++ dagger (subtract (width x) (limit x)) ++
    dagger (down (width x))

theorem core_uniform : Generation.Uniform parameters width core := by sorry

theorem charged (x : ℕ) : width x ≤ (program x).length := by sorry

theorem uniform : Generation.Uniform parameters width program := by sorry

theorem inverse_uniform :
    Generation.Uniform parameters width (fun x => dagger (program x)) := by sorry

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (slotAt b l i (.inl z)).val = z.val+(b+1)*i.val := by sorry

theorem word_length (k l b j : ℕ) : (word k l b j).length = k*(letter b j).length := by sorry

theorem cost (k l b j : ℕ) (hb : 1 ≤ b) : (word k l b j).length ≤ parityCost k b := by sorry

theorem sign_letter (e : s = 2^b) (h : j ≤ s) (v : Space (b+1)) (x : Bits (b+1)) :
    run (letter b j) v x = sign (inside h) (letterIndex e x) * v x := by sorry

theorem sign_site (e : s = 2^b) (h : j ≤ s) (i : Fin k)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (atSite l b j i) v x = sign (inside h) ((pairIndex k l e x).1 i) * v x := by sorry

theorem sign_list (e : s = 2^b) (h : j ≤ s) (t : List (Fin k)) (ht : t.Nodup)
    (v : Space (dataSize k l b)) (x : Bits (dataSize k l b)) :
    run (t.flatMap (atSite l b j)) v x =
      (∏ i ∈ t.toFinset, sign (inside h) ((pairIndex k l e x).1 i)) * v x := by sorry

theorem word_run (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (v : PairSpace k l s) :
    run (word k l b j) (pairEncode k l e v.val) =
      pairEncode k l e (parity k l s (inside h) v).val := by sorry

end FourierSchur.OriginalAlphabet.Threshold

end
end

-- Original Alphabet Threshold Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem parse_key (x : Input) : parse (key x) = x := by sorry

def tag : Input ↪ ℕ := ⟨key,Function.LeftInverse.injective parse_key⟩
def parameters := binary tag
def size (x : Input) := dataSize x.1 x.2.1 x.2.2.1
def program (x : Input) : Circuit (size x) := word x.1 x.2.1 x.2.2.1 x.2.2.2

def localKey (x : Input) := if x.1 = 0 then Nat.pair 0 0 else Nat.pair x.2.2.1 x.2.2.2
def localWidth (x : Input) := Threshold.width (localKey x)
def part (x : Input) : Circuit (localWidth x) := Threshold.program (localKey x)

theorem fast_parse : Fast parse := by sorry

theorem fast_size : Fast size := by sorry

theorem fast_key : Fast localKey := by sorry

theorem part_uniform : Generation.Uniform parameters localWidth part := by sorry

theorem length_bound (f : ℕ → ℕ → ℕ) (x : Input) :
    f (localKey x).unpair.1 (localKey x).unpair.2 ≤ x.1*f x.2.2.1 x.2.2.2 + f 0 0 := by sorry

theorem part_size (x : Input) : (part x).length ≤ (program x).length + (letter 0 0).length := by sorry

theorem count_bound (x : Input) : x.1 ≤ (program x).length := by sorry

abbrev W := charge parameters program
abbrev Q := query parameters

theorem read_header : Writes W Q (fun t => code t.1) := by sorry

theorem read_count : Writes W Q (fun t => code (Ix.mk t.1.1)) := by sorry

theorem read_rows : ∃ L : ∀ x, List (Slot (localWidth x)), (∀ x, (L x).map Slot.g = part x) ∧
    Writes W Q (fun t => code (TMAdjoint.rows (L t.1) t.2).2) := by sorry

end FourierSchur.OriginalAlphabet.Threshold.Parity

end
end

-- Pulse Slot Copy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      run C (ket (join x (zeros s))) = ket (join x (x ∘ e)) := by sorry

theorem marked_element (V : Circuit M) (x y : Bits M) (a b : Bits s) :
    ⟪ket (join y b),run (place (flat M s) V) (ket (join x a))⟫_ℂ =
      if b = a then ⟪ket y,run V (ket x)⟫_ℂ else 0 := by sorry

def protectedRow (e : Fin s → Fin M) (V : Circuit M) (W : Circuit (M+s)) : Prop :=
  ∀ x y : Bits M, ⟪ket (join y (zeros s)),run W (ket (join x (zeros s)))⟫_ℂ =
    if y ∘ e = x ∘ e then ⟪ket y,run V (ket x)⟫_ℂ else 0

theorem protect_row (e : Fin s → Fin M) (V : Circuit M) :
    ∃ W : Circuit (M+s), W.length ≤ V.length + 2*s ∧ protectedRow e V W := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Threshold Parity TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cell_fast : Fast (fun x : (ℕ × ℕ) × Rows Entry => cell x.1.1 x.1.2 x.2) := by sorry

theorem tape_fast : Fast tape := by sorry

theorem cell_stream {b j m k : ℕ} (l : ℕ) (i : Fin k) (L : List (Slot m))
    (hm : m=b+1) (hL : HEq (L.map Slot.g) (letter b j)) (q : ℕ) :
    Stream q (atSite l b j i) (cell b i.val (TMAdjoint.rows L q).2) := by sorry

theorem stream (x : Input) (L : List (Slot (localWidth x))) (hL : L.map Slot.g = part x) (q : ℕ) :
    Stream q (program x) (tape (⟨x.1⟩,x.2.2.1,(TMAdjoint.rows L q).2)) := by sorry

theorem uniform : Generation.Uniform parameters size program := by sorry

theorem inverse_uniform :
    Generation.Uniform parameters size (fun x => dagger (program x)) := by sorry

theorem realization (k l : ℕ) {s b j : ℕ} (e : s=2^b) (h : j ≤ s) (hb : 1 ≤ b) :
    let c := program (k,l,b,j)
    c.length ≤ parityCost k b ∧ ∀ v : PairSpace k l s,
      run c (pairEncode k l e v.val) = pairEncode k l e (parity k l s (inside h) v).val := by sorry

end FourierSchur.OriginalAlphabet.Threshold.Parity

end
end

-- Pulse Slot Copy Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    padInput h (code x) ∘ signalWire h = code x.1 := by sorry

theorem copied_entry (h : width (S × R) ≤ M) (V : Circuit M)
    (W : Circuit (M+width S)) (hp : protectedRow (signalWire h) V W) (x y : S × R) :
    entry (h.trans (Nat.le_add_right _ _)) W x y =
      if y.1 = x.1 then entry h V x y else 0 := by sorry

theorem copied_sum {I J : Type} [Fintype I] [Fintype J] (h : width (S × R) ≤ M)
    (V : Circuit M) (W : Circuit (M+width S)) (hp : protectedRow (signalWire h) V W)
    (x : I → S × R) (y : J → S × R) (hx : ∀ i j, (y j).1 = (x i).1)
    (a : I → ℂ) (b : J → ℂ) :
    let u := ∑ i, a i • ket (code (x i))
    let v := ∑ j, b j • ket (code (y j))
    ‖PulseCompact.defect W (h.trans (Nat.le_add_right _ _)) u v‖ =
      ‖PulseCompact.defect V h u v‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Opening Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fast_b : Fast b := by sorry

theorem fast_n (a : ℝ) : Fast (n a) := by sorry

theorem fast_label : Fast label := by sorry

theorem fast_setup (dual : Bool) : Fast (setup dual) := by sorry

theorem fast_width (a : ℝ) : Fast (width a) := by sorry

theorem fast_local : Fast Threshold.Parity.key := by sorry

theorem sign_uniform : Generation.Uniform parameters data signGates := by sorry

theorem read_input : Writes (charge parameters signGates) (query parameters) (fun t => code t.1) := by sorry

theorem block_uniform (a : ℝ) : Generation.Uniform parameters (width a) (signBlock a) := by sorry

theorem open_uniform (a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (width a) (openGates a dual) := by sorry

end FourierSchur.OriginalAlphabet.Opening

end
end

-- Pulse Slot Copy Faithful
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ‖defect V h (x.start b hu hu') (y.start b hu hu')‖ := by sorry

theorem protected_faithful (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) :
    ∃ W : Circuit (M+width (Signals (2^w) κ τ)),
      W.length ≤ V.length + 2*width (Signals (2^w) κ τ) ∧
      protectedRow (signalWire e) V W ∧
      faithful hr hb h U (e.trans (Nat.le_add_right _ _)) W := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    spill B (slots z) x = saved B z.q x := by sorry

theorem passive_rows {z w : Frame p u m K} (hz : blocked z = false) (hv : visible z = visible w)
    (ho : ∀ a, a ∉ occupied z.q → z.x a = w.x a) (t : Fin m) (ht : selected z t = false) :
    (opened z).2.1 t = (opened w).2.1 t := by sorry

theorem opened_keys {z w : Frame p u m K} (hv : visible z = visible w) :
    (fun t => ((opened z).2.1 t).1) = (fun t => ((opened w).2.1 t).1) := by sorry

def Compatible (B : ℕ) (q : Requests p K) (z w : Modes p u) (x y : Source p 0 k) : Prop :=
  (∀ a, a ∉ occupied q → z a = w a) ∧ mask x = mask y ∧ saved B q x = saved B q y

theorem frame_iff (B : ℕ) (c d : Header τ) (z w : Frame p (4*κ) m K)
    (v v' : Spare p l) (x y : Source p 0 k) (hz : blocked z = false)
    (hq : mask x = mask y → z.q = w.q) :
    Agree (wired B c z v x) (wired B d w v' y) ↔
      c = d ∧ v = v' ∧ Compatible B z.q z.x w.x x y := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Opening Combined TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Generation.Uniform parameters (width a) (gates a dual flip) := by sorry

theorem inverse_uniform (a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (width a) (fun x => dagger (gates a dual flip x)) := by sorry

theorem charge (a : ℝ) (dual flip : Bool) (x : Input) (hb : 1 ≤ b x) :
    (gates a dual flip x).length ≤
      (if flip then parityCost x.1 (b x) else 0) +
        walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a := by sorry

def dressed (h : j ≤ s) (flip : Bool) (v : PairSpace k l s) :=
  if flip then parity k l s (inside h) v else v

theorem prepare_reset (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (h : j ≤ s) (a : ℝ) (dual flip : Bool) (v : PairSpace k l s) :
    let x := (k,l,L,d,j)
    let D := library.sampler e hL a
    let start := clean _ (seed a x) (pairEncode k l e v.val)
    let target := packets e (Hot.key e hL a) (seededData dual D (dressed h flip v))
    let C := gates a dual flip x
    run C start = target ∧ run (dagger C) target = start := by sorry

end FourierSchur.OriginalAlphabet.Opening

end
end

-- Pulse Slot Sparse Elements
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ReachPad (show n ≤ N by omega) (ket x) = ket (tailBits h x (zeros a)) := by sorry

theorem one_transfer {S R : Type} [Encoding S] [Encoding R] (e : width (S × R) ≤ M)
    (V : Circuit M) (x y : S × R) :
    transfer e V [(x,y)] (zeros _) (zeros _) = entry e V x y := by sorry

theorem slot_cross (e : Model.Layout N n a) (r s : Bits a) (v w : Space n) :
    ⟪slot e r v,slot e s w⟫_ℂ = if r = s then ⟪v,w⟫_ℂ else 0 := by sorry

theorem front_coeff (e : n ≤ M) (V : Circuit M) (x y : Bits n) (r s : Bits m) :
    coeff (Nat.add_le_add_left e m) (beside m V) (ket (concat r x)) (ket (concat s y)) =
      if s = r then coeff e V (ket x) (ket y) else 0 := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    request K x = request K y := by sorry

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
      if v = w then rowKernel K h U c q.x r.x x y else 0 := by sorry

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
    (support w).card ≤ (support z).card + K := by sorry

theorem ordinary_growth (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) : Growth K (ordinary p l K h U c) := by sorry

theorem other_growth (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (c : Header τ) : Growth K (other p k K h U c) := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Raw Shuffle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Fin.castAdd (m*v) (finProdFinEquiv (i,q)) := by sorry

theorem right (h : u+v = n) (i : Fin m) (q : Fin v) :
    separate m h (finProdFinEquiv (i,finCongr h (Fin.natAdd u q))) =
      Fin.natAdd (m*u) (finProdFinEquiv (i,q)) := by sorry

def address (m n u v q : ℕ) : ℕ :=
  if q < m*n then
    if q%n < u then q%n + u*(q/n)
    else m*u + ((q%n-u)+v*(q/n))
  else q

theorem inside (h : u+v = n) (i : Fin (m*n)) :
    address m n u v i.val = (separate m h i).val := by sorry

theorem plus (h : u+v = n) : m*u + m*v = m*n := by sorry

def wires (m a : ℕ) (h : u+v = n) : Equiv.Perm (Fin (m*n+a)) :=
  padWires (separate m h) a rfl (congrArg (· + a) (plus h))

theorem wires_address (h : u+v = n) (i : Fin (m*n+a)) :
    address m n u v i.val = (wires m a h i).val := by sorry

def layout (e : Equiv.Perm (Fin N)) : Layout N N 0 :=
  (Equiv.sumEmpty _ _).trans e

theorem place_eq (e : Equiv.Perm (Fin N)) (C : Circuit N) :
    place (layout e) C = relabel e C := by sorry

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Slot Sparse Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖ketSum f x‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem ketSum_coeff (e : n ≤ N) (U : Circuit N) (f : I → Bits n) (x y : I → ℂ) :
    (coeff e U (ketSum f x) (ketSum f y)).re =
      ∑ j, ∑ i, (star (y j) * (x i * coeff e U (ket (f i)) (ket (f j)))).re := by sorry

theorem kept_bound (h : n ≤ N) (e : m ≤ M) (U : Circuit N) (V : Circuit M)
    (u : Bits n) (v : Bits m) (z : ℂ) (hh : run U (ReachPad h (ket u)) = ReachPad h (ket u)) :
    (star z * (z * coeff e V (ket v) (ket v))).re ≤
      (star z * (z * coeff h U (ket u) (ket u))).re := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    start (actual c side i hi) = preset c side (compress m i) := by sorry

theorem compress_inj {i j : Dense p k l κ} (hi : fits m i) (hj : fits m j)
    (he : compress m i = compress m j) : i = j := by sorry

theorem no_overflow (c : Header τ) (side : Bool) (i : Dense p k l κ) (hi : fits m i)
    (hc : (support i.1).card + K ≤ m) :
    blocked (frame K (actual c side i hi).2) = false := by sorry

def setupPrice (p m k l κ τ : ℕ) :=
  192*(2+(0+(2+0))+0) + 3*(width (Basis p m k l κ) + width (Raw p m k l κ τ))

theorem setup (p m k l κ : ℕ) (c : Header τ) (side : Bool) :
    Reach (fun i : Basis p m k l κ => ket (code i))
      (fun i => ket (code (preset c side i))) (setupPrice p m k l κ τ) := by sorry

def Represents (m K : ℕ) (A : Dense p k l κ → Dense p k l κ → ℂ)
    (e : width (Basis p m k l κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ i j, (support i.1).card + K ≤ m → fits m j →
    entry e C (compress m i) (compress m j) = A i j

theorem raw_first {h : rowWidth k m B κ τ ≤ M} {U : Circuit M}
    {e : width (Raw p m k l κ τ) ≤ N} {C : Circuit N}
    (hc : Executes (start (p:=p) (k:=k) (l:=l)) (first K B) h U e C)
    (c : Header τ) (i j : Dense p k l κ) (hi : (support i.1).card + K ≤ m) (hj : fits m j) :
    entry e C (preset c false (compress m i)) (preset c false (compress m j)) =
      ordinary p l K h U c i j := by sorry

theorem raw_second {h : rowWidth l m B κ τ ≤ M} {U : Circuit M}
    {e : width (Raw p m k l κ τ) ≤ N} {C : Circuit N}
    (hc : Executes (start (p:=p) (k:=k) (l:=l)) (second K B) h U e C)
    (c : Header τ) (i j : Dense p k l κ) (hi : (support i.1).card + K ≤ m) (hj : fits m j) :
    entry e C (preset c true (compress m i)) (preset c true (compress m j)) =
      other p k K h U c i j := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Raw Shuffle TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun x => address (m x) (n x) (u x) (v x) (q x)) := by sorry

def bits (x : Input) := min (Nat.clog 2 x.2.2.2.2) (b x+1)
def spare (x : Input) := b x+1-bits x

theorem row (x : Input) : bits x + spare x = b x+1 := by sorry

def perm (a : ℝ) (x : Input) : Equiv.Perm (Fin (width a x)) :=
  wires (x.1+x.2.1) (seed a x) (row x)

def gateAddress (x : Input) (q : ℕ) :=
  address (x.1+x.2.1) (b x+1) (bits x) (spare x) q

theorem fast_bits : Fast bits := by sorry

theorem fast_n : Fast (fun x : Input => b x+1) := by sorry

theorem difference (hn : Fast n) (hu : Fast u) : Fast (fun x => n x - u x) := by sorry

theorem fast_spare : Fast spare := by sorry

theorem fast_count : Fast (fun x : Input => x.1+x.2.1) := by sorry

theorem fast_gateAddress : Fast (fun y : Input × ℕ => gateAddress y.1 y.2) := by sorry

theorem read_input {N : Input → ℕ} (C : ∀ x, Circuit (N x)) :
    Writes (charge parameters C) (query parameters) (fun t => code t.1) := by sorry

theorem uniform_relabel {N : Input → ℕ} {C : ∀ x, Circuit (N x)}
    (e : ∀ x, Equiv.Perm (Fin (N x))) (f : Input → ℕ → ℕ)
    (hf : Fast (fun y : Input × ℕ => f y.1 y.2))
    (he : ∀ x, ∀ i : Fin (N x), f x i.val = (e x i).val)
    (hN : Fast N) (h : Generation.Uniform parameters N C) :
    Generation.Uniform parameters N (fun x => relabel (e x) (C x)) := by sorry

def program (a : ℝ) (dual flip : Bool) (x : Input) : Circuit (width a x) :=
  relabel (perm a x) (Opening.gates a dual flip x)

theorem uniform (a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (width a) (program a dual flip) := by sorry

theorem inverse_uniform (a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (width a) (fun x => dagger (program a dual flip x)) := by sorry

theorem length (a : ℝ) (dual flip : Bool) (x : Input) :
    (program a dual flip x).length = (Opening.gates a dual flip x).length := by sorry

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Original Alphabet Raw Encoding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      read (rawWires k l j) x i q := by sorry

theorem packed_left (x : Words k l j) (i : Fin k) (q : Fin (width (Fin j))) :
    packed x (finProdFinEquiv (Fin.castAdd l i,q)) = code (x.1 i) q := by sorry

theorem packed_right (x : Words k l j) (i : Fin l) (q : Fin (width (Fin j))) :
    packed x (finProdFinEquiv (Fin.natAdd k i,q)) = code (x.2 i) q := by sorry

theorem original_expansion (x : Joint k l j) :
    original x = ∑ i, x i • ket (packed i) := by sorry

theorem binary (e : s = 2^b) (h : j ≤ s) (x : Bits (rawBits k l j)) :
    (join x (zeros (zeroBitsCount k l j b)) ∘ (expandWires k l e h).symm) ∘
      (separate (k+l) (extra_eq e h)).symm =
    join (x ∘ (sequenced k l j).symm) (zeros ((k+l)*extra j b)) := by sorry

theorem separate_state (e : s = 2^b) (h : j ≤ s) (x : Space (rawBits k l j)) :
    PulseRoutePlace.transport (separate (k+l) (extra_eq e h))
      (PulseRoutePlace.transport (expandWires k l e h)
        (clean _ (zeroBitsCount k l j b) x)) =
    clean _ ((k+l)*extra j b) (PulseRoutePlace.transport (sequenced k l j) x) := by sorry

theorem separate_encode (e : s = 2^b) (h : j ≤ s) (x : Joint k l j) :
    PulseRoutePlace.transport (separate (k+l) (extra_eq e h))
      (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) x)) =
    clean _ ((k+l)*extra j b) (original x) := by sorry

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Slot Sparse Skip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖defect U h (ketSum f x) (ketSum f y)‖ ≤ ‖defect V e (ketSum g x) (ketSum g y)‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Bridge Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem Small.mono {x : Vec p k l κ} {a b : ℕ} (hx : Small a x) (hab : a ≤ b) : Small b x := by sorry

def project (m : ℕ) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun i => if fits m i then x i else 0

theorem project_apply (m : ℕ) (x : Vec p k l κ) (i : Dense p k l κ) :
    project m x i = if fits m i then x i else 0 := by sorry

theorem project_small (m : ℕ) (x : Vec p k l κ) : Small m (project m x) := by sorry

theorem project_eq {x : Vec p k l κ} (hx : Small m x) : project m x = x := by sorry

def encode (m : ℕ) (x : Vec p k l κ) : HW p m k l κ :=
  ∑ i, x i • ket (code (compress m i))

def storeVec (m : ℕ) (x : Vec p k l κ) : HW p m k l κ := encode m (project m x)

theorem encode_norm_sq {x : Vec p k l κ} (hx : Small m x) :
    ‖encode m x‖^2 = ‖x‖^2 := by sorry

theorem encode_norm {x : Vec p k l κ} (hx : Small m x) : ‖encode m x‖ = ‖x‖ := by sorry

theorem capacity_loss (m : ℕ) (x : Vec p k l κ) :
    ‖storeVec m x‖^2 + ‖x-project m x‖^2 = ‖x‖^2 := by sorry

theorem encode_inner {x y : Vec p k l κ} (hx : Small m x) (hy : Small m y) :
    ⟪encode m y,encode m x⟫_ℂ = ⟪y,x⟫_ℂ := by sorry

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fast_convert : Fast convert := by sorry

theorem convert_facts (N : ι → ℕ) (x : Item p) : convert (facts N x) = info N x := by sorry

def layout (N : ι → ℕ) (x : Item p) :=
  promote (front (2*p x.1+4) (N x.1)) (bitLayout (addresses (p x.1) x.2))

def piece (C : ∀ x : Item p, Circuit (N x.1+1)) (x : Item p) :=
  place (layout N x) (C x)

theorem piece_uniform {C : ∀ x : Item p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag (count p))) _ C) :
    Generation.Uniform (binary (unit tag (count p))) _ (piece C) := by sorry

def table (C : ∀ x : Item p, Circuit (N x.1+1)) (x : ι) : Circuit (2*p x+4+N x) :=
  Printer.assemble (N:=fun y => 2*p y+4+N y) (piece C) x

theorem uniform {C : ∀ x : Item p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag (count p))) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag (count p))) _ (table C) := by sorry

theorem inverse_uniform {C : ∀ x : Item p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag (count p))) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag (count p))) _ (fun x => dagger (table C x)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Twos

end
end
