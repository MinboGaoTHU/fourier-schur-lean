import Reference.Interactions.PriceChecked
import Reference.RowOperations.RowCutBound
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Interactions.LedgerChosen
import Reference.TensorPowers.ControlledTransform
import Reference.Gaussian.StatePreparation
import Reference.RowOperations.RowRecursionPathRead
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.MatrixMultiplication.RationalRank
import Reference.Foundations.ErrorBounds
import Reference.Synthesis.UniformSynthesis
import Reference.SchurTransform.RefinementCircuit
import Reference.Interactions.PhaseLogCalls
import Reference.Uniformity.GeneratedCircuits
set_option Elab.async true

-- Interaction Layer Ledger Narrow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Carry the physical pulse bills through the narrow transport,
including the chronological phase script. Layout and the stage price
are required on the actual digital rows built by the compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QueryNarrow
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsControl PrefixCoordinates
variable {J X I : Type} [Fintype J] [Nonempty J] {n k d w m L p r : ℕ}
  {A C : ℝ} (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
  (stage : I → Stage k d) (extra : I → O k d → Prop)

theorem decorate (hL : 4 ≤ L) {xs : List I} {ts : List (J → O k d)}
    (ht : List.Forall₂ (fun i T => ∀ j, Works w L p r (A+1) C (stage i) (T j) ∧
      extra i (T j)) xs ts) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, Checked P X L p r A C y := by sorry

theorem controlled_rows (hL : 4 ≤ L) (xs : List I) (T : J → O k d)
    (ht : ∀ j, ∃ Ws, List.Forall₂ (fun i W => Works w L p r (A+1) C (stage i) W ∧
      extra i W) xs Ws ∧ Ws.reverse.prod = T j) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧ ∀ j, total ys j = T j := by sorry

end FourierSchur.InteractionLayerPrice.Pulses

namespace FourierSchur.InteractionLayerPrice.Pulses
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by sorry

end FourierSchur.InteractionLayerPrice.Pulses
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsLayer
open QuerySegmentsRows QueryPulseThreshold QuerySegmentsBank QueryPulse
open QueryPhysical PrefixCoordinates Model
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L r M D G R t : ℕ}
  [Nonempty (Fin d)] {A C δ : ℝ} {lib : Library}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_query (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : threshold (A+6) C r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) C r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) C r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (_hR : R ≤ L^t) :
    ∃ ys : List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (C+1))),
      ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L 2 r (A+6) (C+1) y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {b f : ℕ}, b ≤ L^t → f ≤ M*L^t →
        (∀ y ∈ ys, Wired P X (callBits L (A+6) C r) M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → (∀ x j, QueryNarrow.Supported w (v x j)) →
          Paid lib (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (peak M D G) (Real.exp (-A*L)) := by sorry

end FourierSchur.InteractionLayerPrice.Pulses
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsSession (WellFormed Layers)
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_run (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) (hP : RealEncoding P)
    (l : List Query) (hl : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      ((∀ q ∈ l, QuerySegmentsSession.Priced P X M D L r t A (ys q)) →
        ∀ v : X → J → Full k d, normalized P v →
          Ready h (family k d) (QueryNarrow.domain w) l v →
          Paid lib (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (PhaseLogCalls.run (family k d)
              (l.map (PhaseLogRetained.scale (-(h j))))) (v x j)))
            (l.length * (M * L^(pulseDegree (A+6) 1 r + 4*t + 18)))
            (l.length * (M * L^(pulseDegree (A+6) 1 r + 4*t + 18))) (peak M D G)
            (l.length * Real.exp (-A*L))) := by sorry

end FourierSchur.InteractionLayerPrice.Pulses
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsSession (WellFormed Layers)
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem narrow_basis (hP : RealEncoding P) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
    ∀ {M D G R t : ℕ} {δ : ℝ} {lib : Library},
    0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
    ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    Bank lib (callBits L (A+4+6) 1 r) M d D G R δ →
    δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) → 2 ≤ t → G ≤ L^t → R ≤ L^t →
    ∃ (l : List Query) (ys : Query → Layers J k d w L r (A+4)),
      l.length ≤ L^3 ∧ Inside (-1) l ∧
      (∀ q ∈ l, WellFormed P X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ l, QuerySegmentsSession.Priced P X M D L r t (A+4) (ys q)) →
        ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        Paid lib (fun i => pack P (data (fun _ => 0) (x i))) (fun i => pack P (data h (x i)))
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21))
          (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)) (peak M D G) (Real.exp (-A*L))) := by sorry

end FourierSchur.InteractionLayerPrice.Pulses
end

end

-- Interaction Layer Length Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One prescribed phase script in every positive length sector.
The threshold and pulse precision are chosen once. The input index
may include all length sectors and arbitrary coherent references. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsSession QuerySegmentsBank
open QuerySegmentsTargets QueryPulseThreshold QueryPhysical QueryPulse
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open QuerySegmentsRotation (source)
open QueryCapacityPack (embed real_encoding)
variable {k d w M D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library} {X : Type}

def tag (_ : Unit) : Model.Bits 0 := fun _ => false

theorem tag_injective : Function.Injective tag := by sorry

def carrier (k d : ℕ) := embed d (source k) tag_injective

def bill (M L r t : ℕ) (A : ℝ) (l : List Query) :=
  l.length * (M * L^(pulseDegree (A+4+6) 1 r + 4*t + 18))

variable [Nonempty (Fin d)]

def start (x : QuerySegmentsTargets.Coeff Unit k d) :=
  pack (carrier k d) (data (fun _ => 0) x)

def stop (l : List Query) (x : QuerySegmentsTargets.Coeff Unit k d) :=
  pack (carrier k d) (fun j => op k d (PhaseLogCalls.run (family k d) l)
    (data (fun _ => 0) x j))

theorem sector_session (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Query → Layers Unit k d w L r (A+4),
      (∀ q ∈ program n p (-1), WellFormed (carrier k d) X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ program n p (-1), QuerySegmentsSession.Priced (carrier k d) X M D L r t (A+4) (ys q)) →
        ∀ x : X → QuerySegmentsTargets.Coeff Unit k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        TwoWay (fun i => start (x i))
          (fun i => stop ((program n p (-1)).map (scale (-h))) (x i))
          (bill M L r t A (program n p (-1)))
          ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Evolve Recover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover each original letter from the scan key, the idle register,
and a reverse query to the selected bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open InteractionLayerRoute (Slot box placeAt)
open QueryScan (Input len pair pair_mem)
variable {M m d : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g : Slot} {a : Fin rs.length}
  {i l : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

include hl hs hx
theorem recover_active (hj : 0 < g.j) (hc : g.j = (item rs a).I.card)
    (hk : (z i).1 = key e m (rs.get a)) (hK : len z i ≤ g.K)
    (h : (z l).1 = (z i).1) (p : Fin g.K) (hp : QueryScan.pos z l = p.val) :
    let c := slotChart e z g hj i (item rs a).I hc x
    let u := (lane g.K).symm ((z l).2,p)
    (c.take x u).val + (decodeKey (2*M) d (z l).1).2.1.toNat = (x (e l)).val := by sorry

theorem recover_site (hz : ∀ k, len z k ≤ M) (l : Fin (2*M)) (h : (z l).1 ≠ idle d l) :
    let K := box z l
    let j := (decodeKey (2*M) d (z l).1).2.2.toNat - (decodeKey (2*M) d (z l).1).2.1.toNat
    let b := (InteractionLayerRoute.address z l).2
    let g : Slot := ⟨K,j,b⟩
    let c := (z l).2
    ∃ hj : 0 < j, ∃ hp : QueryScan.pos z l < K, ∃ a : Fin rs.length, ∃ i,
    ∃ hc : j = (item rs a).I.card, InteractionLayerRoute.owner z g i ∧
      (z i).1 = key e m (rs.get a) ∧
      ((slotChart e z g hj i (item rs a).I hc x).take x ((lane K).symm (c,⟨_,hp⟩))).val +
        (decodeKey (2*M) d (z l).1).2.1.toNat = (x (e l)).val := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Route Strip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extract the active flag and the two endpoints directly from the
encoded key. The local digit and the row tests use these fields. -/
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

abbrev Keys (n d : ℕ) := QueryScan.Input n (keyBits n d)

def parts (d : ℕ) (z : Keys n d) (i : Fin n) := fields (decodeKey n d (z i).1)

def notices (d j : ℕ) (neg : Fin n → Bool) (z : Keys n d) : Letters n 2 :=
  fun i => switch (fitsCard j (parts d z i),neg i)

def shifts (z : Keys n d) (x : Fin n → Fin d) : Letters n (bits d) :=
  fun i => down (x i) (parts d z i).2.1

theorem parts_from {X : Type} {z : X → Keys n d}
    (hv : ∀ x i, RectMark.addr (decodeKey n d (z x i).1) = (z x i).1) :
    From z (fun x => parts d (z x)) 0 := by sorry

theorem notices_from {X : Type} {z : X → Keys n d}
    (hv : ∀ x i, RectMark.addr (decodeKey n d (z x i).1) = (z x i).1)
    (neg : Fin n → Bool) (j : ℕ) :
    From z (fun x => notices d j neg (z x)) (n*(testCost d+2)) := by sorry

theorem shifts_from {X : Type} {z : X → Keys n d}
    (hv : ∀ x i, RectMark.addr (decodeKey n d (z x i).1) = (z x i).1)
    (v : X → Fin n → Fin d) :
    From (fun x => (z x,v x)) (fun x => shifts (z x) (v x)) (n*downFee d) := by sorry

variable {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Keys (2*M) d} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

include hl hs hx
theorem range_parts (l : Fin (2*M)) :
    (parts d z l).2.1.toNat ≤ (x (e l)).val ∧
      (parts d z l).2.1.toNat ≤ (parts d z l).2.2.toNat := by sorry

theorem notices_live (hz : ∀ i, len z i ≤ M) (hi : owner z g i) (hj : g.j ≤ d) :
    fitsCard g.j (parts d z i) = true ↔ ∃ a, assigned e rs m z g a := by sorry

theorem shift_value (l : Fin (2*M)) :
    (shifts z (x ∘ e) l).val = (x (e l)).val - (decodeKey (2*M) d (z l).1).2.1.toNat := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Lane Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit fan-in-two gate budgets for both sorted joins at a scale.
The cost includes the address scan, the selected arm and every pad bit. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark
variable {M w K b N : ℕ}

def headFee (M w N : ℕ) := 2 + searchFee M w N (width (Index (2*M)))

theorem heads_from (M w K N : ℕ) :
    From (fun z : Input (2*M) w => z) (fun z => heads z K N) (headFee M w N) := by sorry

abbrev Shelf (M N b : ℕ) := Marks (2*M) × (Fin N → Head M) × Letters (2*M) b

def rosterFee (M K N : ℕ) := 2*M*2 + N*K*(2+2)

theorem roster_from (M K N b : ℕ) (c : Bool) :
    From (fun u : Shelf M N b => u) (fun u => roster u.1 u.2.1 K c u.2.2)
      (rosterFee M K N) := by sorry

def readFee (M w K N b : ℕ) :=
  (2*M * QueryScan.rate (2*M) w + headFee M w N) + rosterFee M K N +
    LabelRankJoin.cost (width (Pick M)) b (2*M) (N*K)

theorem readRows_from (M w K N b : ℕ) (c : Bool) :
    From (fun a : Base M w b => a) (fun a => readRows a.1 K N c a.2) (readFee M w K N b) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent implementation of a complete rotation, in the original
site-word encoding, with the routing and both copies of the branch
register charged. Different branches may carry different clock values. -/
set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model QueryPhysical QueryCapacity BitCircuit
open PrefixCoordinates (Sites)
open InteractionLayerEvolve (rects zoneSpace rotationKey rotation_bound frame_reach_clock Copies)
open QueryCapacityPack (embed Sector Seq)
open ElementaryFixed (quant)
open SchurControl (store)
variable {M d q n D w r b : ℕ} {X J : Type} [Fintype J]
  {P Q : Fin q → Finset (Sites M)} {c : Bool} {τ : J → Bits n}
  (e : Fin (2*M) ≃ Sites M) (p : ℕ) (blank : Fin d) (t : J → ℝ)

def turnFee (p M d n : ℕ) :=
  tagFee (2*M) d n + (768 + 3 * (n + width (Seq (2*M) d) + span p n (table M {d})))

theorem turn_load (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hτ : Function.Injective τ) (encoded : Copies τ (fun j => code (quant p (t j))))
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => store τ (fun j => rotating p (t j) e P Q blank (τ j) (v x j)))
      (turnFee p M d n) := by sorry

def cost (p M d n b : ℕ) := turnFee p M d n + width (QueryPhysical.Raw (2*M) b)

include blank in
theorem turn_layout (b : ℕ) (hr : d ≤ r) (ht : ∀ j, |t j| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (hτ : Function.Injective τ)
    (encoded : Copies τ (fun j => code (quant p (t j))))
    (u : X → J → QueryFlow.Sector (zoneSpace e (zone M c) d w)) :
    QuerySegmentsBank.Layout p M r D b (cost p M d n b)
      (fun x => embed d e hτ (WithLp.toLp 2 (fun j => QueryFlow.embed e _ (u x j))))
      (fun x => embed d e hτ (WithLp.toLp 2 (fun j =>
        total P Q d D (t j) (QueryFlow.embed e _ (u x j))))) := by sorry

def stamped (p : ℕ) (t : J → ℝ) (τ : J → Bits n) (j : J) :=
  NandCompiler.join (τ j) (code (quant p (t j)))

omit [Fintype J] in
theorem stamped_injective (hτ : Function.Injective τ) : Function.Injective (stamped p t τ) := by sorry

include blank in
theorem turn_clock (b : ℕ) (hr : d ≤ r) (ht : ∀ j, |t j| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (hτ : Function.Injective τ)
    (u : X → J → QueryFlow.Sector (zoneSpace e (zone M c) d w)) :
    QuerySegmentsBank.Layout p M r D b (cost p M d (n+width (ElementaryFixed.W p)) b)
      (fun x => embed d e (stamped_injective p t hτ)
        (WithLp.toLp 2 (fun j => QueryFlow.embed e _ (u x j))))
      (fun x => embed d e (stamped_injective p t hτ) (WithLp.toLp 2 (fun j =>
        total P Q d D (t j) (QueryFlow.embed e _ (u x j))))) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Share Lens
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An arbitrary family of rotations, one per coherent branch. The
partition, occupied groups, time, side and site chart can all change
between branches. Only the physical slot layout is shared. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity
open PrefixCoordinates (Sites)
open InteractionLayerEvolve (rotationKey rects chosen run rotStep full rotation_bound
  idle_arms turn_fits rotStep_hit rotation_pulse separated rotStep_idle rotStep_empty
  partial_run rotation_run rota zoneSpace Outside)
open InteractionLayerRoute (fullFrame fullBits rows lens full_fiber Packet indicator selectWord
  owner owner_size rotating span SlotBits table_nodup table_mem split_sum split_weight
  split_packed idle_good freq_idle idle_act total sweep table_map)
open NandCompiler (ket zeros)
variable {M d q n D w r p K j a : ℕ} {X : Type}
  {P Q : Fin q → Finset (Sites M)} {c : Bool}

open QuerySegmentsLayer (Full)
open QueryNarrow (localWord)
open InteractionLayerEvolve (rotation_arms)

def guarded (w : ℕ) (e : Fin (2*M) ≃ Sites M) (P Q : Fin q → Finset (Sites M))
    (v : Full M d) : Prop :=
  ∀ i, v ∈ localWord e (P i) d w ∧ v ∈ localWord e (Q i) d w

theorem guard_good (e : Fin (2*M) ≃ Sites M) (blank : Fin d)
    (h : Pulse (rects P Q d)) {i : Fin (2*M)} {l : Fin q} (hl : e i ∈ P l ∪ Q l)
    (hk : QueryScan.len (rotationKey e P Q) i ≤ K) (y : Sites M → Fin d) (hw : w ≤ D)
    {v : Full M d} (hv : guarded w e P Q v) :
    (selectWord (rotationKey e P Q) i K (fun _ => false)
      ((full (rotationKey e P Q) i e K blank y).slice v)).good D := by sorry

abbrev turnSlots (M d : ℕ) := InteractionLayerRoute.table M {d}

theorem rotation_at
    (f : Model.Layout (span p n (turnSlots M d)) (wiresCount p K d) a)
    (rest : SlotBits p → Bits n → Bits a)
    (hm : ∀ u t, rows p u t (turnSlots M d) = pack f (rest u t) (u ⟨K,d,j⟩))
    (hr : ∀ u v t, (∀ g ∈ turnSlots M d, g ≠ ⟨K,d,j⟩ → u g = v g) → rest u t = rest v t)
    (e : Fin (2*M) ≃ Sites M) (blank : Fin d) (t : ℝ) (ht : |t| ≤ 1) (hD : 0 < D)
    (h : Pulse (rects P Q d)) (he : ∀ l, P l ∪ Q l ⊆ zone M c)
    (hw : w ≤ D) (tag : Bits n) (v : Full M d) (hv : guarded w e P Q v)
    (k : Bits a) :
    idealStep p K d D (split f (rotating p t e P Q blank tag v) k)
      (split f (rotating p t e P Q blank tag (rotStep e P Q ⟨K,d,j⟩ D t v)) k) := by sorry

theorem rotations (p : ℕ) (e : X → Fin (2*M) ≃ Sites M) (blank : Fin d)
    (t : X → ℝ) (ht : ∀ x, |t x| ≤ 1) (hD : 0 < D)
    {q w : X → ℕ} {c : X → Bool} {P Q : ∀ x, Fin (q x) → Finset (Sites M)}
    (h : ∀ x, Pulse (rects (P x) (Q x) d)) (he : ∀ x l, P x l ∪ Q x l ⊆ zone M (c x))
    (hw : ∀ x, w x ≤ D) (tag : X → Bits n)
    (v : X → Full M d)
    (hv : ∀ x U, guarded (w x) (e x) (P x) (Q x)
      (run Prod.fst (rects (P x) (Q x) d) D (t x) U (v x))) :
    Schedule p D (requests M {d})
      (fun x => rotating p (t x) (e x) (P x) (Q x) blank (tag x) (v x))
      (fun x => rotating p (t x) (e x) (P x) (Q x) blank (tag x)
        (total (P x) (Q x) d D (t x) (v x))) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Evolve Mixture
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single cut slot on the whole, generally entangled, fiber of the
retained key. Each term of the sum is a genuine physical packet. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open QuerySegmentsTemplate InteractionLayerRoute QueryPhysical
open Model (Bits split)
open Control (pack)
open QueryScan (Input len)
open QueryCapacityPack (Sector)
open NandCompiler (ket zeros)
open ElementaryFixed (quant)
open BitCircuit (code width)
variable {M m d w n h D : ℕ} {S : Type} [DecidableEq S] [Fintype S]
  {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Input (2*M) (keyBits (2*M) d)} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {sizes : Finset ℕ}

abbrev cutWidth (n M d : ℕ) :=
  n + width (Input (2*M) (keyBits (2*M) d) × (Fin (2*M) → Fin (d+1)))

def fiberFrame (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (o : S → Bool)
    (rs : Layer S d) (m : ℕ) (sizes : Finset ℕ) (z : Input (2*M) (keyBits (2*M) d))
    (tag : Bits n) (v : Sector S d) :=
  ∑ x : {x // fiber e rs m z x}, v x.val • ket
    (rows p (cutBits p s e o rs m z x.val) (cutTag e z x.val tag) (table M sizes))

variable (p : ℕ) (s : Bool → ℝ) (tag : Bits n)
  (f : Model.Layout (span p (cutWidth n M d) (table M sizes)) (g.width p) h)
  (rest : SlotBits p → Bits (cutWidth n M d) → Bits h)
  (hproj : ∀ u t, rows p u t (table M sizes) = pack f (rest u t) (u g))
  (hsame : ∀ u v t, (∀ q ∈ table M sizes, q ≠ g → u q = v q) → rest u t = rest v t)
  (hsize : ∀ q ∈ table M sizes, 0 < q.j)
  (hz : ∀ k, len z k ≤ M) (hl : Level m rs) (hs : Static rs) (hr : Regular o rs)
  (hj : 0 < g.j) (hi : InteractionLayerRoute.owner z g i)
  (hk : (z i).1 = key e m (rs.get a)) (hc : g.j = (item rs a).I.card)

include hproj hsame hsize hz hl hs hr hi hk in
theorem split_fiber (y : S → Fin d) (v : Sector S d) (k : Bits h) :
    split f (fiberFrame p s e o rs m sizes z tag v) k =
      ∑ x : (slotChart e z g hj i (item rs a).I hc y).Kept (fiber e rs m z),
        indicator k (rest (cutBits p s e o rs m z x.val) (cutTag e z x.val tag)) •
        Packet.before p s ⟨signBit o rs a, mask z i g.K false, mask z i g.K true,
          (slotChart e z g hj i (item rs a).I hc x.val).slice v⟩ := by sorry

include hproj in
theorem split_spare (hj : 0 < g.j) (hn : ¬∃ a, assigned e rs m z g a) (o : S → Bool)
    (v : Sector S d) (k : Bits h) (D : ℕ) :
    let r := split f (fiberFrame p s e o rs m sizes z tag v) k
    Mixture p g.K g.j D s r r := by sorry

include hproj hsame hsize hz hl hs hr in
theorem cut_mixture (hj : 0 < g.j) {L : List Slot} (hn : g ∉ L)
    (y : S → Fin d) (t : ℝ) (hw : w ≤ D) (u : QueryFlow.Sector (sector e rs w))
    (k : Bits h) :
    let v (P : List Slot) := run o (item rs) D t (prior e rs m z P) (QueryFlow.embed e _ u)
    Mixture p g.K g.j D (clocks t)
      (split f (fiberFrame p (clocks t) e o rs m sizes z tag (v L)) k)
      (split f (fiberFrame p (clocks t) e o rs m sizes z tag (v (L ++ [g]))) k) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The iteration count is charged only to gates. It does not multiply
the workspace for the two predicates, the cyclic action, or growth. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits)
open SmallLayer (calls)
open SmallCycleControl (wires)
open SmallGrowth (costLayer)
variable {k n L : ℕ}

theorem round_charge {w g u v a z : ℕ}
    (r : ℕ) (hw : 1 ≤ w) (hg : g ≤ 70000000000000*w)
    (hu : u ≤ w) (hv : v ≤ 2*w) (ha : a ≤ 2000000000000000*w)
    (hz : z ≤ 50*w) :
    (2*r+1)*(g+u+(1+v))+r*a+z ≤ (r+1)*(3000000000000000*w) := by sorry

theorem stage_cost (hk : k+1 ≤ n) (h : bits n ≤ L) :
    costLayer k L L + wires k ≤ (calls k + 1)*(3000000000000000*work n L) := by sorry

def charge (n L : ℕ) : ℝ := 12000000000000000 * Real.sqrt n * (work n L : ℝ)

theorem charge_nonneg (n L : ℕ) : 0 ≤ charge n L := by sorry

theorem layer_le (hk : k+1 ≤ n) (h : bits n ≤ L) :
    ((costLayer k L L + wires k : ℕ) : ℝ) ≤ charge n L := by sorry

end FourierSchur.SmallCost

end
end

-- Row Recursion Erase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, line 6. Clean up the redundant full clock after the
residual stream has been put back in order. The relation on clocks is
deduced on support, without assuming a rectangular input for Insert. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionInsert
open Model BitCircuit RoutingCircuit AppendInsert
open AppendRoute (Reg stream residual)
open RowRecursion (lowerClock)
open RowRecursionSplit (readPrice read_length)
open RowRecursionLength (price count total)
open RowCut (Words)
open Finset (univ)
open NandCompiler (ket)
variable {M r d h w v : ℕ} {t : ℝ}

def clocksOK (i : Stage M r d) : Prop :=
  i.2.1.val + (univ.filter fun j => 0 < record i.1 false j).card = i.1.1.val

theorem clocks_on_support (ψ : Words (Source M r d h w)) (i : Stage M r d)
    (he : preGood M w r d h v t ψ i ≠ 0) : clocksOK i := by sorry

def merged (i : Stage M r d) := (lowerClock i.1, residual M i.2.2)

def ready (i : Stage M r d) := (residual M i.2.2,lowerReg i.1)

abbrev Stable (M r d : ℕ) := {i : Stage M r d // clocksOK i}

theorem restore (hc : r+d ≤ 2*M) :
    From (fun i : Stable M r d => ready i.val) (fun i => merged i.val)
      (readPrice M + price M) := by sorry

def erasePrice (M : ℕ) := 192*(0+(readPrice M+price M)) +
  3*(width ((Fin (M+1) × Bus M) × Bus M) + width (Bus M × Bus M))

theorem erase_exact (hc : r+d ≤ 2*M) :
    Reach (fun i : Stable M r d => ket (code (merged i.val)))
      (fun i => ket (inputBits i.val)) (erasePrice M) := by sorry

theorem erase_on_support (hc : r+d ≤ 2*M) (h w v : ℕ) (t : ℝ) :
    Reach (fun ψ : Words (Source M r d h w) =>
        ∑ i, preGood M w r d h v t ψ i • ket (code (merged i)))
      (fun ψ => loadInput (preGood M w r d h v t ψ)) (erasePrice M) := by sorry

end FourierSchur.RowRecursionInsert

end
end

-- Row Recursion Exit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2 on the physical row-extension ports. Both endpoint
norms are computed independently of the approximate circuit. Regrouping
repeated column indices preserves interference, including cancellation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model RectShift AppendInsert NandCompiler
open RowCut (Words)
variable {M r d h w : ℕ} {G δ : ℝ}

theorem entry_norm (hd : 2 ≤ d) (hsize : r+d ≤ 2*M)
    (ψ : Words (Source M r d h w)) :
    ‖entry (by omega) ψ‖ = ‖ψ‖ := by sorry

/-- With no rows left to append, the entry is the full output prefixed
by a zero path register. Removing this prefix preserves the norm. -/
theorem exit_norm (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (ψ : Words (Source M r d h w)) :
    ‖∑ x, ψ x • RectEncoder.output (by omega : 1 ≤ r+(d+h)) (AppendPort.label x)‖ =
      ‖ψ‖ := by sorry

theorem grouped {I X : Type} [Fintype I] [Fintype X] {n : ℕ}
    (f : I → X) (a : I → ℂ) (x : X → Space n) :
    let ψ : Words X := WithLp.toLp 2 (fun j => ∑ i, if j = f i then a i else 0)
    ∑ j, ψ j • x j = ∑ i, a i • x (f i) := by sorry

/-- The same circuit realizes the extension on arbitrary finite linear
combinations, with no additional gates or change in relative error. -/
theorem extension_of_step {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (he : Step (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu)
      (fun ψ => ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x)) G δ) :
    AppendPort.Extension M r d h w hu hs G δ := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical control for lines 5–7, with arbitrary stopped input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler Control ShuffleLift BitCircuit
open RowRecursionBoundary (branches packed zero_control)
open RowCut (Words)
open AppendInsert (Source)

variable {M r d h w v N m : ℕ} {t G δ : ℝ}

def Guarded (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (y : Words (Source M r d h w) → Space m)
    (G δ : ℝ) : Prop :=
  ∃ K, ∃ hx : region M d ≤ K, ∃ hy : m ≤ K, ∃ c : Circuit (K+1),
    let hp : flagged M d ≤ K+1 := by unfold flagged; unfold region at hx; omega
    (c.length:ℝ) ≤ G ∧
    (∀ ψ, ‖run c (ReachPad hp (ideal hd t v ψ)) -
      ReachPad (hy.trans (Nat.le_add_right K 1)) (y ψ)‖ ≤ δ * ‖ψ‖) ∧
    (∀ u : Words (Upper M r d),
        run c (ReachPad hp (liftWords (fun i => branchBits hd i true) u)) =
          slot (flat K 1) (fun _ => true) (ReachPad hx (liftWords (rawBits hd) u)))

theorem guard_suffix (hd : 1 ≤ d) {y : Words (Source M r d h w) → Space m}
    (s : Step (fun ψ => ‖ψ‖) (packed hd t v) y G δ) :
    Guarded hd t v y (1+22*G) δ := by sorry

theorem Guarded.step {hd : 1 ≤ d} {y : Words (Source M r d h w) → Space m}
    (s : Guarded hd t v y G δ) :
    Step (fun ψ => ‖ψ‖) (ideal hd t v) y G δ := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Child Iso
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The source and destination families at step 6 are isometric on the
entire live subspace independently of the implementation of the child
encoder or of the Hecke transformation. This includes repeated masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open Model NandCompiler BitCircuit CutWidthProjection AppendInsert
open RowRecursion (liftWords lift_norm same_mask)
open RowRecursionTail (bits bits_inj)
open RowCut (Words)
open CutLaw (act act_apply)
variable {M r c v d h w : ℕ} {t : ℝ}

def address (i : Live M r c v) :=
  NandCompiler.join (code (tag i.val)) (RectEncoder.input (AppendPort.resize (res i) (bound i)))

theorem address_inj (hs : r+c ≤ 2*M) :
    Function.Injective (address (M:=M) (r:=r) (c:=c) (v:=v)) := by sorry

theorem input_norm (hs : r+c ≤ 2*M) (α : Words (Live M r c v)) :
    ‖∑ i, α i • input i‖ = ‖α‖ := by sorry

def extend (α : Words (Live M r c v)) : Words (Outputs M r c) :=
  WithLp.toLp 2 (fun i => if hi : postWidth i ≤ v then α ⟨i,hi⟩ else 0)

theorem extend_norm (α : Words (Live M r c v)) : ‖extend α‖ = ‖α‖ := by sorry

theorem output_sum (hc : 1 ≤ c) (t : ℝ) (α : Words (Live M r c v)) :
    liftWords (bits hc) (act (encoder M r c t) (extend α)) = ∑ i, α i • output hc t i := by sorry

theorem output_norm (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    (α : Words (Live M r c v)) :
    ‖∑ i, α i • output (by omega) t i‖ = ‖α‖ := by sorry

theorem start_norm (hs : r+(d+h) ≤ 2*M) (v : ℕ) (t : ℝ) (ψ : Words (Source M r d h w)) :
    ‖start t v ψ‖ = ‖postGood M w r d h v t ψ‖ := by sorry

theorem grouped {I X : Type} [Fintype I] [Fintype X] {n m : ℕ}
    (x : X → Space n) (y : X → Space m)
    (h : ∀ α : Words X, ‖∑ i, α i • x i‖ = ‖∑ i, α i • y i‖)
    (f : I → X) (a : I → ℂ) :
    ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖ := by sorry

/-- Grouping permits repeated inputs and cancellation, irrespective of
the implementation of E. -/
theorem isometry (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    {I : Type} [Fintype I] (f : I → Live M r c v) (a : I → ℂ) :
    ‖∑ i, a i • input (f i)‖ = ‖∑ i, a i • output (by omega) t (f i)‖ := by sorry

end FourierSchur.RowRecursionChild

end
end

-- Recursion Node Trans Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert a circuit on the promised permutation subspace into a circuit
on arbitrary rectangular labels. The inverse Fourier transform supplies
the complete unit sphere, including entanglement of different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model NandCompiler RectShift GateBounds
open RectEncoder (Label input output)
open InitLaunch (Domain)
open YoungForm (young)
open FourierCode (code)
open RowHalving (permutation)
variable {M d v : ℕ} {g δ : ℝ}

def extend (a : Label M d v → ℂ) (p : Pairs M) : ℂ :=
  if h : Tableaux.height p.2.1 ≤ d ∧ Tableaux.width p.2.1 ≤ v then a ⟨p,h⟩ else 0

theorem extend_at (a : Label M d v → ℂ) (q : Label M d v) : extend a q.val = a q := by sorry

theorem extend_sum (a : Label M d v → ℂ) :
    ∑ p, ‖extend a p‖^2 = ∑ q, ‖a q‖^2 := by sorry

def realize (a : UnitVec (Label M d v)) : Domain M d v := by
  have hn : ‖WithLp.toLp 2 (Coherent.inverse (extend a.val))‖ = 1 := by
    rw [← Coherent.qft_norm,Coherent.qft_inverse,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      PiLp.norm_sq_eq_of_L2]
    exact (extend_sum a.val).trans (a.property.trans (one_pow _).symm)
  refine ⟨⟨Coherent.inverse (extend a.val),hn⟩,?_⟩
  intro p hp
  change qft young (Coherent.inverse (extend a.val)) p = 0
  rw [Coherent.qft_inverse,extend,dif_neg]
  omega

theorem realize_eq (a : UnitVec (Label M d v)) : coeff (realize a) = a.val := by sorry

theorem input_norm (a : Label M d v → ℂ) :
    ‖∑ q, a q • ket (input q)‖^2 = ∑ q, ‖a q‖^2 := by sorry

theorem output_norm (hd : 2 ≤ d) (a : Label M d v → ℂ) :
    ‖∑ q, a q • output (by omega : 1 ≤ d) q‖^2 = ∑ q, ‖a q‖^2 := by sorry

theorem of_domain (hd : 2 ≤ d)
    (h : Routed (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ) :
    Move (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ := by sorry

end FourierSchur.RecursionNodeTrans

end
end

-- Recursion Node Trans Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The final root conversion. An encoder for the root rectangle and a
single V of that size give the narrow Fourier transform and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model RectShift NandCompiler
open GateBounds (Pairs Images load qft narrow)
open RectEncoder (Label input output)
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (Encoder cap)
open YoungForm (young)
variable {M v : ℕ} {g G δ ε : ℝ}

theorem all_height (p : Pairs M) : Tableaux.height p.2.1 ≤ M := by sorry

theorem root (hm : 2 ≤ M)
    (enc : Move (fun q : Label M M v => ket (input q)) (output (by omega : 1 ≤ M)) g δ)
    (a : RoutedBoth (fun x : Domain M M v => InitWires.src x.val) (permutation hm) G ε) :
    (narrow Main.data M v).both (G+g) (ε+δ) := by sorry

theorem root_capped (hm : 2 ≤ M) (hv : 1 ≤ v)
    (enc : Encoder M M v (by omega) g δ)
    (a : RoutedBoth (fun x : Domain M M v => InitWires.src x.val) (permutation hm) G ε) :
    (narrow Main.data M v).both (G+g) (ε+δ) := by sorry

end FourierSchur.RecursionNodeTrans

end
end

-- Row Halving Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, Appendix D.4. Both rectangles used at the terminal
inverse extension fit the original capacity. Their widths are exactly
the cut width, even when the ceiling is active. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width rows boundary child retained)
variable {L M r v : ℕ} {A C : ℝ}

structure Input (L M r v : ℕ) : Prop where
  scale : 2 ≤ L
  large : (L^5)^2 ≤ 4*r
  narrow : v ≤ 3*r
  site : r ≤ M
  area : M ≤ r*v

abbrev base (L r : ℕ) := r + delta L r
abbrev rect (L M r v : ℕ) := 3 * delta L r * width M r v

theorem data (h : Input L M r v) :
    32 ≤ L^5 ∧ L^5 ≤ r ∧ 2 ≤ r ∧ 2 ≤ M ∧ 1 ≤ v ∧ 1 ≤ delta L r ∧
    8 * delta L r ≤ r ∧ r < base L r ∧ base L r ≤ 2*r := by sorry

theorem extension (h : Input L M r v) :
    RowRecursionPrice.Input L M r (base L r) v := by sorry

theorem cut (h : Input L M r v) :
    retained L r + 2*delta L r = r ∧
    retained L r + (2*delta L r + delta L r) = base L r ∧
    rows L r (base L r) = 3*delta L r ∧
    1 ≤ width M r v ∧ width M r v ≤ v := by sorry

theorem areas (h : Input L M r v) :
    1 ≤ boundary L M r v ∧ 1 ≤ rect L M r v ∧
    L^5 * boundary L M r v ≤ 12*M ∧ L^5 * rect L M r v ≤ 18*M ∧
    boundary L M r v ≤ M ∧ rect L M r v ≤ M ∧
    child L M r (base L r) v = rect L M r v := by sorry

/-- The three calls in the inverse child and the three in the boundary
encoder are all charged, with the original width-v Fourier promise. -/
def fourier (L M r v : ℕ) :=
  List.replicate 3 (rect L M r v,v) ++ List.replicate 3 (boundary L M r v,v)

theorem six (h : Input L M r v) :
    (fourier L M r v).length = 6 ∧
    (∀ a ∈ fourier L M r v, 1 ≤ a.1 ∧ a.1 ≤ M ∧ a.2 = v) ∧
    L^5 * ((fourier L M r v).map Prod.fst).sum ≤ 90*M := by sorry

theorem terminal_scale (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L)) :
    (M:ℝ) ≤ Real.exp (C*L) ∧
    ((base L r * v:ℕ):ℝ) ≤ Real.exp ((C+1)*L) ∧
    r ≤ base L r + v := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Pulse Coordinate Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix H.1: varying a group matrix within one grid cell
One selected oscillator contributes to a forward entry. The conjugate
uses the same cell. There is no sum over the number of groups in the
resulting perturbation estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.PulseCoordinate
open HaarLoops HaarPulse HaarQuadrature FockFields Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r : ℕ}

def forward (p : Pulse g r) (u : Point g r) (i j : Alphabet g r) : ℂ :=
  ∑ m : Mode g r, if letterIndex i = src m ∧ letterIndex j = dst m then scalar p u m else 0

theorem coord_forward (p : Pulse g r) (u : Point g r) (i j : Alphabet g r) :
    coord p u i j = forward p u i j + star (forward p u j i) := by sorry

theorem forward_one (p : Pulse g r) (u : Point g r) (i j : Alphabet g r) :
    forward p u i j =
      if blockOK false false (i.1,j.1) ∧ i.2.1 = j.2.1 then
        p.phase * axisEntry u false (mode p.array false j.2.1 i.2.2 j.2.2) else 0 := by sorry

theorem axis_dist (u v : Point g r) {δ : ℝ} (hu : ∀ m, |u m - v m| ≤ δ)
    (m : Mode g r) :
    ‖axisEntry u false m - axisEntry v false m‖ ≤ ‖normFactor r‖ * (2*δ) := by sorry

theorem forward_dist (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1)
    (u v : Point g r) {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ m, |u m - v m| ≤ δ)
    (i j : Alphabet g r) :
    ‖forward p u i j - forward p v i j‖ ≤ ‖normFactor r‖ * (2*δ) := by sorry

theorem block_dist (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g)
    (u v : Point g r) {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ m, |u m - v m| ≤ δ) :
    ‖block p a u - block p a v‖ ≤ (2*r : ℕ) * (2*(‖normFactor r‖ * (2*δ))) := by sorry

variable {N : ℕ} [NeZero N]

def midpoint (z : Axis g r → ZMod N) : Point g r := fun i => Grid.center (z i)

def box (z : Axis g r → ZMod N) : Set (Point g r) :=
  {u | ∀ i, u i ∈ Grid.cell (Grid.spacing N) (Grid.signed (z i))}

omit [NeZero N] in
theorem midpoint_dist (z : Axis g r → ZMod N) {u : Point g r} (hu : u ∈ box z) (m : Axis g r) :
    |midpoint z m - u m| ≤ Grid.spacing N / 2 := by sorry

theorem box_error (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (a : Fin g)
    (z : Axis g r → ZMod N) {u : Point g r} (hu : u ∈ box z) :
    ‖block p a (midpoint z) - block p a u‖ ≤ 2 * Real.sqrt (2*(r:ℝ)) * Grid.spacing N := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Interaction Layer Ledger Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Aggregate a rectangular grid of pulses at the actual call precision.
The first ledger pays for ordinary gates, routing and the workspace.
The second pays only squared device dimensions. Neither sums over lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryPulseThreshold QuerySegmentsBank QueryPhysical QueryPulse

variable {A δ : ℝ} {L M r t G g d D : ℕ}

def steps (L r : ℕ) (A : ℝ) := L^pulseDegree (A+6) 1 r

def priceBound (M L r t : ℕ) (A : ℝ) := M * L^(pulseDegree (A+6) 1 r + 4*t + 18)

theorem frame_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hg : g ≤ M*L^t) :
    L^6*(steps L r A*(g+g)) + L^6*(steps L r A*capBill M)*G ≤
      priceBound M L r t A := by sorry

theorem frame_precision (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) :
    ((L^6:ℕ):ℝ) * (2*Real.exp (-(A+6+1)*L)) +
      ((L^6*(steps L r A*capBill M):ℕ):ℝ) *
        (δ+roundoff (callBits L (A+6) 1 r) M d D) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Tick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A rectangular timing grid for unequal word lengths. A column consists
of signed, digitized pulses and idle branches. The common clock is
independent of the input amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {X E I : Type} {m n k d w L p r : ℕ} {D A C ε : ℝ}

def Path (R : E → E → Prop) : ℕ → E → E → Prop
  | 0, x, y => x = y
  | a+1, x, y => ∃ u, R x u ∧ Path R a u y

theorem Path.stationary {R : E → E → Prop} (h : ∀ x, R x x) (n : ℕ) (x : E) :
    Path R n x x := by sorry

theorem Path.pad {R : E → E → Prop} (h : ∀ x, R x x)
    {x y : E} (u : Path R m x y) (hm : m ≤ n) : Path R n x y := by sorry

theorem Path.together {V : I → Type} {R : ∀ i, V i → V i → Prop} {x y : ∀ i, V i}
    (h : ∀ i, Path (R i) n (x i) (y i)) :
    Path (fun u v : ∀ i, V i => ∀ i, R i (u i) (v i)) n x y := by sorry

def Tick (D : ℝ) (w m : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : Allowed D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem tick_norm {x y : X → Full k d} (h : Tick D w m x y) (a : X) : ‖y a‖ = ‖x a‖ := by sorry

def Row (D : ℝ) (w m n : ℕ) (ε : ℝ) (x y : X → Full k d) : Prop :=
  ∃ z, Path (Tick D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

theorem row_idle (D : ℝ) (w m n : ℕ) (hε : 0 ≤ ε) (x : X → Full k d) :
    Row D w m n ε x x := by sorry

theorem tick_script (s : Stage k d) (hs : Allowed D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1) (u : X → Sector (s.T w)) :
    Path (Tick D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w) (evolve (pulses s.H hi ha) (decode z) 1 (u a))) := by sorry

theorem actual_row (s : Stage k d) (hs : Allowed D s) {T : O k d}
    (hw : Works w L p r (A+1) C s T) (v : X → Full k d)
    (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    Row D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T (v a)) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Length Box
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact adapters for the coherent length clock and the sector carrier
used by QuerySegmentsSession. Both copies of the lengths survive. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler BitCircuit RoutingCircuit
open PrefixCoordinates (β Sites)
open QuerySegmentsRotation (source)
open QuerySegmentsTargets (Reg)
open RectRegisters (A)
open AlphabetMask (Pair)
open SmallCycleControl (off registers tagged)
open SchurControl (store)
open SmallCapacity (Approx)
open PhaseLogCalls (Query)
variable {M k d : ℕ} {X : Type} {δ : ℝ} {G : ℕ}

def box (hd : 1 ≤ d) (x : Amps M d) (k : Fin (M+1)) : Space (A M d+A M d) :=
  ∑ u, x k u • ket (code (port hd k u))

theorem port_code (hd : 1 ≤ d) (k : Fin (M+1)) (u : Pair k.val d) :
    code (port hd k u) = addresses hd (M:=M) ⟨k,u⟩ := by sorry

def tagFee (M d : ℕ) := 192*2+3*((A M d+A M d)+(registers M+(A M d+A M d)))

theorem tag_block (hd : 1 ≤ d) :
    Reach (fun i : Block M d => ket (addresses hd i))
      (fun i => tagged (off i.1) (ket (addresses hd i))) (tagFee M d) := by sorry

theorem tag_all (hd : 1 ≤ d) :
    Reach (load (M:=M) hd) (fun x => store off (box hd x)) (tagFee M d) := by sorry

def small (k : ℕ) (x : Pair k d → ℂ) :=
  ∑ u, x u • ket (code (seq k u))

theorem small_carrier (v : Unit → Reg k d) (x : Pair k d → ℂ)
    (h : ∀ u, v () u = x (β k d u)) :
    QueryPulse.pack (carrier k d) v = small k x := by sorry

theorem adapt_box (hd : 1 ≤ d) (k : Fin (M+1)) (x : X → Amps M d) :
    Reach (fun i => box hd (x i) k) (fun i => small k.val (x i k)) (adaptFee M d k.val) := by sorry

theorem box_action (hd : 1 ≤ d) (k : Fin (M+1)) (x y : X → Amps M d)
    (hc : QueryPhysical.TwoWay (fun i => small k.val (x i k))
      (fun i => small k.val (y i k)) G δ) :
    Approx (fun i => box hd (x i) k) (fun i => box hd (y i) k)
      ((adaptFee M d k.val:ℝ)+G+adaptFee M d k.val) δ := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Route Panel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A branch-dependent cut is described by four fields per site. The
address of the group, activity bit, arm and sign are supplied together.
The interval test and local alphabet selection use the input word. -/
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

abbrev Instruction (n : ℕ) := Fin (n+1) × Bool × Bool × Bool

abbrev Panel (n : ℕ) := Fin n → Instruction n

def panel (e : Fin n ≃ S) (o : S → Bool) (rs : Layer S d) : Panel n :=
  fun i => (index e (arms rs (e i)),live rs (e i),side rs (e i),signAt o rs (e i))

def chooseKey (d : ℕ) (i : Fin n) (u : Instruction n × QueryKey.Reg (bits d)) :=
  selectKey (d:=d) i u.1.1 u.1.2.1 u.1.2.2.1 u.2

theorem chooseKey_cost (d : ℕ) (i : Fin n) :
    HasCost (chooseKey d i) (choiceFee n d) := by sorry

variable {A X : Type} [Encoding A] {f : X → A}
  {rs : X → Layer S d} {o : S → Bool} {e : Fin n ≃ S}

theorem panel_keys (hp : From f (fun a => panel e o (rs a)) 0)
    {x : X → S → Fin d} (hx : From f (fun a => x a ∘ e) 0) (m : ℕ) :
    From f (fun a => encode e (rs a) m (x a ∘ e)) (n * QueryKey.rate n d m) := by sorry

theorem panel_sign (hp : From f (fun a => panel e o (rs a)) 0) :
    From f (fun a => signAt o (rs a) ∘ e) 0 := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Dynamic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Routing a full-alphabet turn with a branch-dependent key. One sorted
join transports the encoded time. Two more joins simultaneously return
all letters and both masks, including the zero-time spare slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDynamic
open Model BitCircuit RoutingRecord
open QueryPhysical (Controls wiresCount)
open QueryScan (Input len freq)
open QueryCapacity (buckets)
open QueryCapacityPack (Letters entry)
open InteractionLayerRoute (owner search search_hit search_miss readRows readRows_hit readRows_miss
  mask fullBits fullBits_hit)
open InteractionLayerEvolve (lane word full_word control)
open InteractionLayerLayout (off firstWord idle_code)
open ElementaryFixed (W quant)
open RectMark (addr digits)
open NandCompiler (zeros)
variable {S A : Type} [Encoding A] {M w K N p d : ℕ}

abbrev Letter (A : Type) [Encoding A] := Word (width A)
abbrev Packet (p K d : ℕ) := Controls p K × Tableaux.Word (K+K) d
abbrev Buffer (N p K d : ℕ) :=
  (Fin N → Bool × Letter (W p)) ×
    (Fin (N*K) → Bool × Letter (Fin d)) × (Fin (N*K) → Bool × Letter (Fin d))

def buffer (z : Input (2*M) w) (t : W p) (x : Tableaux.Word (2*M) d)
    (K N : ℕ) : Buffer N p K d :=
  (search z K N (fun _ => addr t),
    readRows z K N false (fun i => addr (x i)),
    readRows z K N true (fun i => addr (x i)))

def cell (r : Buffer N p K d) (a : Fin N) (c : Bool) (j : Fin K) :=
  (if c then r.2.2 else r.2.1) (finProdFinEquiv (a,j))

def sheet (r : Buffer N p K d) (a : Fin N) :=
  ((r.1 a).2, (fun j => (cell r a false j).1), (fun j => (cell r a true j).1),
    fun l : Fin (K+K) => (cell r a (lane K l).1 (lane K l).2).2)

def fields (q : Packet p K d) :=
  (addr q.1.1,q.1.2.2.1,q.1.2.2.2,fun l => addr (q.2 l))

theorem blank_addr {a : A} (ha : code a = zeros (width A)) : addr a = 0 := by sorry

theorem clock_zero (p : ℕ) : addr (0 : W p) = 0 := by sorry

theorem digit_zero (hd : 1 ≤ d) : addr (⟨0,hd⟩ : Fin d) = 0 := by sorry

variable (hd : 1 ≤ d) (z : Input (2*M) w) (t : W p)
  (e : Fin (2*M) ≃ S) (x : S → Fin d)

def packet (K j : ℕ) : Packet p K d :=
  if h : ∃ i, owner z ⟨K,d,j⟩ i then
    (control z h.choose K t false, word z h.choose e K ⟨0,hd⟩ x)
  else (off p K,firstWord K hd)

theorem packet_sign (K j : ℕ) : (packet hd z t e x K j).1.2.1 = false := by sorry

theorem packet_code (p : ℕ) (hz : ∀ i, len z i ≤ M) (s : ℝ) (K j : ℕ) :
    fullBits p (fun _ => s) z e ⟨0,hd⟩ (fun _ => false) x ⟨K,d,j⟩ =
      code (packet hd z (quant p s) e x K j) := by sorry

theorem field_letter (K : ℕ) (i : Fin (2*M)) (a : Fin (K+K)) :
    (entry z (fun l => addr (x (e l))) i (lane K a).1 (lane K a).2.val).2 =
      addr (word z i e K ⟨0,hd⟩ x a) := by sorry

theorem sheet_exact (hz : ∀ i, len z i ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) :
    sheet (buffer z t (x ∘ e) K N) a = fields (packet hd z t e x K a.val) := by sorry

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Route Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The inverse sorted join. It depends only on the retained scan key
and the current slot letters. A change of letter values needs no change
of circuit and no copy of the input word. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks pair pair_mem pair_eq_iff)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark
variable {M w K b N : ℕ} {z : Input (2*M) w}

theorem heads_eq (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (a : Fin N) (ha : a.val < 4*M/K) (k : Fin (2*M)) :
    heads z K N a = (true,addr (row (marks z) k)) ↔
      address z k = (K,a.val) := by sorry

def reverseTable (m : Marks (2*M)) (h : Fin N → Head M) (K : ℕ) (c : Bool)
    (y : Letters (N*K) b) : Source (width (Pick M)) b (N*K) (2*M) :=
  (fun u =>
    let a := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).symm u
    (pick (h a.1) a.2.val c,y u),sourceTag m)

def collectRows (z : Input (2*M) w) (K N : ℕ) (c : Bool) (y : Letters (N*K) b) :=
  lookup (reverseTable (marks z) (heads z K N) K c y)

theorem reverse_match (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (hN : N ≤ 4*M/K) (y : Letters (N*K) b) (c : Bool) (a : Fin N) (p : Fin K)
    (l : Fin (2*M)) :
    let r := reverseTable (marks z) (heads z K N) K c y
    (r.1 (finProdFinEquiv (a,p))).1 = r.2 l ↔
      address z l = (K,a.val) ∧ QueryScan.pos z l = p.val ∧ (z l).2 = c := by sorry

theorem collect_hit (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (hN : N ≤ 4*M/K) (y : Letters (N*K) b)
    {c : Bool} {a : Fin N} {p : Fin K} {l : Fin (2*M)}
    (ha : address z l = (K,a.val)) (hp : QueryScan.pos z l = p.val) (hc : (z l).2 = c) :
    collectRows z K N c y l = (true,y (finProdFinEquiv (a,p))) := by sorry

theorem collect_miss (hz : ∀ l, QueryScan.len z l ≤ M) (hk : K ∈ buckets M)
    (hN : N ≤ 4*M/K) (y : Letters (N*K) b) {c : Bool} {l : Fin (2*M)}
    (h : box z l ≠ K ∨ (z l).2 ≠ c) : collectRows z K N c y l = (false,0) := by sorry

theorem restore_letters (hz : ∀ l, QueryScan.len z l ≤ M)
    (x : Letters (2*M) b) (l : Fin (2*M)) :
    let K := box z l
    let c := (z l).2
    let N := 4*M/K
    collectRows z K N c (fun u => (readRows z K N c x u).2) l = (true,x l) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Pickup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One batch of three sorted joins loads the headers and the two
lists of letters at a fixed capacity and alphabet size. -/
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

def receive {b : ℕ} (N K : ℕ) (h : Fin N → Cell 2) (l r : Fin (N*K) → Cell b)
    (a : Fin N) : Patch K b :=
  (h a,(fun q => l (finProdFinEquiv (a,q))),fun q => r (finProdFinEquiv (a,q)))

def scanned (K N j : ℕ) (neg : Fin (2*M) → Bool)
    (z : Keys (2*M) d) (x : Fin (2*M) → Fin d) :=
  receive N K (search z K N (notices d j neg z))
    (readRows z K N false (shifts z x)) (readRows z K N true (shifts z x))

def fromSite {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (neg : Bool) : Patch K b :=
  ((true,switch (true,neg)),(fun q => entry z v i false q.val),fun q => entry z v i true q.val)

theorem fromSite_field {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (neg : Bool) (q : Fin (K+K)) :
    field (fromSite z v i K neg) q = entry z v i (lane K q).1 (lane K q).2.val := by sorry

theorem entry_mask {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (c : Bool) :
    (fun q : Fin K => (entry z v i c q.val).1) = mask z i K c := by sorry

variable {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Keys (2*M) d} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

variable (hz : ∀ i, len z i ≤ M) (hr : Regular o rs)
  (hk : K ∈ buckets M) (q : Fin N) (hq : q.val < 4*M/K) (hj : j ≤ d)

include hl hs hx hz hr hk hq hj in
theorem scanned_hit (hi : owner z ⟨K,j,q.val⟩ i) (ha : (z i).1 = key e m (rs.get a))
    (hc : j = (item rs a).I.card) :
    scanned K N j (signAt o rs ∘ e) z (x ∘ e) q =
      fromSite z (shifts z (x ∘ e)) i K (signBit o rs a) := by sorry

include hl hs hx hz hk hq hj in
theorem scanned_empty (hn : ¬ ∃ a, assigned e rs m z ⟨K,j,q.val⟩ a)
    (neg : Fin (2*M) → Bool) :
    enable (scanned K N j neg z (x ∘ e) q).1 = false := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Width Wired
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original layer contract, including the sign of the clock in a rotation. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model QuerySegmentsRotation QuerySegmentsRows QuerySegmentsLayer
open QueryFlow QueryPulse InteractionLayerRoute ElementaryFixed PrefixCoordinates
open InteractionLayerWire (scaled wired_iff operator)
open InteractionLayerEvolve (Copies)
variable {X J : Type} [Fintype J]
    {k d w m a D : ℕ} {τ : J → Bits a}

theorem wired_reads (hτ : Function.Injective τ) (p b : ℕ) (blank : Fin d) (hD : 0 < D)
    (hw : w ≤ D) (y : Layer J k d w m)
    (reads : ∀ i t, Tables y.z i t → Copies τ (fun j => BitCircuit.code (quant p (-val (t j)))))
    (ht : ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Wired (QueryCapacityPack.embed d (source k) hτ) X p k D b (InteractionLayerRoute.cost p k d a b) y := by sorry

theorem wired_turn (hτ : Function.Injective τ) (p b l : ℕ) (blank : Fin d) (hD : 0 < D)
    (hw : w ≤ D) (y : Layer J k d w m) (hl : ∀ j, (y.z j).length ≤ l)
    (ht : ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Wired (QueryCapacityPack.embed d (source k) (retains hτ p l y.z)) X p k D b
      (InteractionLayerRoute.cost p k d (a + BitCircuit.width (Fin l → W p)) b) y := by sorry

theorem wired_constant [Subsingleton J] (hτ : Function.Injective τ) (p b : ℕ)
    (blank : Fin d) (hD : 0 < D) (hw : w ≤ D) (y : Layer J k d w m)
    (ht : ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Wired (QueryCapacityPack.embed d (source k) hτ) X p k D b
      (InteractionLayerRoute.cost p k d a b) y := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Evolve Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Summing over the actual dynamic scan keys yields one physical step on
arbitrary inputs in the parent sector, with a single placement across
all keys, control values, and spectator assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Finset QueryKey QueryCutLevel QuerySegmentsStatic
open QuerySegmentsTemplate QuerySegmentsParents
open InteractionLayerRoute QueryPhysical
open Model (Bits)
open QueryCapacityPack (Sector)
open PrefixCoordinates (Sites)
open NandCompiler (ket)
variable {M m d w n D : ℕ} {e : Fin (2*M) ≃ Sites M}
  {rs : Layer (Sites M) d} {sizes : Finset ℕ}

theorem cut_bound (e : Fin (2*M) ≃ Sites M) (hl : Level m rs) (hs : Static rs)
    (hr : Regular Prod.fst rs) (x : Sites M → Fin d) (i : Fin (2*M)) :
    QueryScan.len (encode e rs m (x ∘ e)) i ≤ M := by sorry

def cutRow (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d)
    (m : ℕ) (sizes : Finset ℕ) (tag : Bits n) (x : Sites M → Fin d) :=
  let z := encode e rs m (x ∘ e)
  rows p (cutBits p s e Prod.fst rs m z x) (cutTag e z x tag) (table M sizes)

def cutFrame (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d)
    (m : ℕ) (sizes : Finset ℕ) (tag : Bits n) (v : Sector (Sites M) d) :=
  ∑ x, v x • ket (cutRow p s e rs m sizes tag x)

def sweepFrame (p : ℕ) (D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (rs : Layer (Sites M) d) (m : ℕ) (sizes : Finset ℕ) (tag : Bits n)
    (v : Sector (Sites M) d) (L : List Slot) :=
  ∑ x, (run Prod.fst (item rs) D t (prior e rs m (encode e rs m (x ∘ e)) L) v) x •
    ket (cutRow p (clocks t) e rs m sizes tag x)

theorem sweep_fibers (p D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (rs : Layer (Sites M) d) (m : ℕ) (sizes : Finset ℕ) (tag : Bits n)
    (v : Sector (Sites M) d) (L : List Slot) :
    sweepFrame p D t e rs m sizes tag v L =
      ∑ z : QueryScan.Input (2*M) (keyBits (2*M) d), fiberFrame p (clocks t) e Prod.fst rs m
        sizes z tag (run Prod.fst (item rs) D t (prior e rs m z L) v) := by sorry

theorem sweep_start (p D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (rs : Layer (Sites M) d) (m : ℕ) (sizes : Finset ℕ) (tag : Bits n)
    (v : Sector (Sites M) d) :
    sweepFrame p D t e rs m sizes tag v [] = cutFrame p (clocks t) e rs m sizes tag v := by sorry

theorem sweep_end (p D : ℕ) (t : ℝ) (e : Fin (2*M) ≃ Sites M)
    (hl : Level m rs) (hs : Static rs) (hr : Regular Prod.fst rs)
    (hj : ∀ r ∈ rs, r.1.I.card ∈ sizes) (tag : Bits n) (v : Sector (Sites M) d) :
    sweepFrame p D t e rs m sizes tag v (table M sizes) =
      cutFrame p (clocks t) e rs m sizes tag (run Prod.fst (item rs) D t univ v) := by sorry

variable {X : Type} (p : ℕ) (e : Fin (2*M) ≃ Sites M)
  (hl : Level m rs) (hs : Static rs) (hr : Regular Prod.fst rs)
  (hsize : ∀ j ∈ sizes, 0 < j) (hw : w ≤ D) (t : X → ℝ) (ht : ∀ x, |t x| ≤ 1)
  (tag : X → Bits n) (u : X → QueryFlow.Sector (sector e rs w))

include hl hs hr hsize hw ht in
theorem sweep_step {L : List Slot} {g : Slot} (hg : g ∈ table M sizes) (hn : g ∉ L) :
    let y (P : List Slot) (x : X) :=
      sweepFrame p D (t x) e rs m sizes (tag x) (QueryFlow.embed e _ (u x)) P
    Step p g.K g.j D (y L) (y (L ++ [g])) := by sorry

end FourierSchur.InteractionLayerEvolve

end
end

-- Small Cost All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concatenating layers adds their gate counts. Each child runs with
a single untouched prefix digit in front of its own wires. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SmallCost
open SmallValid (bits)
open SmallCycleControl (registers)
open SmallDigits (space cost)
variable {k n L : ℕ}

theorem cost_prefix (hk : k+1 ≤ n) (h : bits n ≤ L) :
    (cost L L (k+1) : ℝ) ≤ k * charge n L := by sorry

theorem width_prefix (hk : k+1 ≤ n) (h : bits n ≤ L) :
    space L L (k+1) ≤ k * (bits n+1) + 4000000000000*memory n L := by sorry

def gates (n L : ℕ) : ℝ :=
  12000000000000000 * (n:ℝ)^2 * Real.sqrt n * (poly L:ℝ)

theorem total (hn : 1 ≤ n) (h : bits n ≤ L) :
    space L L n ≤ 4000000000001 * memory n L ∧
      (cost L L n:ℝ) ≤ gates n L := by sorry

end FourierSchur.SmallCost

end
end

-- Row Recursion Costs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordinary gate costs of Algorithm 5.2. Express the clock, split,
capacity change and clock erasure in units of the Insert routing price.
The bounds exclude Hecke and Fourier calls. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowRecursionCosts
open AppendRoute (fee size size_le Reg)
open AppendInsert (Bus)
open BitCircuit (width width_product width_function)
variable {M N d : ℕ} {B L : ℝ}

theorem erase_le (hm : 1 ≤ M) : RowRecursionInsert.erasePrice M ≤ fee M := by sorry

theorem length_le (M : ℕ) : RowRecursionLength.cost M ≤ fee M := by sorry

theorem split_le (M : ℕ) : RowRecursion.splitPrice M ≤ 3 * fee M := by sorry

/-- Only the Rect decoder is resized. Its two tagged word registers
have capacity N after the inverse Hecke transform at capacity M. -/
theorem boundary_le (hm : 1 ≤ M) (hn : N ≤ M) (hd : d ≤ 2*M) :
    RowRecursionBoundary.price M N d ≤ fee M := by sorry

theorem bits_le (hL : 1 ≤ L) (hm : (M:ℝ) ≤ Real.exp (B*L)) :
    (Nat.clog 2 (M+1) : ℝ) + 1 ≤ (2*|B|+3)*L := by sorry

theorem fee_poly (hL : 1 ≤ L) (hm : (M:ℝ) ≤ Real.exp (B*L)) :
    (fee M : ℝ) ≤ 15000000*(2*|B|+3)^3*M*L^3 := by sorry

/-- Keep the two basis changes and the three Fourier invocations visible.
Only the physical overhead outside those calls and Rect is simplified. -/
theorem front_le {v : ℕ} (hm : 1 ≤ M) (hn : d*v ≤ M) (hd : d ≤ 2*M)
    (G H g C L : ℝ) (c : ℕ) :
    RowRecursion.frontPrice M d v G H g C L c ≤
      G + 22*(H + (3*g + C*(d*v:ℕ)*L^c)) + 27*(fee M:ℝ) := by sorry

end FourierSchur.RowRecursionCosts

end
end

-- Row Recursion Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, exact insertion between the physical variable-capacity
boundary decoder and the physical child encoder. No width projection is
performed by the circuit. All identities below hold on superpositions. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionInsert
open AppendInsert Model BitCircuit
open NandCompiler (ket)
open RowCut (Words)
open AppendRoute (fee)
open CutWidthProjection (Outputs length_le)
open RowRecursionChild (cap)
variable {M r d h w v c : ℕ} {t : ℝ}

theorem unpack_first (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (hv : d*v ≤ M) :
    Reach (fun i : RowRecursionBoundary.Live M r d v =>
        ket (NandCompiler.join (RowRecursionBoundary.tag i)
          (RowRecursionBoundary.path (RowRecursionBoundary.res i))))
      (fun i => ket (code (merged i.val))) (RowRecursionPath.fee M (d*v) d + 2*fee M) := by sorry

theorem pack_last (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (v : ℕ) :
    Reach (fun i : RowRecursionChild.Live M r c v => ket (outputBits i.val))
      RowRecursionChild.input (2*fee M + RowRecursionPath.fee M (cap M c v) c) := by sorry

theorem before_insert (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (hv : d*v ≤ M)
    (h w : ℕ) (t : ℝ) :
    Reach (RowRecursionBoundary.decoded (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v)
      (fun ψ => ∑ i, preGood M w r d h v t ψ i • ket (code (merged i)))
      (RowRecursionPath.fee M (d*v) d + 2*fee M) := by sorry

theorem after_insert (hd : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (w v : ℕ) (t : ℝ) :
    Reach (fun ψ : Words (Source M r d h w) => loadOutput (postGood M w r d h v t ψ))
      (RowRecursionChild.start t v) (2*fee M + RowRecursionPath.fee M (cap M (d+h) v) (d+h)) := by sorry

def price (M d h v : ℕ) :=
  RowRecursionPath.fee M (d*v) d + 2*fee M + erasePrice M + fee M +
    (2*fee M + RowRecursionPath.fee M (cap M (d+h) v) (d+h))

theorem insert (hd : 2 ≤ d) (hs : r+(d+h) ≤ 2*M) (hv : d*v ≤ M)
    (ht : 1 < t) (w : ℕ) :
    Reach (RowRecursionBoundary.decoded (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v)
      (RowRecursionChild.start t v) (price M d h v) := by sorry

end FourierSchur.RowRecursionInsert

end
end

-- Row Recursion Child Audit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact projection accounting on the physical ports of Algorithm 5.2.
The loss is measured against the coherent good-width comparison state,
which may discard more than the overflow flag alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open AppendInsert
open RowRecursion (tested ideal pass_on_good flag_inj lift_distance)
open RowRecursionTail (state)
open RowCut (Words)
open CutLaw (act)
open CutWidth (cutoff)
variable {M r v d h w Δ : ℕ} {t A C L : ℝ}

theorem project_split {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : Y → Prop) (B : Matrix Y X ℂ) (ψ : Words X) :
    ‖act (project P B) ψ‖ ^ 2 + ‖act B ψ - act (project P B) ψ‖ ^ 2 = ‖act B ψ‖ ^ 2 := by sorry

theorem tested_distance (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖tested (by omega) t v ψ - ideal (by omega) t v ψ‖ =
      ‖act (before M w r d h t) ψ - preGood M w r d h v t ψ‖ := by sorry

/-- The child-input norm accounts for exactly the retained mass in the
proof. This identity is independent of all approximate subroutines. -/
theorem live_mass (hd : 2 ≤ d) (hs : r+(d+h) ≤ 2*M) (ht : 1 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖start t v ψ‖ ^ 2 + ‖tested (by omega) t v ψ - ideal (by omega) t v ψ‖ ^ 2 =
    ‖ψ‖ ^ 2 := by sorry

/-- The two physical comparison errors share a single exponential budget. -/
theorem joint_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    ‖tested (by omega) t v ψ - ideal (by omega) t v ψ‖ +
    ‖finish (by omega) t v ψ - state (by omega) t ψ‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

end FourierSchur.RowRecursionChild

end
end

-- Recursion Node Trans Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1, lines 11–12. Convert the transposed child using
its inverse permutation encoder, the permutation sign and the forward
permutation encoder of the original rectangle. Each V hypothesis uses
the full unit sphere of its own promised support. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNodeTrans
open Model NandCompiler RectShift
open RectEncoder (Label input output)
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (Encoder cap)
variable {M m d v : ℕ} {g G H δ ε η : ℝ}

def price (M : ℕ) (g G H : ℝ) :=
  g + G + H + ↑(SignPost.cost M + SignSort.preCost M)

theorem route (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Move (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) g δ)
    (a : RoutedBoth (fun x : Domain M v d => InitWires.src x.val) (permutation hv) G ε)
    (b : RoutedBoth (fun x : Domain M d v => InitWires.src x.val) (permutation hd) H η) :
    Routed (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) (price M g G H) (δ+ε+η) := by sorry

theorem convert (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Move (fun q : Label M v d => ket (input q)) (output (by omega : 1 ≤ v)) g δ)
    (a : RoutedBoth (fun x : Domain M v d => InitWires.src x.val) (permutation hv) G ε)
    (b : RoutedBoth (fun x : Domain M d v => InitWires.src x.val) (permutation hd) H η) :
    Move (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d))
      (price M g G H) (δ+ε+η) := by sorry

theorem capped (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Encoder m v d (by omega) g δ)
    (a : RoutedBoth (fun x : Domain (cap m v d) v d => InitWires.src x.val)
      (permutation hv) G ε)
    (b : RoutedBoth (fun x : Domain (cap m d v) d v => InitWires.src x.val)
      (permutation hd) H η) :
    Encoder m d v (by omega) (price (cap m d v) g G H) (δ+ε+η) := by sorry

theorem price_le (M : ℕ) (g G H : ℝ) :
    price M g G H ≤ g + G + H + 200000000 * ((M:ℝ)+1) * ((Nat.clog 2 (M+1):ℝ)+1)^3 := by sorry

end FourierSchur.RecursionNodeTrans

end
end

-- Recursion Node Orient Perm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1. A permutation site contains the actual V implementation
in both directions. The inverse site also reserves the signed transposition
and the permutation sign. At the root this extra reserve is unused. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (Encoder cap)
variable {m W r v : ℕ} {inv : Bool} {g : Site → ℝ} {B E δ : ℝ}

def signCost (M : ℕ) : ℝ := ↑(SignPost.cost M + SignSort.preCost M)

theorem signCost_nonneg (M : ℕ) : 0 ≤ signCost M := by sorry

def Perm (m : ℕ) : Site → ℝ → ℝ → Prop
  | .perm r v inv, G, ε =>
    ∃ hr : 2 ≤ r, ∃ b : ℝ,
      RoutedBoth (fun x : Domain (cap m r v) r v => InitWires.src x.val)
        (permutation hr) b ε ∧ b + (if inv then signCost (cap m r v) else 0) ≤ G
  | _, _, _ => False

theorem perm_of_routed (hr : 2 ≤ r)
    (h : RoutedBoth (fun x : Domain (cap m r v) r v => InitWires.src x.val)
        (permutation hr) B δ) :
    Perm m (.perm r v inv) (B + (if inv then signCost (cap m r v) else 0)) δ := by sorry

theorem finish (hm : 1 ≤ m) (hw : 1 ≤ W) (enc : Encoder m m W hm B E)
    (h : Perm m (.perm m W true) (g (.perm m W true)) δ) :
    (GateBounds.narrow Main.data m W).both (B + g (.perm m W true)) (E + δ) := by sorry

end FourierSchur.RecursionNode

end
end
