import Reference.Interactions.LedgerNarrow
import Reference.Interactions.PriceChecked
import Reference.RowOperations.RowRecursionPathRead
import Reference.Discretization.GridGroverInput
import Reference.Interactions.LedgerChosen
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Synthesis.UniformSynthesis
import Reference.SchurTransform.RefinementCircuit
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Interactions.SharedLayers
import Reference.Gaussian.StatePreparation

-- Row Halving Scale Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common enlarged digital precision for every change in Algorithm 5.3.
Calls are in execution order, including the four adjoints in the last
inverse extension. Each changes the alphabet but keeps capacity M. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (Change delta changes deformation)
open InitSchedule (size)
open InitCapacity (factor)
open QueryPulseThreshold (threshold)
variable {L M r v J b N : ℕ} {A C : ℝ}

structure Call where
  change : Change
  D : ℕ
  z : ℝ

def high (M v L j : ℕ) : Call :=
  ⟨⟨M,2*j,v,false⟩,3*(2*j),HalfParams.shift (L^5) j L⟩

def low (M v L j : ℕ) : Call :=
  ⟨⟨M,j,v,true⟩,3*(2*j),HalfParams.shift (L^5) j L⟩

def undo (L r v : ℕ) (c : Change) : Call :=
  ⟨{ c with inverse := !c.inverse }, base L r + v, deformation L r⟩

def loop (L M r v : ℕ) : ℕ → List Call
  | 0 => []
  | j+1 =>
    let s := size (base L r) j
    high M v L s :: low M v L s :: loop L M r v j

def calls (L M r v J : ℕ) : List Call :=
  loop L M r v J ++ ((changes L M r (base L r) v).reverse.map (undo L r v))

theorem occurrence (L M r v J : ℕ) (c : Call) :
    c ∈ loop L M r v J ↔
      ∃ i < J, c = high M v L (size (base L r) i) ∨ c = low M v L (size (base L r) i) := by sorry

theorem call_count (L M r v J : ℕ) :
    (calls L M r v J).length = 2*J + 4 := by sorry

/-- Conditions for every positive length k ≤ M at the interface of 6.1.
The two bounds involving r also permit aggregation over all levels. -/
def Valid (M r N : ℕ) (c : Call) : Prop :=
  c.change.cap = M ∧ 0 < M ∧ (M:ℝ) ≤ Real.exp N ∧
  r ≤ c.D ∧ M ≤ c.D^2 ∧
  0 < c.change.limit ∧ c.change.limit ≤ c.D ∧
  0 < c.change.alphabet ∧ c.change.alphabet ≤ c.D ∧
  (c.D:ℝ) ≤ Real.exp N ∧ -1 ≤ c.z ∧ c.z ≤ 0 ∧
  c.D * |c.z| ≤ (N:ℝ)^10

def dilation (A C : ℝ) :=
  threshold (A+1+4+6) 1 10 + ⌈2 * factor A C⌉₊ + ⌈C+2⌉₊ + 1

theorem enlarged (A C : ℝ) (hL : 1 ≤ L) :
    let N := dilation A C * L
    threshold (A+1+4+6) 1 10 ≤ N ∧ L ≤ N ∧
    (C+2)*L ≤ N ∧ (2*factor A C)*L ≤ N := by sorry

theorem halving (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hN : L ≤ N) (hc : (C+2)*L ≤ N) (hh : (2*factor A C)*L ≤ N)
    (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (i : ℕ) (hi : i < J) :
    let j := size (base L r) i
    Valid M r N (high M v L j) ∧ Valid M r N (low M v L j) ∧
    Real.exp (-Real.pi*(high M v L j).z) = InitDecay.parameter (L^5) j L ∧
    Real.exp (-Real.pi*(low M v L j).z) = InitDecay.parameter (L^5) j L := by sorry

theorem valid (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) :
    Valid M r (dilation A C * L) c := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Rect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In the last iteration of Algorithm 5.3 the supplied child is itself
a full rectangular encoder. The capacity equality below removes the min
before invoking the actual lemma for Rect. Both rectangles rely on width-v
Fourier calls with their respective capacities. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width boundary)
open RowRecursionChild (cap Encoder)
open GateBounds (narrow)
open Model RectShift NandCompiler
variable {L M r v : ℕ} {A C : ℝ}

abbrev height (L r : ℕ) := 2*delta L r + delta L r

theorem child_fit (h : Input L M r v) :
    2 ≤ height L r ∧ height L r * width M r v = rect L M r v ∧
    cap M (height L r) (width M r v) = rect L M r v := by sorry

theorem rectangles (A C : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∃ e : ℕ, ∀ {L M r v : ℕ} {g g' : ℝ}, ∀ h : Input L M r v,
      ((r*v:ℕ):ℝ) ≤ Real.exp (C*L) →
      (narrow Main.data (rect L M r v) v).has g (Real.exp (-(A*L))/80) →
      (narrow Main.data (boundary L M r v) v).has g' (Real.exp (-(A*L))/80) →
      Encoder M (height L r) (width M r v) (le_trans (by decide) (child_fit h).1)
        (3*g+K*(rect L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) ∧
      Move (fun q : RectEncoder.Label (boundary L M r v) (2*delta L r) (width M r v) =>
            ket (RectEncoder.input q))
        (RectEncoder.output (by have := (data h).2.2.2.2.2.1; omega : 1 ≤ 2*delta L r))
        (3*g'+K*(boundary L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual reserve lists from Algorithms 5.2 and 5.3. The inverse
of the latter reverses the two blocks of three Fourier calls. The root
width is clipped individually at the capacity of each recursive call. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace FourierSchur.RecursionNode
open RowRecursionPrice (delta boundary width)
variable {L m W M r v : ℕ}

def Site.requests (L m : ℕ) : Site → List (ℕ × ℕ)
  | .small | .leaf _ _ => []
  | .extend u s w =>
    (RowRecursionPrice.fourier L (min m (s*w)) u w).map fun i => (i.1,w)
  | .perm p w inv =>
    let t := RowHalvingScale.fourier L (min m (p*w)) p w
    if inv then t.reverse else t

def ValidRequests (L W M : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  (∀ i ∈ xs, 2 ≤ i.1 ∧ i.1 ≤ M ∧ 1 ≤ i.2 ∧ i.2 ≤ W) ∧
  L^5 * (xs.map Prod.fst).sum ≤ 90*M

theorem reverse_requests {xs : List (ℕ × ℕ)} (h : ValidRequests L W M xs) :
    ValidRequests L W M xs.reverse := by sorry

theorem boundary_nontrivial {s : ℕ} (h : RowRecursionPrice.Input L M r s v) :
    2 ≤ boundary L M r v ∧ 2 ≤ RowHalvingScale.rect L M r v := by sorry

theorem perm_requests (h : RowHalvingScale.Input L M r v) (hw : v ≤ W) :
    ValidRequests L W M (RowHalvingScale.fourier L M r v) := by sorry

theorem row_requests {s : ℕ} (h : RowRecursionPrice.Input L M r s v) (hw : v ≤ W) :
    ValidRequests L W M ((RowRecursionPrice.fourier L M r v).map fun i => (i.1,v)) := by sorry

theorem site_requests (hL : 2 ≤ L) (q : Site) (h : q.Valid L m W) :
    ValidRequests L W (q.cap m) (q.requests L m) := by sorry

/-- Every occurrence contributes separately, even across repeated sites. -/
theorem total_requests (hL : 2 ≤ L) {xs : List Site}
    (hs : ∀ q ∈ xs, Site.Valid L m W q) :
    ValidRequests L W (load m xs) (xs.flatMap (Site.requests L m)) := by sorry

end FourierSchur.RecursionNode

end

-- Interaction Layer Ledger Depth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Up to L² alphabet depths per clock tick at the original slot precision.
The exponential slack in the device tolerance pays for the extra depths. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryPhysical QueryPulse QueryPulseThreshold
variable {M r d D t g K G L : ℕ} {A δ : ℝ}

theorem depth_exp {L K : ℕ} (hL : 4 ≤ L) (hK : K ≤ L^2) {A C : ℝ}
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : 0 < D)
    (hδ : δ ≤ Real.exp (-(A+2*C+6)*L)) :
    K * accuracy (QueryPrecision.bits (A+6*C+6) L) M r D δ ≤ Real.exp (-A*L) := by sorry

theorem depth_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hg : g ≤ M*L^t) (hK : K ≤ L^2) :
    L^6*(steps L r A*(K*(g+g))) + L^6*(steps L r A*(K*capBill M))*G ≤
      priceBound M L r t A := by sorry

theorem depth_precision (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hK : K ≤ L^2) (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) :
    ((L^6:ℕ):ℝ) * (2*Real.exp (-(A+6+1)*L)) +
      ((L^6*(steps L r A*(K*capBill M)):ℕ):ℝ) *
        (δ+roundoff (callBits L (A+6) 1 r) M d D) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Wide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Up to L⁸ synchronized groups per clock tick at the original slot precision.
The exponential slack in the device tolerance pays for the extra depths. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryPhysical QueryPulse QueryPulseThreshold
variable {M r d D t g K G L : ℕ} {A δ : ℝ}

theorem wide_exp {L K : ℕ} (hL : 4 ≤ L) (hK : K ≤ L^8) {A C : ℝ}
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : 0 < D)
    (hδ : δ ≤ Real.exp (-(A+2*C+6)*L)) :
    K * accuracy (QueryPrecision.bits (A+6*C+6) L) M r D δ ≤ Real.exp (-A*L) := by sorry

theorem wide_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (ht : 2 ≤ t) (hG : G ≤ L^t)
    (hg : g ≤ M*L^t) (hK : K ≤ L^8) :
    L^6*(steps L r A*(K*(g+g))) + L^6*(steps L r A*(K*capBill M))*G ≤
      priceBound M L r t A := by sorry

theorem wide_precision (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hD : 0 < D)
    (hK : K ≤ L^8) (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L)) :
    ((L^6:ℕ):ℝ) * (2*Real.exp (-(A+6+1)*L)) +
      ((L^6*(steps L r A*(K*capBill M)):ℕ):ℝ) *
        (δ+roundoff (callBits L (A+6) 1 r) M d D) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.InteractionLayerLedger

namespace FourierSchur.InteractionLayerLedger.Comb
open QueryPulseThreshold (threshold base)
variable {M d L r : ℕ} {A : ℝ}

/-- The shared control on the physical bus. A generator index is the
last coordinate in both summands. The real time register remains local
to each active length and does not enter this finite partition. -/
abbrev Band (M d : ℕ) :=
  Fin (Nat.clog 2 M + 1) ×
    ((Bool × Fin (Nat.clog 2 M + 1) × Fin (Nat.clog 2 M + 1)) ⊕
     (Fin ((Nat.clog 2 M + 2)*Nat.clog 2 d) × Fin 3))

theorem band_price (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    Fintype.card (Band M d) ≤ L^8 := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Ledger Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the analytic control of each ideal stage while proving the
narrow support condition. The auxiliary stage list is used only for its
operators and support. Actual words are produced by actual_row. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open QueryNarrow
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsControl PrefixCoordinates
variable {J X I : Type} [Fintype J] [Nonempty J] {n k d w m L p r : ℕ}
  {A C : ℝ}
  (stage : I → Stage k d) (extra : I → O k d → Prop)

omit [Fintype J] in
theorem decorate {xs : List I} {ts : List (J → O k d)}
    (ht : List.Forall₂ (fun i T => ∀ j, Works w L p r (A+1) C (stage i) (T j) ∧
      extra i (T j)) xs ts) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j) := by sorry

omit [Fintype J] in
theorem controlled_rows (xs : List I) (T : J → O k d)
    (ht : ∀ j, ∃ Ws, List.Forall₂ (fun i W => Works w L p r (A+1) C (stage i) W ∧
      extra i W) xs Ws ∧ Ws.reverse.prod = T j) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧ ∀ j, total ys j = T j := by sorry

end FourierSchur.InteractionLayerLedger

namespace FourierSchur.InteractionLayerLedger
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}

theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by sorry

theorem actual_rows {ys : List (Layer Unit k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Allowed D y.s) (hy : ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j))
    (v : X → Unit → Full k d) (hw : Width ys v) :
    Path (Row D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x ()) (fun x => total ys () (v x ())) := by sorry

open QueryPulseThreshold (pulseDegree threshold)

def Grid (D w L r : ℕ) (A : ℝ) (x y : X → Full k d) :=
  Path (Row D w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
    (2*Real.exp (-(A+6+1)*L))) (L^6) x y

theorem grid [Nonempty (Fin d)] {N : ℕ}
    (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r)
    (v : X → Full k d) (hv : ∀ x, Supported w (v x)) :
    Grid N w L r A v (fun x => op k d (family k d h) (v x)) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Length Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent slices of a common program, selected before the input.
Every charged layer uses the original capacity M and denominator D. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QuerySegmentsTargets (data energy)
open QueryPhysical (TwoWay Library)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open SmallCapacity (Approx)
variable {M d w D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library}

abbrev Schedule (M d w L r : ℕ) (A : ℝ) :=
  ∀ k : Fin (M+1), Query → Layers Unit k.val d w L r (A+4)

def Valid (D : ℕ) (l : List Query) (ys : Schedule M d w L r A) :=
  ∀ k : Fin (M+1), 0 < k.val → ∀ q ∈ l,
    WellFormed (carrier k.val d) (UnitInput M d w) D L r (A+4) (ys k q)

def Paid (D t : ℕ) (l : List Query) (ys : Schedule M d w L r A) :=
  ∀ k : Fin (M+1), 0 < k.val → ∀ q ∈ l,
    QuerySegmentsSession.Priced (carrier k.val d) (UnitInput M d w) M D L r t (A+4) (ys k q)

def part (k : Fin (M+1)) (x : UnitInput M d w) : QuerySegmentsTargets.Coeff Unit k.val d :=
  fun _ => extend x.val k

theorem part_norm (k : Fin (M+1)) (x : UnitInput M d w) : energy (part k x) ≤ 1 := by sorry

theorem part_width (k : Fin (M+1)) (x : UnitInput M d w) (j : Unit)
    (a : HeckeEncoding.Labels k.val d) (ha : w < Tableaux.width a.1.val) :
    part k x j a = 0 := by sorry

theorem part_start (k : Fin (M+1)) (x : UnitInput M d w) :
    start (part k x) = small k.val (encoded 1 (extend x.val) k) := by sorry

variable [Nonempty (Fin d)]

theorem part_stop (k : Fin (M+1)) (hk : 0 < k.val) (l : List Query) (x : UnitInput M d w) :
    stop l (part k x) = small k.val (applied l (extend x.val) k) := by sorry

theorem sectors (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Schedule M d w L r A, Valid D (program n p (-1)) ys ∧
    (Paid D t (program n p (-1)) ys → ∀ k : Fin (M+1), 0 < k.val →
      TwoWay (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
        (bill M L r t A (program n p (-1)))
        ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Dynamic Copies
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assemble a whole slot from the three lookup tables by static wire
selection, without decoding an arbitrary bit string as a valid letter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDynamic
open Model BitCircuit
open RectMark (addr digits)
open InteractionLayerEvolve (Copies lane)
open QueryScan (Input len)
open QueryCapacity (buckets)
open InteractionLayerRoute (fullBits)
open ElementaryFixed (quant)

variable {X A B S : Type} [Encoding A] [Encoding B] {n N p K d M w : ℕ}

def View (x : X → Bits n) (f : X → A) := Copies x (fun i => code (f i))

theorem View.refl (f : X → A) : View (fun x => code (f x)) f := by sorry

theorem View.left {x : X → Bits n} {f : X → A × B} (h : View x f) :
    View x (fun a => (f a).1) := by sorry

theorem View.right {x : X → Bits n} {f : X → A × B} (h : View x f) :
    View x (fun a => (f a).2) := by sorry

theorem View.get {x : X → Bits n} {f : X → Fin N → A} (h : View x f) (j : Fin N) :
    View x (fun a => f a j) := by sorry

theorem View.decode {x : X → Bits n} {u : X → Letter A} (h : View x u)
    (f : X → A) (he : ∀ a, u a = addr (f a)) : View x f := by sorry

variable (v : X → Buffer N p K d) (a : Fin N)

theorem cell_view (c : Bool) (j : Fin K) :
    View (fun x => code (v x)) (fun x => cell (v x) a c j) := by sorry

theorem packet_view (q : X → Packet p K d) (hs : ∀ x, (q x).1.2.1 = false)
    (hv : ∀ x, sheet (v x) a = fields (q x)) :
    Copies (fun x => code (v x)) (fun x => code (q x)) := by sorry

theorem slot (p : ℕ) (hd : 1 ≤ d) (e : Fin (2*M) ≃ S)
    (z : X → Input (2*M) w) (t : X → ℝ) (u : X → S → Fin d)
    (h : ∀ x i, len (z x) i ≤ M) (hk : K ∈ buckets M) (a : Fin (4*M/K)) :
    Copies (fun x => code (buffer (z x) (quant p (t x)) (u x ∘ e) K (4*M/K)))
      (fun x => fullBits p (fun _ => t x) (z x) e ⟨0,hd⟩ (fun _ => false) (u x) ⟨K,d,a.val⟩) := by sorry

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Route Back Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The return circuit performs one sorted join per arm at a fixed
dyadic scale. The row headers are recomputed from retained key bits. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
namespace FourierSchur.InteractionLayerRoute
open QueryCapacity QueryCapacityPack Capacity
open QueryScan (Input marks)
open RoutingCircuit BitCircuit RoutingRecord LabelRankJoin RectMark

abbrev BackShelf (M K N b : ℕ) := Marks (2*M) × (Fin N → Head M) × Letters (N*K) b

abbrev Returning (M w K N b : ℕ) := Input (2*M) w × Letters (N*K) b

def reverseFee (M K N : ℕ) := N*K*(2+2) + 2*M*2

theorem reverseTable_from (M K N b : ℕ) (c : Bool) :
    From (fun u : BackShelf M K N b => u) (fun u => reverseTable u.1 u.2.1 K c u.2.2)
      (reverseFee M K N) := by sorry

def returnFee (M w K N b : ℕ) :=
  (2*M * QueryScan.rate (2*M) w + headFee M w N) + reverseFee M K N +
    LabelRankJoin.cost (width (Pick M)) b (N*K) (2*M)

theorem collectRows_from (M w K N b : ℕ) (c : Bool) :
    From (fun a : Returning M w K N b => a) (fun a => collectRows a.1 K N c a.2)
      (returnFee M w K N b) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Plug
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The output of the selected joins is exactly the physical request
of a cut. In particular the digit is the local alphabet digit only
inside the active subword, and every spare lane has digit zero. -/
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

def times (p : ℕ) (s : Bool → ℝ) : ClockPair p := (quant p (s false),quant p (s true))

theorem site_enable {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (neg : Bool) :
    enable (fromSite z v i K neg).1 = true := by sorry

theorem site_control {b w : ℕ} (z : QueryScan.Input (2*M) w) (v : Letters (2*M) b)
    (i : Fin (2*M)) (K : ℕ) (neg : Bool) (hj : 0 < j) (p : ℕ) (s : Bool → ℝ) :
    (build hj (times p s) (fromSite z v i K neg)).1 =
      control z i K (quant p (s neg)) neg := by sorry

variable {e : Fin (2*M) ≃ S} {rs : Layer S d} {o : S → Bool}
  {z : Keys (2*M) d} {g : Slot} {a : Fin rs.length}
  {i : Fin (2*M)} {x : S → Fin d}
  (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)

include hl hs hx in
theorem site_digit (hj : 0 < g.j) (ha : (z i).1 = key e m (rs.get a))
    (hc : g.j = (item rs a).I.card) (neg : Bool) (u : Fin (g.K+g.K)) :
    readDigit hj (fromSite z (shifts z (x ∘ e)) i g.K neg) u =
      (slotChart e z g hj i (item rs a).I hc x).take x u := by sorry

def selected (p K N : ℕ) (hj : 0 < j) (s : Bool → ℝ) (neg : Fin (2*M) → Bool)
    (z : Keys (2*M) d) (x : Fin (2*M) → Fin d) (q : Fin N) :=
  build hj (times p s) (scanned K N j neg z x q)

include hl hs hx in
theorem selected_eq (hz : ∀ i, len z i ≤ M) (hr : Regular o rs)
    (hk : K ∈ buckets M) (q : Fin N) (hq : q.val < 4*M/K)
    (hj : 0 < j) (hd : j ≤ d) (p : ℕ) (s : Bool → ℝ) :
    code (selected p K N hj s (signAt o rs ∘ e) z (x ∘ e) q) =
      cutBits p s e o rs m z x ⟨K,j,q.val⟩ := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Width Priced
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rotation subprograms at the actual session price. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model QuerySegmentsRotation QuerySegmentsRows QuerySegmentsSession
open QueryPulseThreshold (threshold callBits)
open InteractionLayerRoute (routing_bound)
variable {X J : Type} [Fintype J] [Subsingleton J]
  {k d w a D L r t : ℕ} {A : ℝ} {τ : J → Bits a}

theorem priced_turns (hτ : Function.Injective τ) (blank : Fin d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (hk : 0 < k)
    (hm : (k:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (ht : 2 ≤ t) (ha : a ≤ k * L^t)
    (ys : Layers J k d w L r A)
    (h : ∀ y ∈ ys, ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed
      (source k) (Nat.clog 2 k) (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Priced (QueryCapacityPack.embed d (source k) hτ) X k D L r (t+10) A ys := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Width Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single encoding for a list of rotations. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model QuerySegmentsRotation QuerySegmentsRows QuerySegmentsSession
open QuerySegmentsLayer (Layer)
open BitCircuit (width code)
open QueryPulseThreshold (threshold callBits)
open InteractionLayerRoute (routing_bound)
open InteractionLayerEvolve (Copies)
open ElementaryFixed (quant val W)
variable {X J : Type} {k d w a m D L r t : ℕ} {A : ℝ} {τ : J → Bits a}

def bankTable (p l : ℕ) (ys : List (Layer J k d w m)) (j : J) (v : Fin ys.length) :=
  clocks p l (ys.get v).z j

def tag (τ : J → Bits a) (p l : ℕ) (ys : List (Layer J k d w m)) (j : J) :=
  NandCompiler.join (τ j) (code (bankTable p l ys j))

theorem tag_inj (hτ : Function.Injective τ) (p l : ℕ) (ys : List (Layer J k d w m)) :
    Function.Injective (tag τ p l ys) := by sorry

theorem extract_table (τ : J → Bits a) (p l : ℕ) {ys : List (Layer J k d w m)}
    {y : Layer J k d w m} (hy : y ∈ ys) :
    Copies (tag τ p l ys) (labelWithClocks τ p l y.z) := by sorry

theorem program [Fintype J] (hτ : Function.Injective τ) (blank : Fin d) (hD : 0 < D)
    (hw : w ≤ D) (hL : threshold (A+6) 1 r ≤ L) (hk : 0 < k)
    (hm : (k:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (ht : 2 ≤ t)
    (ys : Layers J k d w L r A) (l : ℕ) (hl : ∀ y ∈ ys, ∀ j, (y.z j).length ≤ l)
    (ha : a + width (Fin ys.length → Fin l → W (callBits L (A+6) 1 r)) ≤ k * L^t)
    (h : ∀ y ∈ ys, ∃ c G, y.s = turn c G ∧ ∀ j, QueryRotation.Routed
      (source k) (Nat.clog 2 k) (QueryCapacity.zone k c) Prod.fst ((D:ℝ):ℂ)⁻¹ (G j)) :
    Priced (QueryCapacityPack.embed d (source k)
      (tag_inj hτ (callBits L (A+6) 1 r) l ys)) X k D L r (t+10) A ys := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Small QFT
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Quantitative form of A.7 at arbitrary real error. All columns and
all inputs at a given length share the same two-register implementation.
The inverse is the dagger of the very same gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallQFT
open Model
open SmallDigits (size input precision)
open SmallLayer (Vec)
open SmallValid (bits)
open SmallCost (poly memory gates)
variable {n D : ℕ} {δ : ℝ}

def Action (n N : ℕ) (c : Circuit N) (δ : ℝ) : Prop :=
  ∃ a : size n ≤ N, ∃ b : BitCircuit.width (SmallValid.Label n) ≤ N,
    (∀ x : Vec n,
      ‖run c (ReachPad a (input x)) - ReachPad b (SmallLayer.fourier n x)‖ ≤ δ * ‖x‖) ∧
    ∀ x : Vec n,
      ‖run (dagger c) (ReachPad b (SmallLayer.fourier n x)) - ReachPad a (input x)‖ ≤ δ * ‖x‖

theorem action_of_fourier {N G : ℕ} {ε : ℝ}
    (h : SmallDigits.Fourier n N G ε) (hδ : ε ≤ δ) :
    ∃ c : Circuit N, c.length ≤ G ∧ Action n N c δ := by sorry

theorem dyadic (hn : 1 ≤ n) (hδ : ((2:ℝ)^D)⁻¹ ≤ δ) :
    ∃ N, N ≤ 4000000000001 * memory n (precision n D) ∧
      ∃ c : Circuit N, (c.length : ℝ) ≤ gates n (precision n D) ∧ Action n N c δ := by sorry

def logSize (n : ℕ) (δ : ℝ) := Nat.clog 2 ⌈(n:ℝ)/δ⌉₊
def accuracy (δ : ℝ) := Nat.clog 2 ⌈1/δ⌉₊

theorem digits_ok (hd : 0 < δ) : ((2:ℝ)^accuracy δ)⁻¹ ≤ δ := by sorry

theorem precision_le (hn : 1 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    precision n (accuracy δ) ≤ 8+4*logSize n δ := by sorry

end FourierSchur.SmallQFT

end
end

-- Row Recursion Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2 on physical ports. A common control covers the decoder,
Insert, the supplied child and the inverse split. All four parameter
changes use capacity M. The price includes every call and the child. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model AppendInsert
open AppendPort (Change Extension)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded projected_wide)
open RowRecursionChild (cap Encoder)
open RowRecursionTail (target)
open GateBounds (narrow)

def suffixPrice (M d h v : ℕ) (G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :=
  G₂ + (RowRecursionBoundary.price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)) +
    RowRecursionInsert.price M d h v +
    (E + RowRecursionBoundary.price M (cap M (d+h) v) (d+h) + G₃) +
    (↑(2*AppendRoute.fee M : ℕ)+G₄)

def totalPrice (M d h v : ℕ) (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :=
  (RowRecursionLength.cost M:ℝ) + G₁ + splitPrice M +
    (1 + 22*suffixPrice M d h v G₂ G₃ G₄ E g C L c)

theorem eight_errors {L A : ℝ} (hL : 7 ≤ L) :
    let δ := Real.exp (-((A+1)*L))
    δ + Real.exp (-(A+1)*L) +
      ((δ+δ) + 0 + (δ+δ+Real.exp (-(A+1)*L)) + δ) ≤ Real.exp (-A*L) := by sorry

theorem assembly (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Change M (r+2*Δ) w (by omega) t G₁ δ →
    Change M (2*Δ) v (by omega) t G₂ δ →
    Change M (2*Δ+h) v (by omega) t G₃ δ →
    Change M (r+(2*Δ+h)) w (by omega) t G₄ δ →
    Encoder M (2*Δ+h) v (by omega) E δ →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extension M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursion

end
end

-- Recursion Node Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1, lines 11–12. For an arbitrary child, the change of
orientation costs precisely the two permutation site budgets if flipped,
and zero otherwise. The error can vary independently between the sites. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder cap)
variable {m s v : ℕ} {g e : Site → ℝ} {B E δ : ℝ}

theorem orient_by_site (hs : 1 ≤ s)
    (enc : Encoder m (max s v) (min s v) (by omega) B E)
    (h : ∀ q ∈ convertPair s v, Perm m q (g q) (e q)) :
    Encoder m s v hs (B + ((convertPair s v).map g).sum)
      (E + ((convertPair s v).map e).sum) := by sorry

theorem orient (hs : 1 ≤ s) (enc : Encoder m (max s v) (min s v) (by omega) B E)
    (h : ∀ q ∈ convertPair s v, Perm m q (g q) δ) :
    Encoder m s v hs (B + ((convertPair s v).map g).sum)
      (E + (convertPair s v).length * δ) := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Orient Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform, explicit allowance for all sign circuits at any permutation
site of Algorithm 5.1, including the unused allowance at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open InitLaunch (Domain)
open RowHalving (permutation)
open RowRecursionChild (cap)
variable {L m M r v W : ℕ} {inv : Bool} {B δ : ℝ}

theorem signCost_le (hL : 100 ≤ L) (hp : 1 ≤ M) (hm : M ≤ 4^L) :
    signCost M ≤ M * (L:ℝ)^9 := by sorry

theorem perm_with_allowance (hL : 100 ≤ L) (hm : m ≤ 4^L)
    (hs : Site.Valid L m W (.perm r v inv))
    (hr : 2 ≤ r)
    (h : RoutedBoth (fun x : Domain (cap m r v) r v => InitWires.src x.val)
        (permutation hr) B δ) :
    Perm m (.perm r v inv) (B + (cap m r v:ℝ) * (L:ℝ)^9) δ := by sorry

end FourierSchur.RecursionNode

end
end

-- Row Halving Scale Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3. The digital pulse logs keep their own external
denominators. A digit or interval repeated in another row is charged
a second time. The zero-iteration case still has four terminal calls. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (Change Table TableOK Slots)
open QueryPhysical (Suitable work count_le)
open QueryCapacity (requests)
open InitSchedule (size)
open InitCapacity (factor)
variable {M r v L J b N H e : ℕ} {A C : ℝ}

abbrev Requests := List (ℕ × ℕ × ℕ)

def keys : List Call → List Table → Requests
  | c::cs,t::ts =>
      (t.flatMap (requests c.change.cap)).map (fun k => (c.D,k)) ++ keys cs ts
  | _,_ => []

def mass (z : Requests) := work (z.map Prod.snd)

theorem mass_append (x y : Requests) : mass (x ++ y) = mass x + mass y := by sorry

theorem per_call {c : Call} {t : Table} (hv : Valid M r N c) (ht : TableOK H c.change t) :
    let z := t.flatMap (requests c.change.cap)
    Suitable M c.change.alphabet z ∧ z.length ≤ work z ∧
      work z ≤ M*(8*(Nat.clog 2 M+1)*H) := by sorry

theorem ledger {cs : List Call} {ts : List Table} (hv : ∀ c ∈ cs, Valid M r N c)
    (ht : List.Forall₂ (fun c t => TableOK H c.change t) cs ts) :
    let z := keys cs ts
    z.length ≤ mass z ∧ mass z ≤ cs.length * (M*(8*(Nat.clog 2 M+1)*H)) ∧
    ∀ D K j, (D,K,j) ∈ z →
      ∃ c ∈ cs, c.D = D ∧ 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ c.change.alphabet := by sorry

theorem all_requests (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (hj : J ≤ b) {ts : List Table}
    (ht : List.Forall₂ (fun c t => TableOK H c.change t) (calls L M r v J) ts)
    (hH : H ≤ (dilation A C * L)^e) :
    let N := dilation A C * L
    let z := keys (calls L M r v J) ts
    z.length ≤ mass z ∧ mass z ≤ M*N^(6+e) ∧
    ∀ D K j, (D,K,j) ∈ z → r ≤ D ∧ 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ D ∧
      (K:ℝ)/D ≤ (M:ℝ)/r := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Contraction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Proposition 3.2. For every 1 ≤ W ≤ m, the complete Fourier list
of Algorithm 5.1 contracts by a factor of two. The local call lists and
all direction changes are computed, with no local budget hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace FourierSchur.RecursionNode
variable {L m W : ℕ}

def requestList (L m W : ℕ) := (program L m W).flatMap (Site.requests L m)
def capacities (L m W : ℕ) := (requestList L m W).map Prod.fst
def fourierChildren (L m W : ℕ) := (capacities L m W).map fun c => (c,min W c)

theorem amplify (hL : 100 ≤ L) :
    2*(90*(factor L*m)) ≤ L^5*m := by sorry

theorem fourier_contraction (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (∀ q ∈ requestList L m W, 2 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.2 ≤ W) ∧
    2 * (capacities L m W).sum ≤ m := by sorry

theorem member_le (x : ℕ) (xs : List ℕ) (hx : x ∈ xs) : x ≤ xs.sum := by sorry

theorem valid_children (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (∀ c ∈ capacities L m W, 2 ≤ c ∧ c < m) ∧
    (∀ x ∈ fourierChildren L m W, 2 ≤ x.1 ∧ x.1 < m ∧
      1 ≤ x.2 ∧ x.2 = min W x.1) ∧
    (fourierChildren L m W).length = (requestList L m W).length ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m := by sorry

end FourierSchur.RecursionNode

end

-- Interaction Layer Ledger Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Disjoint groups of active lengths. Within a group the turn masks
have one dyadic description and the pulse uses one generator index.
For a cut both the depth in the site tree and the depth in the alphabet
tree are fixed. The time word may still differ from length to length. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M D w m k d n : ℕ} {X : Type}

/-- A fixed, mixed-radix traversal of the band table. -/
def enumerate (M d : ℕ) : Band M d ≃ Fin (Fintype.card (Band M d)) :=
  let a := Nat.clog 2 M + 1
  let c := (Nat.clog 2 M + 2)*Nat.clog 2 d
  let u : Bool × Fin a × Fin a ≃ Fin (2 * (a * a)) :=
    (Equiv.prodCongr finTwoEquiv.symm finProdFinEquiv).trans finProdFinEquiv
  let v : Fin c × Fin 3 ≃ Fin (c * 3) := finProdFinEquiv
  let t := (Equiv.sumCongr u v).trans finSumFinEquiv
  ((Equiv.prodCongr (Equiv.refl (Fin a)) t).trans finProdFinEquiv).trans
    (finCongr (by simp only [Band,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_bool,a,c]))

def Run (w m : ℕ) (s : Stage k d) (i : Fin s.q) (x y : X → Full k d) :=
  ∃ (hi : ∀ j, Preserves (s.T w) (s.H j)) (ha : ∀ j, TransportAdjoint.Adj (s.H j) (s.H j))
      (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

def Turn (D w m : ℕ) (b : Bool) (e j : ℕ) (x y : X → Full k d) :=
  ∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k, z.Valid (QueryCapacity.zone k z.b) ∧
    z.b = b ∧ Dyadic z e ∧
    ∃ i : Fin (Nat.clog 2 k + 1), i.val = j ∧ Run w m (turnAt D d z hl) i x y

def Cut (D w m i : ℕ) (j : Fin 3) (x y : X → Full k d) :=
  ∃ xs, QueryCutLevelRows.Cuts xs ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    QuerySegmentsAncestry.Timed (tree k) (Nat.clog 2 d) i xs ∧ Run w m (cut D xs) j x y

def Slot (D w m : ℕ) (b : Band M d) (x y : X → Full k d) :=
  x = y ∨ Nat.clog 2 k = b.1.val ∧
  match b.2 with
  | .inl (side,e,j) => Turn D w m side e.val j.val x y
  | .inr (i,j) => Cut D w m i.val j x y

/-- Traversing every integer address exactly once charges every band
once, including all idle bands and repeated pulse data. -/
theorem enumerate_charge (fee : Band M d → ℕ) :
    ∑ j, fee ((enumerate M d).symm j) = ∑ i, fee i := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Length Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete controlled composition of positive-length subroutines.
This direct composition charges a separate guarded block per length.
It is useful when a uniform bound on the number of lengths is available. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Model NandCompiler BitCircuit RectShift
open SmallCapacity (Approx)
open SmallCycleControl (off)
open SchurControl (store)
open PhaseLogCalls (Query)
open QueryPhysical (TwoWay)
open RectRegisters (A)
open AppendPort (column)
open CutWidthProjection (Inputs)
variable {M d w k G : ℕ} {δ ε h : ℝ} {X : Type}

theorem adapt_le (d : ℕ) (hk : k ≤ M) : adaptFee M d k ≤ adaptFee M d M := by sorry

def blockPrice (M d G : ℕ) : ℝ := adaptFee M d M + (G:ℝ) + adaptFee M d M

def directPrice (M d G : ℕ) : ℝ :=
  tagFee M d + ((M:ℝ)+1)*(SmallCapacity.fee M + 22*blockPrice M d G +
    SmallCapacity.fee M) + tagFee M d

theorem controlled_boxes (hd : 1 ≤ d) (hδ : 0 ≤ δ) (x y : X → Amps M d)
    (hz : ∀ i (k : Fin (M+1)), k.val = 0 → x i k = y i k)
    (h : ∀ k : Fin (M+1), 0 < k.val →
      TwoWay (fun i => small k.val (x i k)) (fun i => small k.val (y i k)) G δ) :
    Approx (fun i => load hd (x i)) (fun i => load hd (y i))
      (directPrice M d G) (((M:ℝ)+1)*δ) := by sorry

theorem aggregate_error {L B : ℕ} (hL : 4 ≤ L)
    (hm : (M:ℝ) ≤ Real.exp L) (hb : B ≤ L^3) (a : ℝ) :
    ((M:ℝ)+1)*((B:ℝ)*Real.exp (-(a+4)*L)) + Real.exp (-(a+1)*L) ≤ Real.exp (-a*L) := by sorry

theorem routed_approx {n : ℕ} {x y : X → Space n} {g : ℝ} (ha : Approx x y g δ) :
    Routed x y g δ := by sorry

theorem paid_of_active {D L r t z : ℕ} {a : ℝ} {l : List Query}
    {ys : Schedule M d w L r a}
    (hl : QueryPulseThreshold.threshold (a+4+6) 1 r ≤ L)
    (hm : (M:ℝ) ≤ Real.exp L) (ht : 4 < t) (hz : z < t)
    (h : ∀ k : Fin (M+1), 0 < k.val → ∀ q ∈ l, ∀ y ∈ ys k q,
      InteractionLayerPrice.Active (carrier k.val d) (UnitInput M d w)
        (QueryPulseThreshold.callBits L (a+4+6) 1 r) M D (M*L^z) y) :
    Paid D t l ys := by sorry

variable [Nonempty (Fin d)]

set_option maxHeartbeats 1800000 in
theorem direct {h' : ℝ} (hd : 2 ≤ d) (l : List Query) (hδ : 0 ≤ δ)
    (h : ∀ k : Fin (M+1), 0 < k.val →
      TwoWay (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied l (extend x.val) k)) G δ)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h')) ) 0 ε) :
    AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h'))
      (directPrice M d G) (((M:ℝ)+1)*δ+ε) := by sorry

open QuerySegmentsSession QuerySegmentsBank QueryPulseThreshold
open QueryPhysical (Library)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)

/-- A bank and the prices of the well-formed tables suffice for one
coherent Change at all lengths, with the explicit controlled-block bill. -/
theorem joint {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L r : ℕ}, threshold (a+4+6) 1 r ≤ L →
      B ≤ L → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {M d w D G R t : ℕ} [Nonempty (Fin d)] {δ h : ℝ} {lib : Library},
      ∀ hd : 2 ≤ d, (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
      Bank lib (callBits L (a+4+6) 1 r) M d D G R δ →
      δ ≤ Real.exp (-callExponent (a+4+6) 1 r * L) →
      2 ≤ t → G ≤ L^t → R ≤ L^t →
      ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
        (Paid D t (program n p (-1)) ys →
          AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
            (directPrice M d (bill M L r t a (program n p (-1)))) (Real.exp (-a*L))) := by sorry

end FourierSchur.InteractionLayerLength

end
end

-- Interaction Layer Share Change
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full variable-length change at the physical AppendPort interface.
The positive-length path acts on padded words. The length register is
copied only at entry and erased at exit. The same bank witnesses the
billed circuit, the reverse action and the normalized-column change. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical InteractionLayerLength
open InteractionLayerPrice (peak)
open QuerySegmentsBank (Bank)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
variable {M d w D p G R g W T : ℕ} {h δ ε η : ℝ} {lib : Library}

def charge (M d G g W : ℕ) := tagFee M d + (g+W*G) + tagFee M d

theorem row_error (hδ : 0 ≤ δ) (hW : W ≤ T*capBill M) :
    W*(δ + roundoff p M d D) ≤ T*accuracy p M d D δ := by sorry

theorem shared (hB : Bank lib p M d D G R δ)
    {x y : UnitInput M d w → Space (RectRegisters.A M d + RectRegisters.A M d)}
    {u v : UnitInput M d w × Positive M → Space (RectRegisters.A M d + RectRegisters.A M d)}
    (hx : Reach x (collect weight u) (tagFee M d))
    (hy : Reach (collect weight v) y (tagFee M d))
    (h : Path p D M d (UnitInput M d w) u v g W ε) (hn : ∀ i, ‖x i‖ ≤ 1) :
    InteractionLayerPrice.Paid lib x y (charge M d G g W) (W*G) (peak M D G)
      (ε + W*(δ+roundoff p M d D)) := by sorry

variable [Nonempty (Fin d)]

theorem realize (hd : 2 ≤ d) (hB : Bank lib p M d D G R δ) (l : List Query)
    (h : Path p D M d (UnitInput M d w)
      (live (by omega) initial) (live (by omega) (finalAmp l)) g W ε) :
    InteractionLayerPrice.Paid lib (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (result (by omega) l) (charge M d G g W) (W*G) (peak M D G)
      (ε + W*(δ+roundoff p M d D)) := by sorry

theorem change (hd : 2 ≤ d) (hB : Bank lib p M d D G R δ) (l : List Query)
    (hp : Path p D M d (UnitInput M d w)
      (live (by omega) initial) (live (by omega) (finalAmp l)) g W ε)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h))) 0 η) :
    InteractionLayerPrice.Paid lib (basis (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (basis (by omega) (Real.exp (-Real.pi*h))) (charge M d G g W) (W*G) (peak M D G)
      (ε + W*(δ+roundoff p M d D)+η) ∧
    AppendPort.Change M d w (by omega) (Real.exp (-Real.pi*h))
      (charge M d G g W + W*G*R : ℕ) (ε + W*(δ+roundoff p M d D)+η) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Dynamic Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common forward circuit for all branches of a rotation. The control,
scan key, word and spectator register are obtained only once and shared
by every capacity table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open Model BitCircuit RoutingCircuit
open QueryCapacity (buckets)
open QueryScan (Input len)
open ElementaryFixed (quant W)
open InteractionLayerRoute (searchFee search_from readFee readRows_from rows table fullBits)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerShare (wrap gather)
open RectMark (addr addr_cost)
variable {X S A : Type} [Encoding A] {M w K N p d n B C U T : ℕ} {input : X → A}

def charge (p M d w K N : ℕ) :=
  searchFee M w N (width (W p)) + 2 * readFee M w K N (width (Fin d))

def fee (p M d w : ℕ) := (∑ K ∈ buckets M, charge p M d w K (4*M/K)) + 2

theorem block_from (K N : ℕ) {z : X → Input (2*M) w} {t : X → W p}
    {u : X → Tableaux.Word (2*M) d} (hz : From input z 0)
    (ht : From input t 0) (hu : From input u 0) :
    From input (fun x => buffer (z x) (t x) (u x) K N) (charge p M d w K N) := by sorry

theorem forward (p : ℕ) (hd : 1 ≤ d) (e : Fin (2*M) ≃ S)
    (z : X → Input (2*M) w) (t : X → ℝ) (u : X → S → Fin d) (tag : X → Bits n)
    (h : ∀ x i, len (z x) i ≤ M) (hz : From input z B)
    (ht : From input (fun x => quant p (t x)) C) (hu : From input (fun x i => u x (e i)) U)
    (hτ : From input (fun x => Reg.mk (tag x)) T) :
    From input (fun x => Reg.mk (rows p (fullBits p (fun _ => t x) (z x) e ⟨0,hd⟩
      (fun _ => false) (u x)) (tag x) (table M {d}))) ((B+(C+(U+T)))+fee p M d w) := by sorry

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Dynamic Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cost of the three joins at one scale, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open BitCircuit
open InteractionLayerRoute (HeaderKey Pick Head searchFee rankFee directoryFee rosterFee
  headFee readFee returnFee reverseFee)
open Capacity (Index)
variable {M H a b w m n K N : ℕ}

structure Room (M w H : ℕ) : Prop where
  pos : 0 < M
  key : w ≤ H
  size : Nat.clog 2 M + 1 ≤ H

variable (r : Room M w H)
include r

theorem Room.scale : 1 ≤ H := by sorry

theorem Room.one : M ≤ M*H^3 := by sorry

theorem Room.index : Nat.clog 2 (2*(2*M)+1) ≤ 3*H := by sorry

theorem Room.lookup (ha : a ≤ 8*H) (hb : b ≤ 8*H)
    (hp : 0 < m+n) (hu : m+n ≤ 6*M) :
    LabelRankJoin.cost a b m n ≤ 500000000*(M*H^3) := by sorry

theorem Room.scan (hw : n ≤ H) :
    2*M*QueryScan.rate (2*M) n ≤ 2500000000000*(M*H^3) := by sorry

theorem Room.rank : rankFee (2*M) w ≤ 6000000000000*(M*H^3) := by sorry

theorem Room.search (hN : N ≤ 4*M) (hb : b ≤ 8*H) :
    searchFee M w N b ≤ 7000000000000*(M*H^3) := by sorry

theorem Room.table (hN : N ≤ 4*M) (hK : N*K ≤ 4*M) (hb : b ≤ 8*H) :
    readFee M w K N b ≤ 12000000000000*(M*H^3) ∧
    returnFee M w K N b ≤ 12000000000000*(M*H^3) := by sorry

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Return
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the current letters from the entire physical row. One circuit
handles all branch-dependent keys, occupied slots, and time controls.
No padding value is assumed at a vacant slot or inactive lane. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerReturn
open Model BitCircuit RoutingCircuit InteractionLayerRoute
open QueryScan (Input len)
open QueryCapacity (buckets)
open QueryCapacityPack (Letters pos_lt)
open QueryPhysical (Controls wiresCount)
open InteractionLayerEvolve (Copies lane)
open InteractionLayerEvolve.Copies (Reg)
open RoutingRecord (Word)
open LabelRankBits (widen narrow)
variable {X S : Type} {n M w d K p b h : ℕ}

/-- The word part of each slot follows its controls in the physical encoding. -/
def wire (p K d : ℕ) (i : Fin (K+K)) (j : Fin (Nat.clog 2 d)) :
    Fin (wiresCount p K d) :=
  NandCompiler.right (width (Controls p K)) (width (Tableaux.Word (K+K) d))
    (loc (Fin (K+K)) (width (Fin d)) (i,j))

def payload (p K d : ℕ) (i : Fin (K+K)) (v : Bits (wiresCount p K d)) :
    Word (Nat.clog 2 d) :=
  (RectMark.digits _).symm (v ∘ wire p K d i)

theorem payload_code (p K d : ℕ) (i : Fin (K+K)) (a : Controls p K)
    (y : Tableaux.Word (K+K) d) :
    payload p K d i (code (a,y)) = widen (y i) := by sorry

theorem payload_copies (p K d : ℕ) (i : Fin (K+K)) (v : X → Bits (wiresCount p K d)) :
    Copies v (fun a => code (payload p K d i (v a))) := by sorry

def stripe (M d K : ℕ) (c : Bool) (u : SlotBits p) : Letters (4*M/K*K) (Nat.clog 2 d) :=
  fun k =>
    let a := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm k
    payload p K d ((lane K).symm (c,a.2)) (u ⟨K,d,a.1.val⟩)

theorem stripe_from (u : X → SlotBits p) (tag : X → Bits n) (d : ℕ)
    (hk : K ∈ buckets M) (c : Bool) :
    From (fun a => Reg.mk (rows p (u a) (tag a) (table M {d})))
      (fun a => stripe M d K c (u a)) 2 := by sorry

def probe (d : ℕ) (z : Input (2*M) w) (u : SlotBits p) (a : ℕ × Bool) :=
  collectRows z a.1 (4*M/a.1) a.2 (stripe M d a.1 a.2 u)

def arm (z : Input (2*M) w) (l : Fin (2*M)) := (box z l,(z l).2)

theorem probe_hit {z : Input (2*M) w} (hz : ∀ l, len z l ≤ M)
    (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (blank : Fin d)
    (neg : Fin (2*M) → Bool) (u : S → Fin d) (l : Fin (2*M)) :
    probe d z (fullBits p s z e blank neg u) (arm z l) l = (true,widen (u (e l))) := by sorry

theorem probe_miss {z : Input (2*M) w} (hz : ∀ l, len z l ≤ M)
    (d : ℕ) (v : SlotBits p) {a : ℕ × Bool} (hk : a.1 ∈ buckets M)
    {l : Fin (2*M)} (hn : arm z l ≠ a) : probe d z v a l = (false,0) := by sorry

/-- The actual slot circuit gives the same response as an ideal read
followed by its inverse, including every miss at every other scale. -/
theorem probe_read {z : Input (2*M) w} (hz : ∀ l, len z l ≤ M)
    (p : ℕ) (s : Bool → ℝ) (e : Fin (2*M) ≃ S) (blank : Fin d)
    (neg : Fin (2*M) → Bool) (u : S → Fin d) (a : ℕ × Bool) (hk : a.1 ∈ buckets M) :
    probe d z (fullBits p s z e blank neg u) a =
      collectRows z a.1 (4*M/a.1) a.2 (fun i =>
        (readRows z a.1 (4*M/a.1) a.2 (fun l => widen (u (e l))) i).2) := by sorry

theorem probe_from (z : X → Input (2*M) w) (u : X → SlotBits p)
    (tag : X → Bits n) (d : ℕ) (a : ℕ × Bool) (hk : a.1 ∈ buckets M) :
    From (fun t => (z t,Reg.mk (rows p (u t) (tag t) (table M {d}))))
      (fun t => probe d (z t) (u t) a)
      (2 + returnFee M w a.1 (4*M/a.1) (Nat.clog 2 d)) := by sorry

/-- A single selection stage consumes all lookup results. Its cost excludes
the join, which is charged only once across the entire array. -/
abbrev Batch (m b : ℕ) := (Fin m → Bool × Word b) × Letters m b

def update {m : ℕ} (v : Batch m b) : Letters m b :=
  fun l => if (v.1 l).1 then (v.1 l).2 else v.2 l

theorem update_from (m b : ℕ) :
    From (fun v : Batch m b => v) update (m*(b*3)) := by sorry

theorem narrow_from (m : ℕ) (hd : 0 < d) :
    From (fun v : Letters m (Nat.clog 2 d) => v) (fun v i => narrow hd (v i))
      (m*(7*Nat.clog 2 d+9)) := by sorry

def stepFee (M w d K : ℕ) :=
  2 + returnFee M w K (4*M/K) (Nat.clog 2 d) + 2*M*(Nat.clog 2 d*3)

def arms (M : ℕ) := (buckets M) ×ˢ (Finset.univ : Finset Bool)

def fee (M w d : ℕ) :=
  (2 + ∑ a ∈ arms M, stepFee M w d a.1) + 2*M*(7*Nat.clog 2 d+9)

def selected (z : Input (2*M) w) (v : Fin (2*M) → Fin d) (T : Finset (ℕ × Bool)) :
    Letters (2*M) (Nat.clog 2 d) :=
  fun l => if arm z l ∈ T then widen (v l) else 0

section
variable (p : ℕ) (s : X → Bool → ℝ) (z : X → Input (2*M) w) (e : Fin (2*M) ≃ S)
  (blank : Fin d) (neg : X → Fin (2*M) → Bool) (tag : X → Bits n) (u : X → S → Fin d)

def slots (x : X) : SlotBits p := fullBits p (s x) (z x) e blank (neg x) (u x)

def source (x : X) := Reg.mk (rows p (slots p s z e blank neg u x) (tag x) (table M {d}))

theorem tag_from :
    From (source p s z e blank neg tag u) (fun x => Reg.mk (tag x)) 2 := by sorry

theorem selected_from (hz : ∀ x l, len (z x) l ≤ M)
    (T : Finset (ℕ × Bool)) (hT : T ⊆ arms M) :
    From (fun x => (z x,source p s z e blank neg tag u x))
      (fun x => selected (z x) (u x ∘ e) T) (2 + ∑ a ∈ T, stepFee M w d a.1) := by sorry

theorem reverse_keyed (hz : ∀ x l, len (z x) l ≤ M) :
    From (fun x => (z x,source p s z e blank neg tag u x)) (fun x => u x ∘ e)
      (fee M w d) := by sorry

theorem reverse (hz : ∀ x l, len (z x) l ≤ M)
    (hk : From (source p s z e blank neg tag u) z h) :
    From (source p s z e blank neg tag u) (fun x => u x ∘ e) (h + fee M w d) := by sorry

theorem reverse_pair (hz : ∀ x l, len (z x) l ≤ M)
    (hk : From (fun x => Reg.mk (tag x)) z h) :
    From (source p s z e blank neg tag u) (fun x => (Reg.mk (tag x),u x ∘ e))
      (h + fee M w d + 4) := by sorry

theorem reverse_join (hz : ∀ x l, len (z x) l ≤ M)
    (hk : From (fun x => Reg.mk (tag x)) z h) :
    From (source p s z e blank neg tag u)
      (fun x => Reg.mk (NandCompiler.join (tag x) (code (u x ∘ e)))) (h + fee M w d + 4) := by sorry

end
end FourierSchur.InteractionLayerReturn

end
end

-- Interaction Layer Unpack Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reading the retained tag, the scanned keys, the idle letters and one
arm of every occupied or padded slot in a bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerUnpack
open Finset Model BitCircuit RoutingCircuit QueryKey
open InteractionLayerEvolve InteractionLayerRoute
open RoutingRecord (Word)
open QueryCapacityPack (Letters)
open QueryCapacity (buckets)
open QueryScan (Input)
open PrefixCoordinates (Sites)
open LabelRankBits (widen)
open Copies (Reg)
variable {X : Type} {n m M d p K j : ℕ}
  {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {sizes : Finset ℕ}

theorem widen_copies (a : X → Fin j) :
    Copies (fun t => code (a t)) (fun t => code (widen (a t))) := by sorry

theorem word_surj (w : ℕ) : Function.Surjective (code (A:=Word w)) := by sorry

def extract (p K : ℕ) (hj : 0 < j) : Bits (QueryPhysical.wiresCount p K j) → Loaded p K j :=
  Function.extend code id (fun _ => ((ElementaryFixed.quant p 0,false,NandCompiler.zeros K,
    NandCompiler.zeros K),fun _ => ⟨0,hj⟩))

theorem extract_code (p K : ℕ) (hj : 0 < j) (a : Loaded p K j) :
    extract p K hj (code a) = a := by sorry

theorem slot_code (g : Slot) (hj : 0 < g.j) (p : ℕ) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d) (m : ℕ)
    (z : Input (2*M) (keyBits (2*M) d)) (x : Sites M → Fin d) :
    code (extract p g.K hj (cutBits p s e Prod.fst rs m z x g)) =
      cutBits p s e Prod.fst rs m z x g := by sorry

def stripe (p M K : ℕ) (hj : 0 < j) (c : Bool) (u : SlotBits p) :
    Letters (4*M/K*K) (Nat.clog 2 j) := fun k =>
  let a := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm k
  widen ((extract p K hj (u ⟨K,j,a.1.val⟩)).2 ((lane K).symm (c,a.2)))

variable (p : ℕ) (s : X → Bool → ℝ) (e : Fin (2*M) ≃ Sites M) (rs : X → Layer (Sites M) d)
  (m : ℕ) (sizes : Finset ℕ) (tag : X → Bits n) (x : X → Sites M → Fin d)

def keys (a : X) := encode e (rs a) m (x a ∘ e)

def cells (a : X) := cutBits p (s a) e Prod.fst (rs a) m (keys e rs m x a) (x a)

def source (a : X) := Reg.mk (cutRow p (s a) e (rs a) m sizes (tag a) (x a))

theorem back_tag : From (source p s e rs m sizes tag x) (fun a => Reg.mk (tag a)) 2 := by sorry

theorem data_copies :
    Copies (fun a => (source p s e rs m sizes tag x a).bits)
      (fun a => code (keys e rs m x a,idleLetter e (keys e rs m x a) (x a))) := by sorry

theorem keys_from :
    From (source p s e rs m sizes tag x) (keys e rs m x) (2*M*2) := by sorry

def seed (hd : 0 < d) (a : X) (i : Fin (2*M)) :=
  digit hd (widen (idleLetter e (keys e rs m x a) (x a) i))

theorem seed_from (hd : 0 < d) :
    From (source p s e rs m sizes tag x) (seed e rs m x hd) (2*M*(2+digitFee d)) := by sorry

theorem stripe_from (hk : K ∈ buckets M) (hj' : j ∈ sizes) (hj : 0 < j) (c : Bool) :
    From (source p s e rs m sizes tag x)
      (fun a => stripe p M K hj c (cells p s e rs m x a)) (4*M/K*K*2) := by sorry

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Route Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Circuit for a whole capacity and alphabet block. The scan and sorted
joins are shared across all physical occurrences of that block. -/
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

variable {X A : Type} [Encoding A] {f : X → A} {u v : ℕ}

def noticesFee (M d N : ℕ) :=
  (2*M)*(testCost d+2) + searchFee M (keyBits (2*M) d) N 2

def armFee (M d K N : ℕ) :=
  (2*M)*downFee d + readFee M (keyBits (2*M) d) K N (bits d)

def scanFee (M d K N : ℕ) :=
  noticesFee M d N + (armFee M d K N + armFee M d K N)

def selectedFee (p M d K N j u v : ℕ) :=
  v + (u + scanFee M d K N) + N*chipFee p K j

theorem receive_from (K N b : ℕ) :
    From (fun q : (Fin N → Cell 2) × (Fin (N*K) → Cell b) × (Fin (N*K) → Cell b) => q)
      (fun q => receive N K q.1 q.2.1 q.2.2) 0 := by sorry

theorem each_from (p K N b : ℕ) (hj : 0 < j) :
    From (fun q : ClockPair p × (Fin N → Patch K b) => q)
      (fun q a => build hj q.1 (q.2 a)) (N*chipFee p K j) := by sorry

theorem pair_free {B C : Type} [Encoding B] [Encoding C] {a : X → B} {b : X → C}
    (ha : From f a 0) (hb : From f b u) : From f (fun i => (a i,b i)) u := by sorry

theorem after_free {B C : Type} [Encoding B] [Encoding C] {a : X → B} {b : X → C}
    (ha : From f a 0) (hb : From a b u) : From f b u := by sorry

variable {z : X → Keys (2*M) d} {x : X → Fin (2*M) → Fin d}
  (hv : ∀ a i, RectMark.addr (decodeKey (2*M) d (z a i).1) = (z a i).1)
include hv

theorem arm_from (K N : ℕ) (c : Bool) :
    From (fun a => (z a,x a))
      (fun a => readRows (z a) K N c (shifts (z a) (x a))) (armFee M d K N) := by sorry

theorem scan_from (K N j : ℕ) (neg : Fin (2*M) → Bool) :
    From (fun a => (z a,x a))
      (fun a => scanned K N j neg (z a) (x a)) (scanFee M d K N) := by sorry

theorem selected_from (hz : From f z u) (hx : From f x 0)
    {s : X → Bool → ℝ} (ht : From f (fun a => times p (s a)) v)
    (K N : ℕ) (hj : 0 < j) (neg : Fin (2*M) → Bool) :
    From f (fun a => selected p K N hj (s a) neg (z a) (x a)) (selectedFee p M d K N j u v) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversible loading of the bisection bank. The branch index and the
whole site word index a single classical synthesis problem. Its circuit
extends linearly to arbitrary sector amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open PrefixCoordinates (Sites)
open QueryCapacityPack (Sector Seq embed)
open InteractionLayerEvolve (cutFrame cutRow cutWidth clocks)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (table span line keep duplicate tagFee)
open NandCompiler (ket join)
open SchurControl (store)
variable {J X : Type} {M d p n m a c : ℕ} {e : Fin (2*M) ≃ Sites M}
  {rs : QueryKey.Layer (Sites M) d} {sizes : Finset ℕ} {τ : J → Bits n} {s : J → Bool → ℝ}

abbrev Index (J : Type) (M d : ℕ) := J × (Sites M → Fin d)

def plain (d : ℕ) (e : Fin (2*M) ≃ Sites M) (τ : J → Bits n) (i : Index J M d) :=
  (Reg.mk (τ i.1),i.2 ∘ e)

def packed (p : ℕ) (e : Fin (2*M) ≃ Sites M) (rs : QueryKey.Layer (Sites M) d)
    (m : ℕ) (sizes : Finset ℕ) (τ : J → Bits n) (s : J → Bool → ℝ) (i : Index J M d) :=
  Reg.mk (cutRow p (s i.1) e rs m sizes (τ i.1) i.2)

def rowFee (p M d n : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  192*(a+c)+3*(n+width (Seq (2*M) d)+span p (cutWidth n M d) (table M sizes))

def loadFee (p M d n : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  tagFee (2*M) d n + rowFee p M d n sizes a c

theorem row
    (hf : From (plain d e τ) (packed p e rs m sizes τ s) a)
    (hb : From (packed p e rs m sizes τ s) (plain d e τ) c) :
    Reach (fun i : Index J M d => ket (join (τ i.1) (code (i.2 ∘ e))))
      (fun i => ket (cutRow p (s i.1) e rs m sizes (τ i.1) i.2))
      (rowFee p M d n sizes a c) := by sorry

theorem frame
    (hf : From (plain d e τ) (packed p e rs m sizes τ s) a)
    (hb : From (packed p e rs m sizes τ s) (plain d e τ) c)
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x : X × J => line e (τ x.2) (v x.1 x.2))
      (fun x => cutFrame p (s x.2) e rs m sizes (τ x.2) (v x.1 x.2))
      (rowFee p M d n sizes a c) := by sorry

theorem load [Fintype J] (hτ : Function.Injective τ)
    (hf : From (plain d e τ) (packed p e rs m sizes τ s) a)
    (hb : From (packed p e rs m sizes τ s) (plain d e τ) c)
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => store τ (fun j => cutFrame p (s j) e rs m sizes (τ j) (v x j)))
      (loadFee p M d n sizes a c) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Shared
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common slot sweep for a controlled family of cuts. The list of
rectangles, both masks, the site order and the subdivision level may
all depend on the coherent branch. Only the bank dimensions are fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Finset QueryKey QueryCutLevel QuerySegmentsStatic QuerySegmentsTemplate
open InteractionLayerRoute QueryPhysical
open InteractionLayerEvolve
open QueryCapacity (requests)
open QueryCutLevelRows (Cuts)
open InteractionLayerWire (hamiltonian field)
open Model (Bits)
open PrefixCoordinates (Sites)
open ModeDecomposition (rotation)
variable {M d D n w : ℕ} {X : Type}
  {sizes : Finset ℕ} {rs : X → Layer (Sites M) d} {m : X → ℕ}
  (p : ℕ) (e : X → Fin (2*M) ≃ Sites M)
  (hl : ∀ x, Level (m x) (rs x)) (hs : ∀ x, Static (rs x))
  (hr : ∀ x, Regular Prod.fst (rs x))
  (hsize : ∀ j ∈ sizes, 0 < j) (hj : ∀ x, ∀ r ∈ rs x, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (t : X → ℝ) (ht : ∀ x, |t x| ≤ 1) (tag : X → Bits n)
  (u : ∀ x, QueryFlow.Sector (sector (e x) (rs x) w))

include hl hs hr hsize hw ht in
theorem shared_step {L : List Slot} {g : Slot} (hg : g ∈ table M sizes) (hn : g ∉ L) :
    let y (P : List Slot) (x : X) :=
      sweepFrame p D (t x) (e x) (rs x) (m x) sizes (tag x) (QueryFlow.embed (e x) _ (u x)) P
    Step p g.K g.j D (y L) (y (L ++ [g])) := by sorry

include hl hs hr hsize hj hw ht in
theorem shared_cut :
    Schedule p D (requests M sizes)
      (fun x => cutFrame p (clocks (t x)) (e x) (rs x) (m x) sizes (tag x)
        (QueryFlow.embed (e x) _ (u x)))
      (fun x => cutFrame p (clocks (t x)) (e x) (rs x) (m x) sizes (tag x)
        (QueryPrecision.evolution (hamiltonian (rs x)) D (t x)
          (QueryFlow.embed (e x) _ (u x)))) := by sorry

include hl hsize hj hw ht in
theorem shared_middle (hc : ∀ x, Cuts (rs x)) (l : X → Fin 3) :
    let v (x : X) := rotation (field (rs x)) (-QuerySegments.sample (l x))
      (QueryFlow.embed (e x) _ (u x))
    Schedule p D (requests M sizes)
      (fun x => cutFrame p (clocks (-t x)) (e x) (rs x) (m x) sizes (tag x) (v x))
      (fun x => cutFrame p (clocks (-t x)) (e x) (rs x) (m x) sizes (tag x)
        (QueryPrecision.evolution (hamiltonian (rs x)) D (-t x) (v x))) := by sorry

end FourierSchur.InteractionLayerLink

end
end
