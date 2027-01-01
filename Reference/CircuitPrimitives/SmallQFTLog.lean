import Reference.RowOperations.RowHalvingScaleLayer
import Reference.Interactions.LedgerNarrow
import Reference.Interactions.LedgerChosen
import Reference.Interactions.PriceChecked
import Reference.Discretization.GridGroverInput
import Reference.Interactions.ApproximateDesigns
import Reference.Interactions.SharedLayers
import Reference.RowOperations.RowCutBound
import Reference.RowOperations.RowRecursionPathRead
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.CircuitPrimitives.CapacityInput
import Reference.QueryCircuits.QueryKeyCost
import Reference.Synthesis.UniformSynthesis
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.SchurTransform.RefinementCircuit
import Reference.AlphabetCircuits.DensePair
import Reference.SchurTransform.TrimmingCost
set_option Elab.async true

-- Small QFT Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Replace the dyadic precision by a logarithm of the requested
accuracy, retaining an absolute exponent independent of the length. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallQFT
open Polynomial
open SmallDigits (precision)
open SmallValid (bits)
variable {x δ : ℝ} {n : ℕ}

theorem eval_power (P : Polynomial ℕ) :
    ∃ a d : ℕ, ∀ m : ℕ, 1 ≤ m → P.eval m ≤ a * m^d := by sorry

theorem clog_real (hx : 2 ≤ x) :
    ((Nat.clog 2 ⌈x⌉₊:ℕ):ℝ) * Real.log 2 ≤ 2*Real.log x := by sorry

theorem ratio_two (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    2 ≤ (n:ℝ)/δ := by sorry

theorem bits_real (hn : 2 ≤ n) :
    (bits n : ℝ) + 1 ≤ (3/Real.log 2) * Real.log n := by sorry

theorem precision_real (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    (precision n (accuracy δ) : ℝ) ≤ (16/Real.log 2)*Real.log (n/δ) := by sorry

theorem poly_log :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
      (SmallCost.poly (precision n (accuracy δ)):ℝ) ≤ C * Real.log (n/δ)^d := by sorry

end FourierSchur.SmallQFT

end
end

-- Row Recursion Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Account for the physical circuit in Algorithm 5.2. Only recursive
subroutines and the explicitly supplied changes are left symbolic. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursion
open AppendRoute (fee)
open RowRecursionChild (cap)
open RowRecursionCosts (length_le split_le erase_le boundary_le fee_poly)
variable {M d h v r : ℕ} {L B : ℝ}

theorem insert_le (hm : 1 ≤ M) (hn : d*v ≤ M) (h : ℕ) :
    RowRecursionInsert.price M d h v ≤ 8 * fee M := by sorry

theorem total_le (hm : 1 ≤ M) (hn : d*v ≤ M) (hs : d+h ≤ 2*M)
    (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :
    totalPrice M d h v G₁ G₂ G₃ G₄ E g C L c ≤
      G₁ + 22*(G₂+G₃+G₄+E+3*g+C*(d*v:ℕ)*L^c) + 269*(fee M:ℝ) := by sorry

theorem ordinary (hL : 1 ≤ L) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (hm : 1 ≤ M) (hn : d*v ≤ M) (hs : d+h ≤ 2*M)
    (G₁ G₂ G₃ G₄ E g C : ℝ) (c : ℕ) :
    totalPrice M d h v G₁ G₂ G₃ G₄ E g C L c ≤
      G₁ + 22*(G₂+G₃+G₄+E+3*g) +
        (22*|C| *M*L^c + 4035000000*(2*|B|+3)^3*M*L^3) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Recursion Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Additive-cost extension for the recursive existence proof. The
algorithm with an exact stop on arbitrary overflow input is in
RowRecursionAssembly. Here the same length test is performed, and
the suffix acts unconditionally. Its behavior off the promised
subspace is immaterial by the full-vector prefix estimate. -/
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

open NandCompiler Control ShuffleLift
open RowRecursionBoundary (branches)

theorem clean_flag {M r d h w : ℕ} (hd : 1 ≤ d) (t : ℝ) (v : ℕ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖)
      (ideal hd t v) (packed hd t v) 1 0 := by sorry

def linearPrice (M d h v : ℕ) (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :=
  (RowRecursionLength.cost M:ℝ) + G₁ + splitPrice M +
    (1 + suffixPrice M d h v G₂ G₃ G₄ E g C L c)

theorem linear (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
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
    0 ≤ η → Encoder M (2*Δ+h) v (by omega) E η →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extension M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursion

end
end

-- Row Halving Scale Tickets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combine digital tickets for a nonconstant D. Each item records the
actual key, the one-slot circuit, the accuracy statement, and the Billed
transcript of that circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (Ticket Table TableOK)
open QueryPhysical (squares squares_append Proposition71 Priced priced)
open InitSchedule (size)
open InitCapacity (factor)
variable {M r v L J b N H e p G g : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}

abbrev Item (lib : QueryPhysical.Library) (p G : ℕ) (δ : ℝ) :=
  Σ D : ℕ, Ticket lib p D G δ

def key (t : Item lib p G δ) := (t.1,t.2.key)

theorem item_list {z : Requests}
    (h : ∀ D K j, (D,K,j) ∈ z → 0 < D ∧
      ∃ d, 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ d ∧ Proposition71 lib p M d D G δ) :
    ∃ t : List (Item lib p G δ), t.map key = z := by sorry

theorem compile (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    {ts : List Table} (ht : List.Forall₂ (fun c t => TableOK H c.change t) (calls L M r v J) ts)
    (hc : ∀ c ∈ calls L M r v J, Proposition71 lib p M c.change.alphabet c.D G δ) :
    ∃ t : List (Item lib p G δ), t.map key = keys (calls L M r v J) ts := by sorry

theorem accumulated (l : List (Item lib p G δ)) :
    (l.map fun a => a.2.ordinary).sum ≤ mass (l.map key)*G ∧
    squares (l.flatMap fun a => a.2.calls) ≤ mass (l.map key)*G ∧
    (l.map fun a => a.2.aux).sum ≤ mass (l.map key)*G ∧
    ∀ R, Priced lib R → (l.map fun a => a.2.code.length).sum ≤ mass (l.map key)*G*(1+R) := by sorry

/-- The exact slots, ignoring none of the uncomputations, satisfy (5.4)
with denominator r, including the terminal invocation of Algorithm 5.2. -/
theorem tensor_budget (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (hj : J ≤ b) {ts : List Table}
    (ht : List.Forall₂ (fun c t => TableOK H c.change t) (calls L M r v J) ts)
    (hH : H ≤ (dilation A C * L)^e) (hG : G ≤ (dilation A C * L)^g)
    (l : List (Item lib p G δ)) (hl : l.map key = keys (calls L M r v J) ts) :
    let N := dilation A C * L
    l.length ≤ M*N^(6+e) ∧
    (l.map fun a => a.2.ordinary).sum ≤ M*N^(6+e+g) ∧
    squares (l.flatMap fun a => a.2.calls) ≤ M*N^(6+e+g) ∧
    (∀ x : ℕ, x ∈ l.flatMap (fun a => a.2.calls) → (x:ℝ) ≤ ((M:ℝ)/r)*(N:ℝ)^g) ∧
    (l.map fun a => a.2.aux).sum ≤ M*N^(6+e+g) ∧
    (∀ R, Priced lib R → (l.map fun a => a.2.code.length).sum ≤ M*N^(6+e+g)*(1+R)) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Match site-by-site local gate and tensor receipts to the actual
Algorithm 5.1 schedule, applying (5.4) with the correct denominator.
Local physical receipts are still required. No geometric bounds or
contracting Fourier budgets are assumed of these receipts. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
variable {L m W P : ℕ} {q : Site} {x : Chunk} {xs : List Chunk}

structure Receipt (m P : ℕ) (q : Site) (x : Chunk) : Prop where
  cap : x.cap = q.cap m
  denom : x.D = q.divisor m
  mass : (x.tensors.map (· ^ 2)).sum ≤ x.cap * P
  work : x.gates ≤ x.cap * P
  bound : ∀ a ∈ x.tensors, (a : ℝ) ≤ max 1 ((x.cap : ℝ)/x.D)*P

theorem Receipt.good (h : Receipt m P q x) (hv : q.Valid L m W) :
    Good m W P x := by sorry

theorem receipts {qs : List Site} (h : List.Forall₂ (Receipt m P) qs xs)
    (hv : ∀ a ∈ qs, Site.Valid L m W a) :
    (∀ y ∈ xs, Good m W P y) ∧ (xs.map Chunk.cap).sum = load m qs := by sorry

def multiplier (L P : ℕ) := 2 * (factor L : ℝ) * P

theorem compose (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : List.Forall₂ (Receipt m P) (program L m W) xs) :
    ∃ D : Node m W (multiplier L P),
      List.ofFn D.d = capacities L m W ∧ List.ofFn D.a = xs.flatMap Chunk.tensors ∧
      (xs.map Chunk.gates).sum ≤ 2*factor L*P*m := by sorry

/-- Segment the tensor-power requests and charge all four full Fourier
calls per nontrivial segment against this very same node. -/
theorem full_cost (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : List.Forall₂ (Receipt m P) (program L m W) xs) :
    let B := multiplier L P
    ∃ D : Node m W B, List.ofFn D.d = capacities L m W ∧
      List.ofFn D.a = xs.flatMap Chunk.tensors ∧
      ∀ p X : ℝ, ∀ g : ℕ → ℕ → ℝ,
        let z := tensorRows (segmentSize (radius m W) X) (xs.flatMap Chunk.tensors)
        ((xs.map Chunk.gates).sum : ℝ) + invoice g (fourierChildren L m W) +
          (z.map (reserve B p g)).sum ≤ D.work p X + D.children X g := by sorry

theorem multiplier_le (hL : 100 ≤ L) {e : ℕ} (hp : P ≤ L^e) :
    multiplier L P ≤ (L : ℝ)^(5+e) := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Global precision of Section 2. Bound the number of actual sites
and the total error of one contribution per site. The estimate includes
the small branch and the signed conversions along either child. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RecursionNode
variable {L n m W : ℕ} {ε : ℝ}

theorem size_of_precision (hn : 1 ≤ n) (hm : m ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hl : Real.log (2*n/ε) ≤ L) : (m:ℝ) ≤ Real.exp L ∧ m ≤ 4^L := by sorry

theorem count_sites (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (program L m W).length ≤ factor L * m := by sorry

theorem error_sum (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L) (A : ℝ) :
    (program L m W).length * Real.exp (-(A+4)*(L:ℝ)) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.RecursionNode

end
end

-- Interaction Layer Ledger Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compile each positive sector on the prescribed common script.  The
physical witness for each has both its own ordinary-gate bound and its
list of device charges at the prescribed precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerLength
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsSession QuerySegmentsBank
open QuerySegmentsTargets QueryPulseThreshold QueryPhysical QueryPulse
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open QuerySegmentsRotation (source)
open QueryCapacityPack (embed real_encoding)
open InteractionLayerPrice (peak)
variable {k d w M D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library} {X : Type}
variable [Nonempty (Fin d)]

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
        InteractionLayerPrice.Paid lib (fun i => start (x i))
          (fun i => stop ((program n p (-1)).map (scale (-h))) (x i))
          (bill M L r t A (program n p (-1)))
        (bill M L r t A (program n p (-1))) (peak M D G)
          ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by sorry

theorem sectors (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : InteractionLayerLength.Schedule M d w L r A, Valid D (program n p (-1)) ys ∧
    (InteractionLayerLength.Paid D t (program n p (-1)) ys → ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
        (bill M L r t A (program n p (-1)))
        (bill M L r t A (program n p (-1))) (peak M D G)
        ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use one grid for all positive lengths, charging a common batch at
each clock tick. The input need only have narrow support in each length.
No physical routing assumption enters the construction of this grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare (Positive FullFamily)
open QuerySegmentsLayer (Full)
open QueryPulseThreshold (pulseDegree threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)

variable {X : Type} {M D d w L r : ℕ} {A h : ℝ}

def digits (L r : ℕ) (A : ℝ) := QuerySegmentsLayer.bits L 2 r (A+6) (1+1)

def cycles (L r : ℕ) (A : ℝ) := L ^ pulseDegree (A+6) 1 r

def err (L : ℕ) (A : ℝ) := 2 * Real.exp (-(A+6+1)*L)

def Aligned (D w L r : ℕ) (A : ℝ) (x y : FullFamily M d X) :=
  Path (fun u v : FullFamily M d X =>
    ∀ k, Row D w (digits L r A) (cycles L r A) (err L A) (u k) (v k)) (L^6) x y

def evolveAll [Nonempty (Fin d)] (h : ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (family k.val.val d h) (x k i)

theorem align [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp L) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (v : FullFamily M d X) (hv : ∀ k i, QueryNarrow.Supported w (v k i)) :
    Aligned D w L r A v (evolveAll h v) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complex conjugation and the common inverse flag act on the entire
coherent direct sum. In particular we conjugate the vacuum amplitude too. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.InteractionLayerLedger
open Model InteractionLayerShare QuerySegmentsConjugate
open QueryCapacityPack (bar_ket bar_sum)
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open ShuffleLift (slot slot_block)
open PhaseLogCalls (Query)
open TwoGroupsCoherent (family)

variable {X : Type} {M d n m t B F : ℕ} {H δ : ℝ} {lib : Library}

def wave (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) :=
  collect a (stacked hd x)

theorem bar_slot (e : Model.Layout n m t) (r : Bits t) (x : Space m) :
    bar (slot e r x) = slot e r (bar x) := by sorry

theorem bar_box (hd : 1 ≤ d) (k : Positive M) (v : QuerySegmentsLayer.Full k.val.val d) :
    bar (fullBox hd k v) = fullBox hd k (bar v) := by sorry

theorem bar_wave (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X) :
    bar (wave hd a x i) = wave hd (fun b => conj (a b)) (fun k b => bar (x k b)) i := by sorry

theorem wave_norm (hd : 2 ≤ d) (a : X → ℂ) {x y : FullFamily M d X}
    (h : ∀ k i, ‖y k i‖ = ‖x k i‖) (i : X) :
    ‖wave (by omega : 1 ≤ d) a y i‖ ≤ ‖wave (by omega : 1 ≤ d) a x i‖ := by sorry

def reflect (b : Bool) (a : X → ℂ) := if b then fun i => conj (a i) else a

theorem reflected (hd : 1 ≤ d) (b : Bool) (a : X → ℂ) (x y : FullFamily M d X)
    (h : Paid lib (wave hd (reflect b a) (fun k i => mirror b (x k i)))
      (wave hd (reflect b a) (fun k i => mirror b (y k i))) B F H δ) :
    Paid lib (wave hd a x) (wave hd a y) B F H δ := by sorry

variable [Nonempty (Fin d)]

def action (q : Query) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (PhaseLogCalls.gate (family k.val.val d) q) (x k i)

def before (q : Query) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => start q (family k.val.val d) (x k i)

theorem action_norm (q : Query) (hq : q.parameter ≤ 0) (x : FullFamily M d X)
    (k : Positive M) (i : X) : ‖action q x k i‖ = ‖x k i‖ := by sorry

theorem before_norm (hd : 2 ≤ d) (q : Query) (hq : q.parameter ≤ 0) (x : FullFamily M d X)
    (a : X → ℂ) (i : X) :
    ‖wave (by omega : 1 ≤ d) (reflect q.conjugate a) (before q x) i‖ ≤
      ‖wave (by omega : 1 ≤ d) a x i‖ := by sorry

theorem orientation (hd : 1 ≤ d) (q : Query) (a : X → ℂ) (x : FullFamily M d X)
    (h : Paid lib (wave hd (reflect q.conjugate a) (before q x))
      (wave hd (reflect q.conjugate a) (fun k i =>
        op k.val.val d (family k.val.val d q.parameter) (before q x k i))) B F H δ) :
    Paid lib (wave hd a x) (wave hd a (action q x)) B F H δ := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert simultaneous relative errors for positive-length pulse
rows to a single absolute error. No number-of-lengths factor enters. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical QueryCapacity
open SchurControl (energy)
open SmallCycleControl (off_injective)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank)
variable {n m p D M d g W : ℕ} {X : Type} {δ ε : ℝ}
  {u v : X × Positive M → Space n}

theorem collect_mass (a : X → ℂ) (u : X × Positive M → Space n) (i : X) :
    ∑ k : Positive M, ‖u (i,k)‖^2 ≤ ‖collect a u i‖^2 := by sorry

theorem Path.proportional (he : 0 ≤ ε) (hn : ∀ i, ‖v i‖ ≤ ‖u i‖)
    (h : ∀ i, ‖u i-v i‖ ≤ ε*‖u i‖) : Path p D M d X u v 0 0 ε := by sorry

theorem Path.relative (hd : 2 ≤ d) {x y : FullFamily M d X}
    (he : 0 ≤ ε) (hn : ∀ k i, ‖y k i‖ ≤ ‖x k i‖)
    (h : ∀ k i, ‖x k i-y k i‖ ≤ ε*‖x k i‖) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y) 0 0 ε := by sorry

theorem Path.same (u : X × Positive M → Space n) : Path p D M d X u u 0 0 0 := by sorry

theorem Path.pulse {v : X × Positive M → Space n} {sizes : Finset ℕ}
    (hM : 0 < M) (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (h : Schedule p D (requests M sizes) u v) :
    Path p D M d X u v 0 (capBill M) 0 := by sorry

theorem Path.layout {x y : X × Positive M → Space n}
    (hM : 0 < M) (h : InteractionLayerPrice.Plan p M d D g x y) :
    Path p D M d X x y (gateCost M g + gateCost M g) (capBill M) 0 := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Sizes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The bank sizes at a fixed alphabet depth are independent of the
number of sites and of the active row. Their union over all lengths
still has cardinality at most two, including non-power-of-two d. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Finset QueryKey QueryCutLevel
variable {d e k j : ℕ}

def sizes (d e : ℕ) : Finset ℕ := univ.image (fun i : Fin d => (interval e i).card)

theorem size_gap (e : ℕ) (i j : Fin d) : (interval e i).card ≤ (interval e j).card + 1 := by sorry

theorem sizes_card (d e : ℕ) : (sizes d e).card ≤ 2 := by sorry

theorem sizes_bound (d e : ℕ) : ∀ j ∈ sizes d e, 0 < j ∧ j ≤ d := by sorry

theorem root_size (hd : 0 < d) : d ∈ sizes d 0 := by sorry

theorem live_sizes {xs : List (QueryCutLevelRows.Strip k d)} (hx : Level e xs) :
    ∀ x ∈ xs, x.1.I.card ∈ sizes d e := by sorry

open QuerySegmentsLayer (Full)
open QuerySegmentsRows (Stage turn cut Allowed)
open QuerySegmentsRotation (source)
open QueryFlow ElementaryFixed
open InteractionLayerLedger (Tick)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {D w m M : ℕ} {X : Type}

def usesDepth (D e : ℕ) (s : Stage k d) :=
  (e = 0 ∧ ∃ b H, s = turn b H ∧ ∀ i, QueryRotation.Routed (source k) (Nat.clog 2 k)
    (QueryCapacity.zone k b) Prod.fst ((D:ℝ):ℂ)⁻¹ (H i)) ∨
  ∃ xs, s = cut D xs ∧ QueryCutLevelRows.Cuts xs ∧ Level e xs

theorem depth_of_allowed {s : Stage k d} (h : Allowed D s) :
    ∃ e ≤ Nat.clog 2 d, usesDepth D e s := by sorry

def depthTick (D w m e : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : usesDepth D e s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem depth_of_tick {x y : X → Full k d} (h : Tick D w m x y) :
    ∃ e ≤ Nat.clog 2 d, depthTick D w m e x y := by sorry

theorem by_depth {x y : FullFamily M d X}
    (h : ∀ k, Tick D w m (x k) (y k)) :
    ∃ z : ℕ → FullFamily M d X, z 0 = x ∧ z (Nat.clog 2 d+1) = y ∧
      ∀ e k, depthTick D w m e (z e k) (z (e+1) k) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Dynamic Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounds for interval arithmetic and the clock multiplexer. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open QueryKey (keyBits bits)
open QueryPulseThreshold (threshold base digits)
open InteractionLayerRoute (chipFee pieceFee digitFee differenceCost testCost downFee)
open BitCircuit
variable {M H d p K N m j L t r : ℕ} {A : ℝ}

theorem interval_room (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    Room M (keyBits (2*M) d) (4*L^t) := by sorry

variable (h : Room M (keyBits (2*M) d) H)
include h

theorem Room.letters : bits d + 1 ≤ H ∧ Nat.clog 2 d ≤ H ∧ Nat.clog 2 (d+1) ≤ H := by sorry

theorem Room.keywork (hm : m ≤ Nat.clog 2 d) :
    2*M*QueryKey.rate (2*M) d m ≤ 200*(M*H^3) := by sorry

theorem Room.ops :
    testCost d+2 ≤ 60*H^3 ∧ downFee d ≤ 60*H^3 := by sorry

theorem Room.chips (hp : p ≤ H) (hj : j ≤ d)
    (hN : N ≤ 4*M) (hK : N*K ≤ 4*M) :
    N*chipFee p K j ≤ 320*(M*H^3) := by sorry

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Dynamic Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sum the true costs over the dyadic capacity buckets. The number of
coherent branches and the cardinality of the time alphabet do not enter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open QueryCapacity (buckets bucket_card)
open BitCircuit
open ElementaryFixed (W)
open QueryPulseThreshold (base threshold digits)
variable {M p d w H L t r : ℕ} {A : ℝ}

theorem charge_bound (h : Room M w H) (hp : p ≤ H)
    (hd : Nat.clog 2 d ≤ 8*H) (K : ℕ) :
    charge p M d w K (4*M/K) ≤ 31000000000000*(M*H^3) := by sorry

theorem fee_bound (h : Room M w H) (hp : p ≤ H)
    (hd : Nat.clog 2 d ≤ 8*H) :
    fee p M d w ≤ 32000000000000*(M*H^4) := by sorry

theorem fee_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hw : w ≤ L^t) :
    fee p M d w ≤ M * L^(4*t+23) := by sorry

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Return Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common size bound for unpacking all scales. The bound includes
both arms, all comparisons, fallback registers and the final decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.InteractionLayerReturn
open InteractionLayerDynamic (Room)
open QueryCapacity (bucket_card)
variable {M w H d : ℕ}

theorem stepFee_bound (r : Room M w H) (hd : Nat.clog 2 d ≤ 8*H) (K : ℕ) :
    stepFee M w d K ≤ 12000000000050*(M*H^3) := by sorry

theorem fee_bound (r : Room M w H) (hd : Nat.clog 2 d ≤ 8*H) :
    fee M w d ≤ 25000000000000*(M*H^4) := by sorry

open QueryPulseThreshold (base threshold digits)

theorem fee_power {A : ℝ} {r L t : ℕ} (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hw : w ≤ L^t) :
    fee M w d ≤ M*L^(4*t+23) := by sorry

end FourierSchur.InteractionLayerReturn

end
end

-- Interaction Layer Unpack Pick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sorted return joins, followed by a single controlled addition
of the original alphabet offset at each site. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerUnpack
open Finset Model BitCircuit RoutingCircuit QueryKey
open InteractionLayerEvolve InteractionLayerRoute
open QueryCapacityPack (Letters)
open QueryCapacity (buckets)
open QueryScan (len)
open QuerySegmentsStatic (Regular item)
open QueryCutLevel (Level)
open PrefixCoordinates (Sites)
open LabelRankBits (widen)
variable {X : Type} {n m M d p K j : ℕ}
  {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {sizes : Finset ℕ}

abbrev Group := ℕ × ℕ × Bool

def groupAt (d : ℕ) (z : Keys (2*M) d) (l : Fin (2*M)) : Group :=
  (box z l,(parts d z l).2.2.toNat - (parts d z l).2.1.toNat,(z l).2)

def pick (hd : 0 < d) (hj : 0 < j) (a : Fields d) (w : Cell (Nat.clog 2 j))
    (v : Fin d) : Fin d :=
  if fitsCard j a && w.1 then up hd (digit hj w.2) a.2.1 else v

def pickFee (d j : ℕ) := testCost d + 1 + digitFee j + upFee d + width (Fin d)*3

theorem pick_from (hd : 0 < d) (hj : 0 < j) {A : Type} [Encoding A] {f : X → A}
    {a : X → Fields d} {w : X → Cell (Nat.clog 2 j)} {v : X → Fin d}
    (ha : From f a 0) (hw : From f w 0) (hv : From f v 0) :
    From f (fun t => pick hd hj (a t) (w t) (v t)) (pickFee d j) := by sorry

def stepFee (M d K j : ℕ) := 2*M*2 + 4*M/K*K*2 +
  returnFee M (keyBits (2*M) d) K (4*M/K) (Nat.clog 2 j) + 2*M*pickFee d j

def groups (M : ℕ) (sizes : Finset ℕ) : Finset Group :=
  buckets M ×ˢ sizes ×ˢ univ

def fee (M d : ℕ) (sizes : Finset ℕ) := 2 + (2*M*(2+digitFee d) +
    ∑ u ∈ groups M sizes, stepFee M d u.1 u.2.1)

variable {x : Sites M → Fin d} {z : Keys (2*M) d} (hl : Level m rs) (hs : Static rs)
  (hx : fiber e rs m z x) (hz : ∀ i, len z i ≤ M)

include hz in
theorem selected (hk : K ∈ buckets M) (c : Bool) (l : Fin (2*M)) {b : ℕ}
    (w : Letters (4*M/K*K) b) :
    (collectRows z K (4*M/K) c w l).1 = true ↔ box z l = K ∧ (z l).2 = c := by sorry

include hl hs hx hz in
theorem choose_iff (hk : K ∈ buckets M) (hj : j ≤ d) (c : Bool) (l : Fin (2*M))
    (w : Letters (4*M/K*K) (Nat.clog 2 j)) :
    (fitsCard j (parts d z l) && (collectRows z K (4*M/K) c w l).1) = true ↔
      (z l).1 ≠ idle d l ∧ groupAt d z l = (K,j,c) := by sorry

theorem digit_widen (hj : 0 < j) (q : Fin j) : digit hj (widen q) = q := by sorry

theorem stripe_at (p M K : ℕ) (hj : 0 < j) (c : Bool) (u : SlotBits p)
    (b : Fin (4*M/K)) (q : Fin K) :
    stripe p M K hj c u (finProdFinEquiv (b,q)) =
      widen ((extract p K hj (u ⟨K,j,b.val⟩)).2 ((lane K).symm (c,q))) := by sorry

include hl hs hx hz in
theorem live_value (hr : Regular Prod.fst rs) (hd : 0 < d) (hj : 0 < j)
    (p : ℕ) (s : Bool → ℝ) (l : Fin (2*M)) (c : Bool) (h : (z l).1 ≠ idle d l)
    (ha : groupAt d z l = (K,j,c)) :
    up hd (digit hj (collectRows z K (4*M/K) c
      (stripe p M K hj c (cutBits p s e Prod.fst rs m z x)) l).2)
      (parts d z l).2.1 = x (e l) := by sorry

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Route Signals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same joins with a programmable sign per site. The panel and
word have already been loaded once, so additional reads are wires. -/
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
  {z : X → Keys (2*M) d} {x : X → Fin (2*M) → Fin d}
  {neg : X → Fin (2*M) → Bool}
  (hv : ∀ a i, RectMark.addr (decodeKey (2*M) d (z a i).1) = (z a i).1)
include hv

theorem program_notices (hz : From f z 0) (hn : From f neg 0) (j : ℕ) :
    From f (fun a => notices d j (neg a) (z a)) (2*M*(testCost d+2)) := by sorry

theorem program_scan (hz : From f z 0) (hn : From f neg 0) (hx : From f x 0)
    (K N j : ℕ) :
    From f (fun a => scanned K N j (neg a) (z a) (x a)) (scanFee M d K N) := by sorry

theorem program_selected (hz : From f z u) (hx : From f x 0) (hn : From f neg 0)
    {s : X → Bool → ℝ} (ht : From f (fun a => times p (s a)) v)
    (K N : ℕ) (hj : 0 < j) :
    From f (fun a => selected p K N hj (s a) (neg a) (z a) (x a))
      (selectedFee p M d K N j u v) := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Stamp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact spectator register and the two branch-dependent clocks.
Only an inactive site retains its original letter as a spectator. -/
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

open InteractionLayerEvolve (Copies)
open InteractionLayerShare (merge wrap)
variable {X : Type} {e : Fin (2*M) ≃ S} {rs : Layer S d}

abbrev SourceTag (n M d : ℕ) := Copies.Reg n × (Fin (2*M) → Fin d)

def branch (e : Fin (2*M) ≃ S) (tag : X → Bits n) (x : X → S → Fin d)
    (a : X) : SourceTag n M d := (Copies.Reg.mk (tag a),x a ∘ e)

def keyFee (M d m : ℕ) := 2*M * QueryKey.rate (2*M) d m

def markFee (d : ℕ) := 2 + digitFee (d+1) + width (Fin (d+1))*3

def watchFee (M d m : ℕ) := keyFee M d m + 2*M*markFee d

theorem raw_from (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ)
    (tag : X → Bits n) (x : X → S → Fin d) :
    From (branch e tag x) (fun a => encode e rs m (x a ∘ e)) (keyFee M d m) := by sorry

theorem cast_letter (d : ℕ) :
    From (fun x : Fin d => x) (fun x => x.castSucc) (digitFee (d+1)) := by sorry

theorem idle_from {layers : X → Layer S d} (hl : ∀ a, Level m (layers a))
    (hs : ∀ a, Static (layers a))
    (x : X → S → Fin d) {z : X → Keys (2*M) d} (hx : ∀ a, fiber e (layers a) m (z a) (x a)) :
    From (fun a => (z a,x a ∘ e)) (fun a => idleLetter e (z a) (x a)) (2*M*markFee d) := by sorry

theorem watch_from (e : Fin (2*M) ≃ S) (hl : Level m rs) (hs : Static rs)
    (tag : X → Bits n) (x : X → S → Fin d) :
    From (branch e tag x)
      (fun a => Copies.Reg.mk (cutTag e (encode e rs m (x a ∘ e)) (x a) (tag a))) (watchFee M d m) := by sorry

omit [Fintype S] [DecidableEq S] in
theorem times_from (p : ℕ) (e : Fin (2*M) ≃ S) (tag : X → Bits n)
    (s : X → Bool → ℝ) (x : X → S → Fin d)
    (hc : ∀ c, Copies tag (fun a => code (quant p (s a c)))) :
    From (branch e tag x) (fun a => times p (s a)) 4 := by sorry

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two reversible loads and the actual middle schedule give a
layout at the original branch and word encoding. Conjugation charges
the physical site phases on both sides of the middle product. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open QuerySegmentsBank (Layout)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open InteractionLayerWire (enc raw mid target phaseFee)
open InteractionLayerEvolve (clocks middle_shared)
variable {J X : Type} [Fintype J] {M d p n m a c w D : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {sizes : Finset ℕ} {τ : J → Bits n}

def signed (t : J → ℝ) (j : J) := clocks (-t j)

def middleFee (p M d n b : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  loadFee p M d n sizes a c + width (QueryPhysical.Raw (2*M) b)

def cutFee (p M d n b : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  phaseFee M d + middleFee p M d n b sizes a c

abbrev input (rs : QueryKey.Layer (Sites M) d)
    (u : X → J → QueryFlow.Sector (sector (source M) rs w)) (x : X) (j : J) :=
  QueryFlow.embed (source M) _ (u x j)

variable (b : ℕ) (hτ : Function.Injective τ)
  (hl : Level m rs) (hr : Cuts rs)
  (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (hi : ∀ r ∈ rs, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (t : J → ℝ) (ht : ∀ j, |t j| ≤ 1)
  (hf : From (plain d (source M) τ) (packed p (source M) rs m sizes τ (signed t)) a)
  (hb : From (packed p (source M) rs m sizes τ (signed t)) (plain d (source M) τ) c)
  (u : X → J → QueryFlow.Sector (sector (source M) rs w)) (l : Fin 3)

include hl hr hs hj hi hw ht hf hb
theorem middle_layout_of_from :
    QuerySegmentsBank.Layout p M d D b (middleFee p M d n b sizes a c)
      (enc d hτ (raw rs l (input rs u))) (enc d hτ (mid rs D t l (input rs u))) := by sorry

theorem cut_layout_of_from :
    QuerySegmentsBank.Layout p M d D b (cutFee p M d n b sizes a c)
      (enc d hτ (input rs u)) (enc d hτ (target rs D t l (input rs u))) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lookup of a timing label directly from an arbitrary injective branch
code. This permits an encoding fixed before the pulse list is chosen.
Only the lookup, not the word or slot processing, repeats per label. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (same same_cost same_true)
open GridFlagAux (bitvec code_bitvec)
open QueryCapacityPack (Seq embed Sector)
open PrefixCoordinates (Sites)
open NandCompiler (ket join)
variable {J C X : Type} [Fintype J] [Encoding C]
  {M d n : ℕ} {τ : J → Bits n}

def lookupFee (a n b : ℕ) := 2 + a * (8*n + 17 + b*3)

theorem lookup (hτ : Function.Injective τ) (z : J → C) (y : C) :
    From (fun j => Reg.mk (τ j)) z (lookupFee (Fintype.card J) n (width C)) := by sorry

def includeTag (τ : J → Bits n) (z : J → C) (j : J) := join (τ j) (code (z j))

def tagFee (M d a n b : ℕ) :=
  192*(lookupFee a n b + 0) +
    3*((n+width (Seq (2*M) d)) + (n+b+width (Seq (2*M) d)))

theorem add_tag (e : Fin (2*M) ≃ Sites M) (hτ : Function.Injective τ)
    (z : J → C) (y : C) (h : Function.Injective (includeTag τ z))
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => embed d e h (WithLp.toLp 2 (v x)))
      (tagFee M d (Fintype.card J) n (width C)) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Sizes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose the common alphabet depth and retain only sizes occurring in
the cut. In particular no query is allocated to the empty alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open QueryKey (Layer Static)
variable {M d : ℕ} {rs : Layer (Sites M) d}

def depth (rs : Layer (Sites M) d) :=
  if h : ∃ m ≤ Nat.clog 2 d, Level m rs then h.choose else 0

def sizes (rs : Layer (Sites M) d) : Finset ℕ := (rs.map (fun r => r.1.I.card)).toFinset

theorem depth_ok (hr : Cuts rs) : depth rs ≤ Nat.clog 2 d ∧ Level (depth rs) rs := by sorry

theorem static_of_cut (hr : Cuts rs) : Static rs := by sorry

theorem sizes_card (hr : Cuts rs) : (sizes rs).card ≤ 2 := by sorry

theorem size_ok (hr : Cuts rs) (j : ℕ) (hj : j ∈ sizes rs) : 0 < j ∧ j ≤ d := by sorry

theorem size_mem : ∀ r ∈ rs, r.1.I.card ∈ sizes rs := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small QFT Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7, quantitative quantum circuit part. The same gate count and
width work for the dagger. Classical uniform generation is a separate
obligation in Definition 2.1. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallQFT
open Model
open SmallDigits (precision)
open SmallCost (poly gates memory)
variable {n : ℕ} {δ : ℝ}

def Quantitative : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
    ∃ N : ℕ, (N:ℝ) ≤ C * ((n:ℝ)*Real.log n + Real.log (n/δ)^d) ∧
      ∃ c : Circuit N, (c.length : ℝ) ≤ C * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
        Action n N c δ

theorem memory_le {a q : ℝ} (hn : 2 ≤ n) (hq : 0 ≤ q) (ha : 0 < a)
    (hb : (poly (precision n (accuracy δ)):ℝ) ≤ a*q) :
    (memory n (precision n (accuracy δ)):ℝ) ≤
      (3/Real.log 2+a)*((n:ℝ)*Real.log n + q) := by sorry

theorem circuit_bounds : Quantitative := by sorry

end FourierSchur.SmallQFT

end
end

-- Row Recursion Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate the physical extension at the exact height, width and
script in Lemma 5.5. All four charges are counted by occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursion (totalPrice)
variable {L M u s w : ℕ} {A B : ℝ}

def tolerance (A : ℝ) (L : ℕ) := Real.exp (-((A+1)*L))

def Supply (L M u s w : ℕ) (G : Change → ℝ) (δ : ℝ) : Prop :=
  ∀ a ∈ changes L M u s w, ∀ ha : 1 ≤ a.alphabet,
    AppendPort.Change a.cap a.alphabet a.limit ha
      (Real.exp (-Real.pi * deformation L u)) (G a) δ

def cost (L M u s w : ℕ) (G : Change → ℝ) (E g C : ℝ) (c : ℕ) :=
  let v := width M u w
  let d := 2*delta L u
  totalPrice M d (s-u) v (G ⟨M,u,w,false⟩) (G ⟨M,d,v,true⟩)
    (G ⟨M,rows L u s,v,false⟩) (G ⟨M,s,w,true⟩) E g C L c

theorem dimensions (h : Input L M u s w) :
    retained L u + 2*delta L u = u ∧
    2*delta L u + (s-u) = rows L u s ∧
    retained L u + (2*delta L u+(s-u)) = s ∧
    1 ≤ retained L u + 2*delta L u ∧
    1 ≤ retained L u + (2*delta L u+(s-u)) := by sorry

theorem physical (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L M u s w : ℕ} {g E : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Supply L M u s w G (tolerance A L) →
    (∀ hp : 1 ≤ rows L u s,
      Encoder M (rows L u s) (width M u w) hp E (tolerance A L)) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (cost L M u s w G E g C c) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowRecursionPrice

end
end

-- Row Halving Scale Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same integer precision parameter is valid at the initial alphabet,
the least nontrivial halving and the four calls in the final extension.
The doubled site budget is instantiated for every length from 0 to M. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RowHalvingScale
open QueryPulseThreshold (callExponent callBits pulseDegree)
open QueryPhysical (accuracy Priced Proposition71)
open InitCapacity (factor)
open InitSchedule (size)
variable {L M r v J b k G R : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}

def power (A : ℝ) := A+1+1+4+6
def scale (A C : ℝ) (L : ℕ) := dilation (A+1) C * L
def digits (A C : ℝ) (L : ℕ) := callBits (scale A C L) (power A) 1 10

theorem stage (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) : Valid M r (scale A C L) c := by sorry

theorem pulse_data (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b) (c : Call) (hc : c ∈ calls L M r v J)
    (hk : k ≤ M) :
    let N := scale A C L
    let a := c.change.alphabet
    QuerySegmentsFlow.Data (2*k) a c.change.limit N 2 10 (1+1) c.D (power A+1) c.z ∧
    ((Nat.clog 2 k + 1:ℕ):ℝ) ≤ (N:ℝ)^2 ∧ (3:ℝ) ≤ (N:ℝ)^2 := by sorry

theorem digital_precision (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J)
    (hδ : δ ≤ Real.exp (-callExponent (power A) 1 10 * scale A C L)) :
    accuracy (digits A C L) M c.change.alphabet c.D δ ≤
      Real.exp (-(power A+1+pulseDegree (power A) 1 10)*scale A C L) := by sorry

theorem bank (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J)
    (hp : Proposition71 lib (digits A C L) M c.change.alphabet c.D G δ)
    (hr : Priced lib R) (hδ : 0 ≤ δ) :
    QuerySegmentsBank.Bank lib (digits A C L) M c.change.alphabet c.D G R δ := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover both physical calls of every halving and the four parameters
of the terminal reverse extension from a single chronological call list. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width changes retained parameter_eq)
open InitSchedule (size)
open RowHalving (loss Calls)
variable {L M r v J : ℕ} {A δ ε : ℝ} {G : Call → ℝ}

/-- Each entry requests the forward basis change. Its inverse, if
selected by the direction bit, is the adjoint of this circuit. -/
def Supply (L M r v J : ℕ) (G : Call → ℝ) (δ : ℝ) : Prop :=
  ∀ c ∈ calls L M r v J, ∀ hd : 1 ≤ c.change.alphabet,
    AppendPort.Change c.change.cap c.change.alphabet c.change.limit hd
      (Real.exp (-Real.pi*c.z)) (G c) δ

def top (L M r v : ℕ) (G : Call → ℝ) (i : ℕ) :=
  G (high M v L (size (base L r) i))

def bottom (L M r v : ℕ) (G : Call → ℝ) (i : ℕ) :=
  G (low M v L (size (base L r) i))

theorem pairs (h : Input L M r v) (hε : δ ≤ loss A L) (hs : Supply L M r v J G δ) :
    Calls M v (L^5) (base L r) A L (top L M r v G) (bottom L M r v G) J
      (le_trans (data h).2.2.1 (Nat.le_add_right ..)) := by sorry

def endCost (L r v : ℕ) (G : Call → ℝ) (M d w : ℕ) (inv : Bool) :=
  G (undo L r v ⟨M,d,w,inv⟩)

/-- Specialize the four invocations to the indices in AppendPort.Extension.
The parameter is negative in the h convention in both directions. -/
theorem terminal (h : Input L M r v) (hs : Supply L M r v J G δ) :
    let t := AppendInsert.parameter L (delta L r)
    let a := retained L r
    let d := 2 * delta L r
    let p := d + delta L r
    let w := width M r v
    let price := endCost L r v G M
    (∀ hd, AppendPort.Change M (a+d) v hd t (price r v false) δ) ∧
    (∀ hd, AppendPort.Change M d w hd t (price d w true) δ) ∧
    (∀ hd, AppendPort.Change M p w hd t (price p w false) δ) ∧
    (∀ hd, AppendPort.Change M (a+p) v hd t (price (base L r) v true) δ) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Tickets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the site receipts of Proposition 3.2 from the two digital
ticket formats. The local ordinary gate reserve is separate from the
ticket gates, so the surrounding physical wiring can also be billed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionPrice (Ticket Table TableOK)
open QueryPhysical (squares)
variable {L m W s u r v P N a F ext p G H e g J b : ℕ}
  {A C δ : ℝ} {lib : QueryPhysical.Library}

theorem plain_receipt {q : Site} (hg : ext ≤ q.cap m * P) :
    Receipt m P q ⟨q.cap m,q.divisor m,[],ext⟩ := by sorry

theorem receipt_from_list (q : Site) (xs : List ℕ) (k : ℕ)
    (hg : k ≤ q.cap m * N^(a+g))
    (ht : squares xs ≤ q.cap m * N^(a+g))
    (hd : ∀ x ∈ xs, (x:ℝ) ≤ max 1 ((q.cap m:ℝ)/q.divisor m)*(N:ℝ)^g)
    (he : ext ≤ q.cap m * F) (hN : 1 ≤ N) (hp : N^(a+g)+F ≤ P) :
    Receipt m P q ⟨q.cap m,q.divisor m,xs,k+ext⟩ := by sorry

theorem row_receipt (h : Site.Valid L m W (.extend u s v))
    (ha : ((s*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hn : (C+1)*L ≤ N) (hN : QueryPulseThreshold.threshold A 1 r ≤ N)
    (hH : H ≤ N^e) (hG : G ≤ N^g)
    {ts : List Table} (ht : List.Forall₂ (TableOK H)
      (RowRecursionPrice.changes L (min m (s*v)) u s v) ts)
    (l : List (Ticket lib p (s+v) G δ))
    (hl : l.map Ticket.key =
      RowRecursionPrice.ledger (RowRecursionPrice.changes L (min m (s*v)) u s v) ts)
    (he : ext ≤ min m (s*v) * F) (hp : N^(5+e+g)+F ≤ P) :
    Receipt m P (.extend u s v) ⟨min m (s*v),s+v,l.flatMap Ticket.calls,
      (l.map Ticket.ordinary).sum+ext⟩ := by sorry

open RowHalvingScale (dilation base Item)

theorem half_receipt {inv : Bool} (h : Site.Valid L m W (.perm r v inv))
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L)) (hL : 4 ≤ L)
    (hw : (b:ℝ)+1 ≤ InitCapacity.factor A C * L)
    (he : InitSchedule.size (base L r) J + min m (r*v) ≤ 2^b)
    (hj : J ≤ b) {ts : List Table}
    (ht : List.Forall₂ (fun c t => TableOK H c.change t)
      (RowHalvingScale.calls L (min m (r*v)) r v J) ts)
    (hH : H ≤ (dilation A C * L)^e) (hG : G ≤ (dilation A C * L)^g)
    (l : List (Item lib p G δ))
    (hl : l.map RowHalvingScale.key =
      RowHalvingScale.keys (RowHalvingScale.calls L (min m (r*v)) r v J) ts)
    (hx : ext ≤ min m (r*v) * F) (hp : (dilation A C * L)^(6+e+g)+F ≤ P) :
    Receipt m P (.perm r v inv) ⟨min m (r*v),r,l.flatMap (fun a => a.2.calls),
      (l.map fun a => a.2.ordinary).sum+ext⟩ := by sorry

end FourierSchur.RecursionNode

end
end

-- Interaction Layer Ledger Boxes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pay for both copies of the length tag, the adapters and the
controlled sector circuits. This implementation visits every length. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open Model InteractionLayerLength RectShift
open InteractionLayerPrice (peak)
open QueryPhysical (Library)
open PhaseLogCalls (Query)
open AppendPort (column)
variable {M d w B F : ℕ} {δ ε h H : ℝ} {X : Type} {lib : Library}

def fee (M d B : ℕ) := tagFee M d + (M+1)*(SmallCapacity.fee M +
  22*(adaptFee M d M + B + adaptFee M d M) + SmallCapacity.fee M) + tagFee M d

theorem fee_eq (M d B : ℕ) : (fee M d B:ℝ) = directPrice M d B := by sorry

theorem boxes (hd : 1 ≤ d) (hδ : 0 ≤ δ) (x y : X → Amps M d)
    (hz : ∀ i (k : Fin (M+1)), k.val = 0 → x i k = y i k)
    (h : ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun i => small k.val (x i k))
        (fun i => small k.val (y i k)) B F H δ) :
    InteractionLayerPrice.Paid (Guard lib) (fun i => load hd (x i)) (fun i => load hd (y i))
      (fee M d B) ((M+1)*F) H (((M:ℝ)+1)*δ) := by sorry

variable [Nonempty (Fin d)]

theorem direct (hd : 2 ≤ d) (l : List Query) (hδ : 0 ≤ δ)
    (hs : ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied l (extend x.val) k)) B F H δ)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h))) 0 ε) :
    InteractionLayerPrice.Paid (Guard lib) (basis (M:=M) (w:=w) (d:=d) (by omega) 1)
      (basis (by omega) (Real.exp (-Real.pi*h))) (fee M d B) ((M+1)*F) H
      (((M:ℝ)+1)*δ+ε) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Align
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared length grid can be realized with the prescribed comb
and its exact Hamiltonians. Cut layers retain their site ancestry. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {X E I : Type} {m n k d w L p r : ℕ} {D A C ε : ℝ}

def Tick (D : ℝ) (w m : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : Chosen D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem tick_norm {x y : X → Full k d} (h : Tick D w m x y) (a : X) : ‖y a‖ = ‖x a‖ := by sorry

def Row (D : ℝ) (w m n : ℕ) (ε : ℝ) (x y : X → Full k d) : Prop :=
  ∃ z, InteractionLayerLedger.Path (Tick D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

theorem row_idle (D : ℝ) (w m n : ℕ) (hε : 0 ≤ ε) (x : X → Full k d) :
    Row D w m n ε x x := by sorry

theorem tick_script (s : Stage k d) (hs : Chosen D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1) (u : X → Sector (s.T w)) :
    InteractionLayerLedger.Path (Tick D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w) (evolve (pulses s.H hi ha) (decode z) 1 (u a))) := by sorry

theorem actual_row (s : Stage k d) (hs : Chosen D s) {T : O k d}
    (hw : Works w L p r (A+1) C s T) (v : X → Full k d)
    (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    Row D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T (v a)) := by sorry

theorem Tick.forget {x y : X → Full k d} (h : Tick D w m x y) :
    InteractionLayerLedger.Tick D w m x y := by sorry

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}

omit [Fintype J] [Nonempty J] in
theorem chosen_rows {I : Type} {m : ℕ} (stage : I → Stage k d) (extra : I → O k d → Prop)
    {xs : List I} {ys : List (Layer J k d w m)}
    (hy : List.Forall₂ (BuiltOn stage extra) xs ys)
    (ha : ∀ i ∈ xs, Chosen D (stage i)) :
    ∀ y ∈ ys, Chosen D y.s := by sorry

omit [Fintype J] in
theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Chosen D y.s) ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by sorry

theorem actual_rows {ys : List (Layer Unit k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Chosen D y.s) (hy : ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j))
    (v : X → Unit → Full k d) (hw : Width ys v) :
    InteractionLayerLedger.Path (Row D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x ()) (fun x => total ys () (v x ())) := by sorry

open QueryPulseThreshold (pulseDegree threshold)

def Grid (D w L r : ℕ) (A : ℝ) (x y : X → Full k d) :=
  InteractionLayerLedger.Path (Row D w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
    (2*Real.exp (-(A+6+1)*L))) (L^6) x y

theorem grid [Nonempty (Fin d)] {N : ℕ}
    (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r)
    (v : X → Full k d) (hv : ∀ x, Supported w (v x)) :
    Grid N w L r A v (fun x => op k d (family k d h) (v x)) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open InteractionLayerShare (Positive FullFamily)
open QuerySegmentsLayer (Full)
open QueryPulseThreshold (pulseDegree threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)

variable {X : Type} {M D d w L r : ℕ} {A h : ℝ}

def Aligned (D w L r : ℕ) (A : ℝ) (x y : FullFamily M d X) :=
  InteractionLayerLedger.Path (fun u v : FullFamily M d X =>
    ∀ k, Row D w (digits L r A) (cycles L r A) (err L A) (u k) (v k)) (L^6) x y

theorem align [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp L) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (v : FullFamily M d X) (hv : ∀ k i, QueryNarrow.Supported w (v k i)) :
    Aligned D w L r A v (evolveAll h v) := by sorry

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Ledger Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Phase queries at all positive lengths. The chronology is common, so
each query and its conjugation or inverse contribute exactly one receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open TwoGroupsCoherent (family)
open InteractionLayerLength (UnitInput part part_width)

variable {X : Type} {M d w B F L r D : ℕ} {H δ h : ℝ} {lib : Library}
  [Nonempty (Fin d)]

def output (l : List Query) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (PhaseLogCalls.run (family k.val.val d) l) (x k i)

theorem output_nil (x : FullFamily M d X) : output [] x = x := by sorry

theorem output_cons (q : Query) (l : List Query) (x : FullFamily M d X) :
    output (q::l) x = output l (action q x) := by sorry

def Admissible (h : ℝ) (w : ℕ) (l : List Query) (x : FullFamily M d X) :=
  ∀ k : Positive M, Ready (fun _ : Unit => h) (family k.val.val d)
    (QueryNarrow.domain w) l (fun i _ => x k i)

def Forward (lib : Library) (M d w L r D B F : ℕ) (H δ : ℝ) (hd : 1 ≤ d) (X : Type)
    [Nonempty (Fin d)] :=
  ∀ t : ℝ, (-1 ≤ t ∧ t ≤ 0 ∧ D * |t| ≤ (L:ℝ)^r) →
    ∀ (x : FullFamily M d X) (a : X → ℂ),
    (∀ k i, QueryNarrow.Supported w (x k i)) → (∀ i, ‖wave hd a x i‖ ≤ 1) →
    Paid lib (wave hd a x)
      (wave hd a (fun k i => op k.val.val d (family k.val.val d t) (x k i))) B F H δ

theorem program_paid (hd : 2 ≤ d)
    (hc : Forward lib M d w L r D B F H δ (by omega) X)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) (l : List Query)
    (hl : Inside (-1) l) (x : FullFamily M d X) (a : X → ℂ)
    (hr : Admissible h w l x) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1) :
    Paid lib (wave (by omega : 1 ≤ d) a x)
      (wave (by omega : 1 ≤ d) a (output (l.map (scale (-h))) x))
      (l.length*B) (l.length*F) H (l.length*δ) := by sorry

def data : FullFamily M d (UnitInput M d w) :=
  fun k i => QuerySegmentsTargets.data (fun _ => 0) (part k.val i) ()

omit [Nonempty (Fin d)] in
theorem data_starts (hd : 1 ≤ d) : stacked hd (data (M:=M) (w:=w)) = live hd initial := by sorry

theorem data_ends (hd : 1 ≤ d) (l : List Query) :
    stacked hd (output l (data (M:=M) (w:=w))) = live hd (finalAmp l) := by sorry

theorem script {n p : ℕ} (hd : 2 ≤ d)
    (hc : Forward lib M d w L r D B F H δ (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*B) ((program n p (-1)).length*F) H
      ((program n p (-1)).length*δ) := by sorry

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Tick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compile a rectangular table of narrow pulse rows. In a column, the
different lengths may use distinct generators, signs or times. Each
column is routed once and incurs a single bank charge. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open InteractionLayerLedger (Tick Row tick_norm)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

def Column (D w m : ℕ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Tick D w m (x k) (y k)

def RoutedColumns (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ x y : FullFamily M d X, Column D w m x y →
    InteractionLayerPrice.Plan p M d D g (stacked hd x) (stacked hd y)

def layerFee (M g : ℕ) := gateCost M g + gateCost M g

theorem columns_norm (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    ∀ k i, ‖y k i‖ = ‖x k i‖ := by sorry

theorem columns (hd : 1 ≤ d) (hm : 0 < M)
    (hr : RoutedColumns p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    Path p D M d X (stacked hd x) (stacked hd y)
      (n*layerFee M g) (n*capBill M) 0 := by sorry

def Line (D w m n : ℕ) (ε : ℝ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Row D w m n ε (x k) (y k)

theorem line (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : RoutedColumns p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*layerFee M g) (n*capBill M) ε := by sorry

theorem table (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : RoutedColumns p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*layerFee M g)) (b*(n*capBill M)) (b*ε) := by sorry

end FourierSchur.InteractionLayerShare

end
end
