import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Interactions.SharePulse
import Reference.AlphabetCircuits.Generators
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Arithmetic.ConditionalProbabilities
import Reference.Interactions.PhaseLogBounds
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.TensorPowers.ControlledTransform
import Reference.Interactions.PriceChecked
import Reference.HarmonicAnalysis.PulseGridBoxes

-- Small Uniform Path Update
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A concrete path replacement with one gate less per vacated input wire -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open BitCircuit (width)
open SmallGrowth (mapRoom mapCost forwardCost inverseCost pre post)
open SmallFourier (Step)
open SmallCornersBits (cap)
open SmallLayer (after)

abbrev inputCount (k : ℕ) := width (SmallGrowth.Input k)

theorem inputCount_pos (hk : 0 < k) : 0 < inputCount k := by sorry

theorem map_head (h : mapRoom k ≤ n) : inputCount k+after k ≤ n := by sorry

def ForwardWrite (h : mapRoom k ≤ n) (F : Circuit n) : Prop :=
  F.length ≤ forwardCost k ∧ ∀ s : Step k,
    run F (ReachPad ((Nat.le_add_right _ _).trans (map_head h)) (ket (BitCircuit.code (pre s)))) =
      ReachPad (map_head h) (ket (join (BitCircuit.code (pre s)) (BitCircuit.code (post s))))

def ReverseWrite (h : mapRoom k ≤ n) (G : Circuit n) : Prop :=
  G.length ≤ inverseCost k ∧ ∀ s : Step k,
    run G (ReachPad ((Nat.le_add_left _ _).trans (map_head h)) (ket (BitCircuit.code (post s)))) =
      ReachPad (show after k+inputCount k ≤ n by rw [Nat.add_comm]; exact map_head h)
        (ket (join (BitCircuit.code (post s)) (BitCircuit.code (pre s))))

theorem write_pair (hk : 0 < k) (h : mapRoom k ≤ n) :
    (∃ F, ForwardWrite h F) ∧ (∃ G, ReverseWrite h G) := by sorry

def replacePath (h : mapRoom k ≤ n) (F G : Circuit n) := frontBridge (map_head h) F G

theorem replacement_pass (hk : 0 < k) {h : mapRoom k ≤ n} {F G : Circuit n}
    (hf : ForwardWrite h F) (hg : ReverseWrite h G)
    (hi : inputCount k ≤ n) (ho : after k ≤ n) :
    MapPass k hi ho (replacePath h F G) := by sorry

theorem uniform_replacement {w v : ℕ → ℕ} {F G : ∀ q, Circuit (w q)}
    (hw : Fast w) (hv : Fast v) (h : ∀ q, mapRoom (v q) ≤ w q)
    (hk : ∀ q, 0 < v q) (hf : Uniform parameters w F) (hg : Uniform parameters w G) :
    Uniform parameters w (fun q => replacePath (h q) (F q) (G q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single physical gate list for all cell and length sectors
The implementation reads the integer words. The continuous point is
only a comparison parameter. No magnitude flag is supplied to the gates.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate
open scoped Classical Matrix
variable {K n N b g r q κ τ : ℕ} {δ : ℝ}

abbrev Requests (K g r b q κ τ : ℕ) :=
  FlagInput (Frame g r b q κ τ) K b (payloadWidth r b κ τ)

def works (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (c : Circuit N) (g q : ℕ) (δ : ℝ) : Prop :=
  ∀ x : Requests K g r b q κ τ, ‖run c (ReachPad h (loaded K hr hb false x)) -
    ReachPad h (loaded K hr hb true x)‖ ≤ δ

theorem frame_circuit {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q τ : ℕ) (L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b),
      0 < r → 0 < q → 1 ≤ L → 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) → τ ≤ digits A c L →
      ∃ N, ∃ h : totalWidth K r b (2*digits A c L) τ ≤ N, ∃ U : Circuit N,
        (U.length:ℝ) ≤ guardedCost (K+b^2) (Price r b q (digits A c L) τ
          (directCharge F B s E b σ A c L)) ∧ works hr hb h U g q (Real.exp (-A*L)) := by sorry

variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem amplitude (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (v : BitVec (τ+2)) (ht : |(v.toInt:ℝ) / 2^τ| ≤ 1)
    (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x : V n (2*r)) :
    let P := inlet K hr hb hn (register a dual y n v z)
    let T := applyTensor n (chosen r hg dual y) a ((v.toInt:ℝ) / 2^τ) u
    ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * δ := by sorry

theorem zero_overflow (hw : works hr hb h U g q δ)
    (j : Digit (K+b^2)) (hj : b^2 < j.val) (w : Space (payloadWidth r b κ τ)) :
    run U (ReachPad h (tagged (off j) w)) = ReachPad h (tagged (off j) w) := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Original alphabet, both signs, actual continuous output

Write and reverse the seed-dependent basis changes on the full invariant
domain. The ideal output has the identical design seed and vacuum.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r k l j L K d : ℕ} {C A a x y : ℝ}

def simulate (k l L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) :
    Module.End ℂ (Space k l g r D.n) :=
  readBasis k l g r dual D * runRestricted k l L A a hg h dual D y * writeBasis k l g r dual D

theorem ready_norm (D : Haar.Design (g*r)) (v : States k l g r) :
    ‖ready k l g r D v‖ = ‖v‖ := by sorry

theorem read_distance (dual : Bool) (D : Haar.Design (g*r)) (v w : Space k l g r D.n) :
    ‖readBasis k l g r dual D v - readBasis k l g r dual D w‖ = ‖v-w‖ := by sorry

theorem simulate_error (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (v w : States k l g r) :
    let e := preparation k l g r dual D
    let b := ready k l g r D
    ‖simulate k l L A a hg h dual D y (b v) - b w‖ =
      ‖runRestricted k l L A a hg h dual D y (e v) - e w‖ := by sorry

theorem restricted_loop [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L)
    (he' : (2*bill A a)^2 ≤ L)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (v : States k l g r) (hv : SetZero v) (hn : ‖v‖ = 1) :
    let b := ready k l g r D
    ‖simulate k l L A a (chosen_count hg) h dual D y (b v) -
      b (QueryPrecision.evolution (restricted k l h dual) (g*r:ℕ) y v)‖ ≤ Real.exp (-A*L) := by sorry

theorem width_le (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) : d ≤ g*r := by sorry

def input (k l g r : ℕ) (D : Haar.Design (g*r)) (hj : j ≤ d) (hw : d ≤ g*r) :
    HaarPair.Space k l j d →ₗ[ℂ] Space k l g r D.n :=
  (ready k l g r D).comp (pad k l (inside (hj.trans hw)) hw).toLinearMap

theorem input_norm (D : Haar.Design (g*r)) (hj : j ≤ d) (hw : d ≤ g*r)
    (v : HaarPair.Space k l j d) : ‖input k l g r D hj hw v‖ = ‖v‖ := by sorry

def difference (k l g r L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (hj : j ≤ d) (hw : d ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (x : ℝ) :
    HaarPair.Space k l j d →ₗ[ℂ] Space k l g r D.n :=
  let e := input k l g r D hj hw
  let y := x*((g*r:ℕ):ℝ)/d
  let T := simulate k l L A a hg (hj.trans hw) dual D y
  let V := QueryPrecision.evolution (interaction k l j d dual) d x
  T.comp e - e.comp V.toLinearMap

theorem unit_error [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ K) (hk' : l ≤ K)
    (he : (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L)
    (he' : (2*bill A a)^2 ≤ L)
    (hx : |x| ≤ 1) (v : HaarPair.Space k l j d) (hn : ‖v‖ = 1) :
    ‖difference k l g r L A a (chosen_count hg) hj (width_le hg hr) dual D x v‖ ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Batch Bands
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dyadic scheduling with one simultaneous supply of product devices for
all the coherent index sets used during the physical construction. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode.Linear
open InteractionLayerLedger
open InteractionLayerShare
open QueryPhysical (Library Priced)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold pulseDegree callBits)
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput tagFee basis result common_script)
open RowHalvingPaid (rank polynomial tag_price)
open RowHalvingScale (Call Valid)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
variable {M d D L N G R t g w : ℕ} {h δ A : ℝ} {lib : Library}

open InteractionLayerLedger.Comb (BandRoute band_price table_depth)

abbrev BandSlots := slotsBy BandRoute

theorem paid_band [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hL : threshold (τ+6) 1 10 ≤ N)
    (hM : (M:ℝ) ≤ Real.exp N) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hb : Bank lib (callBits N (τ+6) 1 10) M d D G R δ)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hg : gateCost M g ≤ M*N^t)
    (hr : BandRoute M d w D N 10 g τ (by omega) (UnitInput M d w)) :
    Forward lib M d w N 10 D (priceBound M N 10 t τ) (priceBound M N 10 t τ)
      (peak M D G) (loss M N δ) (by omega) (UnitInput M d w) := by sorry

end FourierSchur.RecursionNode.Linear
end

/-! Combining the physical products with the fixed digital schedule.
Here H is the extra precision used in the implementation of one
pulse, including its repetitions of tensor products. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Recursion
open QueryPhysical (Library Priced)
open QueryPulseThreshold (threshold)
open RowHalvingPaid (polynomial)
variable {p c H : ℝ}

theorem band_schedule (hp : Rank.omega < 2+p) (hp' : 0 < p) (hc : 0 < c)
    (t : ℕ) (ht : 2 ≤ t) (hH : 0 ≤ H) :
    ∃ F : ℝ, ∃ e : ℕ, 0 < F ∧ 1 ≤ e ∧
    ∀ {L n d m W : ℕ} {A Y : ℝ}, 1000 ≤ L → F ≤ (L:ℝ) →
      threshold (1+4+6) 1 10 ≤ L^2 →
      2 ≤ Y → 16 * (L:ℝ)^e ≤ Y^(p/2) → 0 < A →
      1000+64*(A+(H+(2*c+12))*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      2 ≤ m → m ≤ n → m < 2^d → 1 ≤ W → W ≤ m →
      (∀ {u v : ℕ} {a : ℝ}, 2 ≤ u → u ≤ n → 1 ≤ v → v ≤ u →
        0 < a → 1000+64*(a+(H+(2*c+12))) ≤ (L:ℝ) →
        ∀ J b : Site → ℕ, (∀ q ∈ program L u v, timed L u (a+4) (J q) (b q) q) →
        ∀ {lib : Library} {R : ℕ}, Priced lib R →
          (∀ (X I : Type) [Fintype I], Products X I lib (segmentSize (radius u v) Y) (Real.exp (c*L)) ((L:ℝ)^c)
            (Real.exp (-(a+H)*L))) →
          ∀ q ∈ program L u v, ∀ z ∈ batch L u (J q) q, Linear.BandSlots lib L t a z) →
      (GateBounds.narrow Main.data m W).both (gateTarget p ((L:ℝ)^e) Y m W)
        (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode
end

end

-- Recursion Node Global Adaptive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Solve the polynomial and logarithmic parameters of the adaptive
tree, including segmentation and all tensor-induced Fourier children.
Only a single positive-length digital query and the routing of one
column remain at the physical boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (narrow)
open QueryPhysical (Library Priced Compiles digitalStep)
open QueryPulseThreshold (threshold callBits)
open InteractionLayerLedger (ColumnRoute)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (gateCost)
open Recursion (segmentSize radius radius_nonneg weight weight_lower)
open RowHalvingScale (Call)
variable {X I : Type} [Fintype I] {p c H a : ℝ} {L t r : ℕ} {lib : Library}

/-- One digital query with the work, tensor area and largest
dimension promised by the Section 7 construction. -/
def pulseSlot (lib : Library) (L t K j D : ℕ) (a : ℝ) : Prop :=
  let P := (L^2)^t
  let b := callBits (L^2) (Linear.τ+6) 1 10
  Compiles lib (digitalStep b K j D) (K*P) (max 1 ((K:ℝ)/D)*P)
    (Real.exp (-(a+Linear.extra)*L))

/-- The input consists of the local query generator and the
simultaneous routing of all lengths in a column. The segment library
and accuracy are supplied by the recursion, not external oracles. -/
def Assignment (X I : Type) [Fintype I] (L t : ℕ) (H c : ℝ) : Prop :=
  (∀ {s : ℕ} {a : ℝ} {lib : Library}, 1 ≤ s → 0 < a →
    1000+64*(a+(H+(2*c+12))) ≤ (L:ℝ) →
    Products X I lib s (Real.exp (c*L)) ((L:ℝ)^c) (Real.exp (-(a+H)*L)) →
    ∀ {K j D : ℕ}, 0 < K → (K:ℝ) ≤ Real.exp L → K ≤ D^2 →
      0 < j → j ≤ D → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
      pulseSlot lib L t K j D a) ∧
  (∀ {M d w D : ℕ}, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    2 ≤ d → d ≤ D → 0 < w → w ≤ D → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ g : ℕ, gateCost M g ≤ M*(L^2)^t ∧
      ∀ hd : 1 ≤ d, ColumnRoute M d w D (L^2) 10 g Linear.τ hd (UnitInput M d w))

theorem assign_slots (hc : 0 < c) (hh : 0 ≤ H) (hL : 100 ≤ L)
    (hs : Assignment X I L t H c) {m W J b s : ℕ} {q : Site} {z : Call}
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ha : 0 < a) (hwide : 1000+64*(a+(H+(2*c+12))) ≤ (L:ℝ))
    (hr : Priced lib r) (hpos : 1 ≤ s)
    (hp : Products X I lib s (Real.exp (c*L)) ((L:ℝ)^c) (Real.exp (-(a+H)*L)))
    (hq : q ∈ program L m W) (ht : timed L m (a+4) J b q) (hz : z ∈ batch L m J q) :
    Linear.Slots lib L t a z := by sorry

/-- A uniform price for every positive capacity and width. The two
physical obligations refer only to digital pulses and their routing;
no prices, precision or induction hypotheses are required of the
caller for Fourier children or tensor-power circuits. -/
theorem adaptive_fourier (hp : Rank.omega < 2+p) (hp' : 0 < p) (hc : 0 < c)
    (X I : Type) [Fintype I] (ht : 2 ≤ t) (hH : 0 ≤ H) (T : ℕ) :
    ∃ k e : ℕ, 1 ≤ k ∧
    ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let L := expandedClock k n ε
    (n ≤ (L^5)^4 ∨ (T ≤ L → Assignment X I L t H c)) →
      (narrow Main.data n W).both
        (weight p n W * ((8000*(k:ℝ))*Real.log (2*n/ε))^e) ε := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Global Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single low-level physical interface for the entire direct tree.
The work clock is quadratic in the precision parameter; this keeps
all synthesis exponents independent of depth and target accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open QueryPhysical (Library)
open QueryPulseThreshold (threshold)
open GateBounds (narrow)
open Recursion (radius weight radius_one radius_nonneg)
open RowHalvingPaid (Slots polynomial rank)
open RowHalvingScale (Call tolerance)

theorem tree_slots :
    ∃ N : ℕ, ∀ {L t : ℕ}, N ≤ L → 2 ≤ t →
    ∀ {d m W : ℕ} {A : ℝ} {p : Deck}, Tree L d m W A p →
    1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    0 < A → 1000 + 64*(A+7*d) ≤ (L:ℝ) →
    ∀ {lib : Library}, ∀ r ∈ p.requests, Slots lib L t r.1 →
    Devices lib (polynomial L t) r.2 r.1 := by sorry

def scaling (n W P : ℕ) (v : ℝ) := radius n W ^ v * (P:ℝ)^⌈v⌉₊

theorem lift_dimension {n W P : ℕ} {v K : ℝ} {w : ℕ → ℝ}
    (hP : 1 ≤ P) (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hw : ∀ a : ℕ, w a ≤ (a:ℝ)^2 * ((a:ℝ)^v * K)) :
    ∀ a : ℕ, (a:ℝ) ≤ radius n W * P →
    w a ≤ (a:ℝ)^2 * (scaling n W P v * K) := by sorry

theorem lift_price {n W L t : ℕ} {v : ℝ} (K : ℝ)
    (hL : 1 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ n) (hv : 0 ≤ v) (e : ℕ) :
    let P := polynomial L t
    n * (L:ℝ)^e * (1+P*(1+scaling n W P v*K)) ≤
      weight v n W * (2+K) * (L:ℝ)^(e+2*rank 1 10 t*(1+⌈v⌉₊)) := by sorry

theorem precision_padding (N : ℕ) {n : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    let u := scaleBits n ε + N
    2 ≤ u ∧ Real.log (2*n/ε) ≤ u ∧
      ((2000*u:ℕ):ℝ) ≤ (8000+2000*N)*Real.log (2*n/ε) := by sorry

/-- The precision threshold and exponent are uniform. Each low-level
slot asks for a physical query bank and a single routed column using
the exact alphabet, divisor and bit width required by the request. -/
theorem global_slots :
    ∃ N e : ℕ, ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let u := scaleBits n ε + N
    let L := 2000*u
    ∃ p : Deck, Tree L (2*u+1) n W 1 p ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {w : ℕ → ℝ} {v K : ℝ} {t : ℕ},
      0 ≤ v → 0 ≤ K → 2 ≤ t → Weighted lib w →
      (∀ a : ℕ, w a ≤ (a:ℝ)^2 * ((a:ℝ)^v*K)) →
      (∀ r ∈ p.requests, Slots lib L t r.1) →
        (narrow Main.data n W).both
          (weight v n W * (2+K) * ((8000+2000*N)*Real.log (2*n/ε))^
            (e+2*rank 1 10 t*(1+⌈v⌉₊))) ε := by sorry

end FourierSchur.RecursionNode

end
end

-- Row Circuit Generator Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The chronological request tape stores binary integers and a direction bit.
Its real-valued interpretation is only used for the correctness proof. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open RecursionNodePrint A2TM EffectiveLibraryBits TMList
open RowHalvingPrint (Token decode)
open RowHalvingScale (tolerance)
open RecursionNode (Deck Tree)
variable {L d n W A : ℕ} {p : Deck}

abbrev Ticket := Token × ℕ
def sequence (r : Record) : List Ticket :=
  r.2.2.2.1.vals.flatMap (fun s => s.2.vals.map (fun t => (t,r.2.2.1+4)))

def tape (L d n W A : ℕ) : List Ticket := (RecursionNodePrint.table L d n W A).flatMap sequence
def restore (L : ℕ) (z : Ticket) : RecursionNode.Request :=
  (decode z.1,tolerance z.2 L)

theorem sequence_read (L : ℕ) (r : Record) :
    (sequence r).map (restore L) = RecursionNodePrint.read L r := by sorry

theorem tape_eq (h : Tree L d n W (A:ℝ) p) (hu : usable L n W) :
    (tape L d n W A).map (restore L) = p.requests := by sorry

theorem sequence_fast : Fast (fun r : Record => Rows.mk (sequence r)) := by sorry

theorem flatten_fast : Fast (fun x : Rows Record => Rows.mk (x.vals.flatMap sequence)) := by sorry

theorem tape_fast {α : Type} [Data α] {l k m w a : α → ℕ}
    (hl : Small l) (hk : Small k) (hm : Small m) (hw : Small w) (ha : Small a) :
    Fast (fun x => Rows.mk (tape (l x) (k x) (m x) (w x) (a x))) := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Column Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Wiring the mass column on the table, address and reusable scratch registers -/
set_option autoImplicit false
set_option maxHeartbeats 260000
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

open Control (flat promote)
open GridFlagAux (turn)
open SmallColumn (order)

def columnIndex (p : ℕ × ℕ × ℕ) (i : ℕ) :=
  if i < p.2.2 then p.1+p.2.1+i else
  if i < p.2.2+p.2.1 then p.1+(i-p.2.2) else p.1+i

theorem columnIndex_fast : Fast (fun z : (ℕ × ℕ × ℕ) × ℕ => columnIndex z.1 z.2) := by sorry

theorem columnIndex_order (n m b t : ℕ) (j : Fin (b+m+t)) :
    (order n m b t (.inl j)).val = columnIndex (n,m,b) j.val := by sorry

theorem uniform_column {u v h r : ℕ → ℕ} {C : ∀ q, Circuit (h q+v q+r q)}
    (hu : Fast u) (hv : Fast v) (hh : Fast h) (hr : Fast r)
    (hc : Uniform parameters (fun q => h q+v q+r q) C) :
    Uniform parameters (fun q => u q+v q+(h q+r q))
      (fun q => place (order (u q) (v q) (h q) (r q)) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From real pulse durations to the actual signed input word
The same register can be used on every length and every group. Both
endpoints of the time interval and negative durations are included.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {K n N b g r q κ τ : ℕ} {δ t : ℝ}

def clockWord (τ : ℕ) (t : ℝ) := BitVec.ofInt (τ+2) ⌊t*2^τ⌋
def clock (τ : ℕ) (t : ℝ) := ((clockWord τ t).toInt:ℝ) / 2^τ

theorem clock_bound (τ : ℕ) (ht : |t| ≤ 1) :
    |clock τ t| ≤ 1 ∧ |clock τ t - t| ≤ ((2:ℝ)^τ)⁻¹ := by sorry

theorem time_change {m : ℕ} (dual : Bool) (Z : Matrix (Fin m) (Fin m) ℂ)
    (hs : IsSelfAdjoint Z) (s t : ℝ) :
    ‖ideal dual s Z - ideal dual t Z‖ ≤ |s-t| * ‖Z‖ := by sorry

theorem time_tensor (p : Pulse g r) (a : Fin g) (u : Point g r) (ht : |t| ≤ 1)
    (τ : ℕ) (hn : n ≤ b^2) (hz : u ∉ bad p (q/2)) (v : V n (2*r)) :
    ‖applyTensor n p a (clock τ t) u v - applyTensor n p a t u v‖ ≤
      ‖v‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2))) := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent original times and arbitrary reference systems

The controlled map acts on the actual seed and oscillator domain. Its
error is compared to the original word evolution with all work registers
restored to their common input state. The bound has no reference dimension.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r k l j L K d : ℕ} {C A a x y : ℝ}

theorem scaled_error [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ K) (hk' : l ≤ K)
    (he : (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L)
    (he' : (2*bill A a)^2 ≤ L)
    (hx : |x| ≤ 1) (v : HaarPair.Space k l j d) :
    ‖difference k l g r L A a (chosen_count hg) hj (width_le hg hr) dual D x v‖ ≤
      ‖v‖ * Real.exp (-A*L) := by sorry

theorem continuous_original {I : Type*} [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ K) (hk' : l ≤ K)
    (he : (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L)
    (he' : (2*bill A a)^2 ≤ L)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (v : I → HaarPair.Space k l j d)
    (hn : HasSum (fun i => ‖v i‖^2) 1) :
    let hw := width_le hg hr
    let e := input k l g r D hj hw
    let R := fun i => simulate k l L A a (chosen_count hg) (hj.trans hw) dual D
      (x i*((g*r:ℕ):ℝ)/d)
    let err := fun i => ‖R i (e (v i)) -
      e (QueryPrecision.evolution (interaction k l j d dual) d (x i) (v i))‖
    (Summable fun i => err i ^ 2) ∧ Real.sqrt (∑' i, err i ^ 2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Global Main
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Four gate bounds with the original Main.data encodings and a
single pair of constants. Both conversion stages are the physical
circuits from the selector. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (GateTheorem)

/-- Gate counts in the exact statement of GateBounds.GateTheorem.
The lower-level assignment has a fixed threshold independent of the
dimension, width, target error and depth. -/
theorem physical_bounds {τ c H : ℝ} (hτ : Rank.omega < τ)
    (X I : Type) [Fintype I] {t T : ℕ} (hc : 0 < c) (ht : 2 ≤ t) (hH : 0 ≤ H)
    (h : ∀ L : ℕ, T ≤ L → Assignment X I L t H c) :
    GateTheorem Main.data τ := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Global Digital
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Work directly with gate lists for the digital slots. A global square
price is derived by restricting the tensor library to the dimensions
actually reached by these slots, without assuming a quadratic bound at
unbounded dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (narrow)
open QueryPhysical (Library Billed Compiles digitalStep)
open QueryPulseThreshold (callBits callExponent)
open InteractionLayerLedger (ColumnRoute)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (gateCost)
open RowHalvingScale (Call)
open RowHalvingPaid (Slots rank)
open Recursion (radius radius_nonneg weight)
variable {lib : Library} {n W b j M D L R t : ℕ} {v K H : ℝ}

def charges (v K : ℝ) (a : ℕ) := (a:ℝ)^2 * ((a:ℝ)^v * K)

def onRange (H : ℝ) (lib : Library) : Library :=
  fun n a c => (a:ℝ) ≤ H ∧ lib n a c

theorem range_charge (hv : 0 ≤ v) (hk : 0 ≤ K)
    (hw : Weighted lib (charges v K)) :
    QueryPhysical.Priced (onRange H lib) ⌈H^v * K⌉₊ := by sorry

theorem range_billed {c : Model.Circuit n} {l : List ℕ} (hg : Billed lib c R l)
    (hl : ∀ a ∈ l, (a:ℝ) ≤ H) : Billed (onRange H lib) c R l := by sorry

def dial (L : ℕ) := callBits (L^2) (1+4+6) 1 10

def digitalPrice (L t : ℕ) := (L^2)^t

def digitalTolerance (L : ℕ) := Real.exp (-callExponent (1+4+6) 1 10 * ((L^2:ℕ):ℝ))

def digital (lib : Library) (L t M d D : ℕ) : Prop :=
  ∀ u j : ℕ, 0 < u → u ≤ M → 0 < j → j ≤ d →
    Compiles lib (digitalStep (dial L) u j D) (u* digitalPrice L t)
      (max 1 ((u:ℝ)/D)* digitalPrice L t) (digitalTolerance L)

def route (L t : ℕ) (a : Call) : Prop :=
  let M := a.change.cap
  let d := a.change.alphabet
  ∃ g : ℕ, gateCost M g ≤ M * digitalPrice L t ∧
    ∀ hd : 1 ≤ d, ColumnRoute M d a.change.limit a.D (L^2) 10 g (1+4) hd (UnitInput M d a.change.limit)

theorem local_digital {a : Call} (hm : 0 < a.change.cap)
    (hd : 0 < a.change.alphabet) (hD : a.change.alphabet ≤ a.D)
    (hr : max 1 ((a.change.cap:ℝ) / a.D) ≤ H)
    (hv : 0 ≤ v) (hk : 0 ≤ K) (hw : Weighted lib (charges v K))
    (hq : digital lib L t a.change.cap a.change.alphabet a.D)
    (hs : route L t a) :
    Slots (onRange (H * digitalPrice L t) lib) L t a := by sorry

theorem global_digital :
    ∃ N e : ℕ, ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let u := scaleBits n ε + N
    let L := 2000*u
    ∃ p : Deck, Tree L (2*u+1) n W 1 p ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {v K : ℝ} {t : ℕ},
      0 ≤ v → 0 ≤ K → 2 ≤ t → Weighted lib (charges v K) →
      (∀ r ∈ p.requests, digital lib L t r.1.change.cap r.1.change.alphabet r.1.D ∧
        route L t r.1) →
        (narrow Main.data n W).both
          (weight v n W * (2+K) * ((8000+2000*N)*Real.log (2*n/ε))^
            (e+2*rank 1 10 t*(1+⌈v⌉₊))) ε := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Use Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent use and erasure of a reversible lookup table, including binary generation -/
set_option autoImplicit false
set_option maxHeartbeats 195000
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

open BitCircuit (Encoding width)
open NandCompiler (clean_ket)
open SmallColumn (order)
open COneCost (Column)
variable {w : ℕ} {A B X : Type} [Encoding A] [Encoding B]

def Loads (g : A → B) (m w : ℕ) (U : Circuit (width A+m+(width B+w))) : Prop :=
  ∀ (x : A) (y : Bits m),
    run U (ket (join (join (BitCircuit.code x) y) (zeros (width B+w)))) =
      ket (join (join (BitCircuit.code x) y) (join (BitCircuit.code (g x)) (zeros w)))

theorem loader_exists (m : ℕ) {G : ℕ} {g : A → B} (hg : SmallBatch.Realizes g w G) :
    ∃ U : Circuit (width A+m+(width B+w)), U.length ≤ G ∧ Loads g m w U := by sorry

theorem column_widen {d : X → B} {f : X → Bits m → ℂ} {C : Circuit (width B+m+t)}
    (hc : Column d f t C) (ht : t ≤ w) :
    Column d f w (widen (Nat.add_le_add_left ht (width B+m)) C) := by sorry

def useTable (n m b : ℕ) (ht : t ≤ w) (U : Circuit (n+m+(b+w)))
    (C : Circuit (b+m+t)) :=
  U ++ place (order n m b w) (widen (Nat.add_le_add_left ht (b+m)) C) ++ dagger U

theorem useTable_length (ht : t ≤ w) (U : Circuit (n+m+(b+w))) (C : Circuit (b+m+t)) :
    (useTable n m b ht U C).length = 2*U.length + C.length := by sorry

theorem useTable_column {g : A → B} {a : X → A} {f : X → Bits m → ℂ} (ht : t ≤ w)
    {U : Circuit (width A+m+(width B+w))} {C : Circuit (width B+m+t)}
    (hu : Loads g m w U) (hc : Column (fun i => g (a i)) f t C) :
    Column a f (width B+w) (useTable (width A) m (width B) ht U C) := by sorry

theorem uniform_useTable {u v h r s : ℕ → ℕ}
    {U : ∀ q, Circuit (u q+v q+(h q+r q))} {C : ∀ q, Circuit (h q+v q+s q)}
    (hu : Fast u) (hv : Fast v) (hh : Fast h) (hr : Fast r)
    (ht : ∀ q, s q ≤ r q)
    (hU : Uniform parameters (fun q => u q+v q+(h q+r q)) U)
    (hC : Uniform parameters (fun q => h q+v q+s q) C) :
    Uniform parameters (fun q => u q+v q+(h q+r q))
      (fun q => useTable (u q) (v q) (h q) (ht q) (U q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The comparison on actual word amplitudes for a real duration -/
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate Tableaux
open scoped Classical Matrix
variable {K n N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def penalty (b q τ : ℕ) (δ : ℝ) := δ + (b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2))

theorem penalty_nonneg (b q τ : ℕ) (hδ : 0 ≤ δ) : 0 ≤ penalty b q τ δ := by sorry

theorem real_amplitude [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x : V n (2*r)) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ t) z)
    let T := applyTensor n (chosen r hg dual y) a t u
    ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * penalty b q τ δ := by sorry

theorem real_word [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ t) z)
    ‖run U (ReachPad h (P (WithLp.toLp 2 v))) - ReachPad h (P (WithLp.toLp 2 w))‖^2 ≤
      (∑ i, ‖v i‖^2) * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Walk Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit design parameters and polynomial seed size for (7.2) -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open PaddedPhysical HaarFinalParam

variable {L c d b T q : ℕ} {a : ℝ}

def designCoefficient (a : ℝ) := ⌈128*(a+1)⌉₊
def order (L c : ℕ) := 4*cut L c
def accuracy (L c : ℕ) (a : ℝ) := designCoefficient a * cut L c * L

theorem coefficient_lower (a : ℝ) : 128*(a+1) ≤ (designCoefficient a:ℝ) := by sorry

theorem coefficient_upper (hL : 240 ≤ L) (hl : 80*(a+1)+1 ≤ L) :
    designCoefficient a ≤ L^2 := by sorry

theorem order_upper (hL : 240 ≤ L) (c : ℕ) : order L c ≤ L^(c+4) := by sorry

theorem accuracy_upper (hL : 240 ≤ L) (hl : 80*(a+1)+1 ≤ L) (c : ℕ) :
    accuracy L c a ≤ L^(2+(c+4)+1) := by sorry

theorem bits_lower (hL : 240 ≤ L) (c d : ℕ) : 3 ≤ bits L c d := by sorry

theorem bits_upper (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) : bits L c d ≤ L^2 := by sorry

def seedPower (c : ℕ) := 1+(6+(1+(c+4)*4044)+1)+3+(2+(c+4)+1)

namespace PairLibrary
variable (G : PairLibrary)

theorem choices_lower (hb : 3 ≤ b) : 2 ≤ G.choices b := by sorry

theorem choices_upper (hm : G.count+1 ≤ L) (hb : b ≤ L^2) : G.choices b ≤ L^3 := by sorry

theorem steps_upper (hL : 240 ≤ L) (hm : G.count+1 ≤ L) (hR : G.constant ≤ L)
    (hb : b ≤ L^2) (hT : T ≤ L^(c+4)) (hq : q ≤ L^(2+(c+4)+1)) :
    G.steps b T q ≤ L^seedPower c := by sorry

def length (L d : ℕ) (a : ℝ) :=
  G.steps (bits L countPower d) (order L countPower) (accuracy L countPower a)

theorem length_bound (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hs : (d:ℝ) ≤ Real.exp (a*L))
    (hm : G.count+1 ≤ L) (hR : G.constant ≤ L) :
    G.length L d a ≤ L^seedPower countPower := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Global Bands
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Gate theorem at the dyadic routing interface. The tensor-power
circuits work with arbitrary finite index types, including the indices
of a single digital pulse and its spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (narrow GateTheorem)
open QueryPhysical (Library Priced)
open InteractionLayerLedger.Comb (BandRoute)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (gateCost)
open Recursion (segmentSize radius weight)
open RowHalvingScale (Call)
variable {p c H a : ℝ} {L t r : ℕ} {lib : Library}

def BandInputs (L t : ℕ) (H c : ℝ) : Prop :=
  (∀ {s : ℕ} {a : ℝ} {lib : Library}, 1 ≤ s → 0 < a →
    1000+64*(a+(H+(2*c+12))) ≤ (L:ℝ) →
    (∀ (X I : Type) [Fintype I], Products X I lib s (Real.exp (c*L)) ((L:ℝ)^c) (Real.exp (-(a+H)*L))) →
    ∀ {K j D : ℕ}, 0 < K → (K:ℝ) ≤ Real.exp L → K ≤ D^2 →
      0 < j → j ≤ D → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
      pulseSlot lib L t K j D a) ∧
  (∀ {M d w D : ℕ}, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 →
    2 ≤ d → d ≤ D → 0 < w → w ≤ D → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    ∃ g : ℕ, gateCost M g ≤ M*(L^2)^t ∧
      ∀ hd : 1 ≤ d, BandRoute M d w D (L^2) 10 g Linear.τ hd (UnitInput M d w))

theorem assign_bands (hc : 0 < c) (hh : 0 ≤ H) (hL : 100 ≤ L)
    (hs : BandInputs L t H c) {m W J b s : ℕ} {q : Site} {z : Call}
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ha : 0 < a) (hwide : 1000+64*(a+(H+(2*c+12))) ≤ (L:ℝ))
    (hr : Priced lib r) (hpos : 1 ≤ s)
    (hp : (∀ (X I : Type) [Fintype I], Products X I lib s (Real.exp (c*L)) ((L:ℝ)^c) (Real.exp (-(a+H)*L))))
    (hq : q ∈ program L m W) (ht : timed L m (a+4) J b q) (hz : z ∈ batch L m J q) :
    Linear.BandSlots lib L t a z := by sorry

/-- A uniform price for every positive capacity and width. The two
physical obligations refer only to digital pulses and their routing;
no prices, precision or induction hypotheses are required of the
caller for Fourier children or tensor-power circuits. -/
theorem bands_fourier (hp : Rank.omega < 2+p) (hp' : 0 < p) (hc : 0 < c)
    (ht : 2 ≤ t) (hH : 0 ≤ H) (T : ℕ) :
    ∃ k e : ℕ, 1 ≤ k ∧
    ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let L := expandedClock k n ε
    (n ≤ (L^5)^4 ∨ (T ≤ L → BandInputs L t H c)) →
      (narrow Main.data n W).both
        (weight p n W * ((8000*(k:ℝ))*Real.log (2*n/ε))^e) ε := by sorry

/-- Gate counts in the exact statement of GateBounds.GateTheorem.
The lower-level assignment has a fixed threshold independent of the
dimension, width, target error and depth. -/
theorem band_bounds {τ c H : ℝ} (hτ : Rank.omega < τ)
    {t T : ℕ} (hc : 0 < c) (ht : 2 ≤ t) (hH : 0 ≤ H)
    (h : ∀ L : ℕ, T ≤ L → BandInputs L t H c) :
    GateTheorem Main.data τ := by sorry

end FourierSchur.RecursionNode

end
end

-- Small Uniform Column Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Prepare the address using the actual directed scores and reverse the score-producing table -/
set_option autoImplicit false
set_option maxHeartbeats 195000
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

open BitCircuit (width)
open SmallCornersBits (book cap)
open SmallProbability (out scorePrice prob)
open SmallPrepare (digits Scores Addr spread precision)
open Tableaux (Shape)
open COneCost (Column)
variable {L : ℕ}

abbrev dataWidth (k : ℕ) := width (SmallCornersBits.Data k)
abbrev addrWidth (k : ℕ) := digits (cap k)
abbrev scoresWidth (k L : ℕ) := width (Scores (cap k) L)
abbrev driverRoom (k L : ℕ) := SmallPrepare.price (cap k) L
def scoreBank (k L : ℕ) := max (16*scorePrice k (precision L)) (driverRoom k L)
abbrev Driver (k L : ℕ) := Circuit (scoresWidth k L + addrWidth k + driverRoom k L)
abbrev BookList (k L : ℕ) := Circuit (dataWidth k + addrWidth k + SmallColumn.space k L)

def ShapeError (k L : ℕ) (f : Shape k → Addr (cap k) → ℂ) :=
  ∀ s, ∑ z, ‖f s z - (Real.sqrt (spread (prob s) z) : ℂ)‖^2 ≤ (SmallGrowth.loss k L)^2

def Drives (k L : ℕ) (T : Driver k L) :=
  T.length ≤ driverRoom k L ∧ ∃ f : Shape k → Addr (cap k) → ℂ,
    Column (fun s => out k (precision L) (book s)) f (driverRoom k L) T ∧ ShapeError k L f

def ScoresLoaded (k L : ℕ) (U : BookList k L) :=
  U.length ≤ SmallColumn.tableCost k L ∧
    Loads (out k (precision L)) (addrWidth k) (scoreBank k L) U

def BookPrepared (k L : ℕ) (C : BookList k L) :=
  C.length ≤ SmallColumn.cost k L ∧ ∃ f : Shape k → Addr (cap k) → ℂ,
    Column book f (SmallColumn.space k L) C ∧ ShapeError k L f

theorem driver_exists (h : cap k ≤ 2^L) : ∃ T, Drives k L T := by sorry

theorem score_loaders (k L : ℕ) : ∃ U, ScoresLoaded k L U := by sorry

def bookList (k L : ℕ) (U : BookList k L) (T : Driver k L) : BookList k L :=
  useTable (dataWidth k) (addrWidth k) (scoresWidth k L)
    (show driverRoom k L ≤ scoreBank k L from le_max_right _ _) U T

theorem bookList_correct {U : BookList k L} {T : Driver k L} (hu : ScoresLoaded k L U)
    (ht : Drives k L T) : BookPrepared k L (bookList k L U T) := by sorry

variable {u v : ℕ → ℕ}

theorem scoreBank_fast (hu : Fast u) (hv : Fast v) :
    Fast (fun q => scoreBank (u q) (v q)) := by sorry

theorem scoresWidth_fast (hu : Fast u) (hv : Fast v) :
    Fast (fun q => scoresWidth (u q) (v q)) := by sorry

theorem uniform_bookList (hu : Fast u) (hv : Fast v)
    {U : ∀ q, BookList (u q) (v q)} {T : ∀ q, Driver (u q) (v q)}
    (hU : Uniform parameters (fun q => dataWidth (u q)+addrWidth (u q)+SmallColumn.space (u q) (v q)) U)
    (hT : Uniform parameters
      (fun q => scoresWidth (u q) (v q)+addrWidth (u q)+driverRoom (u q) (v q)) T) :
    Uniform parameters (fun q => dataWidth (u q)+addrWidth (u q)+SmallColumn.space (u q) (v q))
      (fun q => bookList (u q) (v q) (U q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit time precision and simultaneous matrix and register budgets -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.PulseCompact
open DigitalPulse DigitalPulse.Arithmetic HaarFinalParam HaarTail
variable {b q L j D g r K : ℕ} {A a c R : ℝ}

theorem repeats_exact (L C : ℕ) : repeats L C = 2*L^C := by sorry

theorem cutoff_exact (L j : ℕ) :
    (repeats L (degree j):ℝ) / 2 = (L:ℝ)^degree j := by sorry

theorem penalty_bound (hA : 0 < A) (hc : 2 ≤ c) (hR : 1 ≤ R)
    (hb : (b:ℝ) ≤ Real.exp (c*R)) (hq : (q:ℝ) ≤ Real.exp (c*R)) :
    penalty b q (digits A c R) (Real.exp (-A*R)) ≤ 2 * Real.exp (-A*R) := by sorry

theorem group_accuracy (hA : 0 < A) (ha : (power j:ℝ) ≤ a)
    (hL : 240 ≤ L) (hg : g = Moments.groupCount K (bits L j D))
    (hr : r = Moments.groupSize K (bits L j D)) (hd : (D:ℝ) ≤ Real.exp (a*L)) :
    let c := a + (degree j:ℝ) + 2
    penalty (capacity r L j) (repeats L (degree j)) (digits A c L) (Real.exp (-A*L)) ≤
      2 * Real.exp (-A*L) := by sorry

theorem group_decay {E ε : ℝ} (hR : 2 ≤ R) (hE : 0 ≤ E)
    (he : E^2 ≤ ε^2 + 4 * Real.exp (-(A+1)*R)^2)
    (hε : 0 ≤ ε) (hε' : ε ≤ 2*Real.exp (-(A+1)*R)) :
    E ≤ Real.exp (-A*R) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Compact Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint data on the two branches of the length comparison
Below capacity a compact word is processed. On overflow the unmodified
word is retained with the spectators and the active payload is blank.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate Tableaux
open scoped Classical Matrix
variable {K n N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def packetPart (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K)
    (R : Input r κ τ) (v : Word n (2*r) → ℂ) :
    Option (Word n (2*r)) → Space (totalWidth K r b κ τ)
  | none => if hs : n ≤ b^2 then inlet K hr hb hs R (WithLp.toLp 2 v) else 0
  | some i => if n ≤ b^2 then 0 else tagged (off (k:=K+b^2) ⟨n,Nat.lt_succ_of_le (hn.trans (Nat.le_add_right _ _))⟩)
      (v i • NandCompiler.ket (w:=payloadWidth r b κ τ) (fun _ => false))

theorem packet_mass [NeZero r] (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K)
    (R : Input r κ τ) (v : Word n (2*r) → ℂ) :
    ∑ i, ‖packetPart hr hb hn R v i‖^2 = ∑ i, ‖v i‖^2 := by sorry

def defect {m : ℕ} (U : Circuit N) (h : m ≤ N) (x y : Space m) :=
  run U (ReachPad h x) - ReachPad h y

theorem packet_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = if b^2 < n then v else tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let R := register a dual y n (clockWord τ t) z
    let P := packetPart hr hb hn R
    ∑ i, ‖defect U h (P v i) (P w i)‖^2 ≤ (∑ i, ‖v i‖^2) * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Designed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Instantiation of the original-alphabet evolution with an actual walk

The library is fixed before choosing any instance. Both the design order
and the accuracy exponent are integers, and the group partition determines
the padded size. No design or moment-bound hypothesis remains.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r k l j L K d b s T q : ℕ} {A a : ℝ}

def transport (e : s = b) (D : Haar.Design b) : Haar.Design s := e.symm ▸ D

theorem transport_good [NeZero s] [NeZero b] (e : s = b) (D : Haar.Design b)
    (h : D.Good T a) : (transport e D).Good T a := by sorry

theorem transport_size (e : s = b) (D : Haar.Design b) : (transport e D).n = D.n := by sorry

theorem transport_weight (e : s = b) (D : Haar.Design b)
    (h : ∀ z, D.p z = (D.n:ℝ)⁻¹) :
    ∀ z, (transport e D).p z = ((transport e D).n:ℝ)⁻¹ := by sorry

namespace PairLibrary
variable (G : PairLibrary)

def sampler (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) : Haar.Design s :=
  transport e (G.distribution (bits L countPower d) (order L countPower)
    (accuracy L countPower a) ((by decide : 2 ≤ 3).trans (bits_lower hL _ _)))

theorem sampler_good [NeZero s] (e : s = 2^bits L countPower d) (hL : 240 ≤ L)
    (a : ℝ) : (G.sampler e hL a).Good (4*cut L countPower)
      (Real.exp (-((designCoefficient a:ℝ)*cut L countPower*L))) := by sorry

theorem sampler_size (e : s = 2^bits L countPower d) (hL : 240 ≤ L)
    (a : ℝ) : (G.sampler e hL a).n = G.choices (bits L countPower d)^G.length L d a := by sorry

theorem sampler_weight (e : s = 2^bits L countPower d) (hL : 240 ≤ L)
    (a : ℝ) (z : Fin (G.sampler e hL a).n) :
    (G.sampler e hL a).p z = ((G.sampler e hL a).n:ℝ)⁻¹ := by sorry

end PairLibrary

theorem size_eq (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) : g*r = 2^bits L countPower d := by sorry

theorem continuous_walk (G : PairLibrary) {I : Type*} [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (dual : Bool)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ K) (hk' : l ≤ K)
    (he : (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L)
    (he' : (2*bill A a)^2 ≤ L)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (v : I → HaarPair.Space k l j d)
    (hn : HasSum (fun i => ‖v i‖^2) 1) :
    let D := G.sampler (size_eq hg hr) hL a
    let hw := width_le hg hr
    let e := input k l g r D hj hw
    let R := fun i => simulate k l L A a (chosen_count hg) (hj.trans hw) dual D
      (x i*((g*r:ℕ):ℝ)/d)
    let err := fun i => ‖R i (e (v i)) -
      e (QueryPrecision.evolution (interaction k l j d dual) d (x i) (v i))‖
    (Summable fun i => err i ^ 2) ∧ Real.sqrt (∑' i, err i ^ 2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Column Label
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent preparation controlled on the old path pair and clean erasure of the diagram -/
set_option autoImplicit false
set_option maxHeartbeats 220000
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

open BitCircuit (width)
open SmallCornersBits (book cap)
open SmallPrepare (Addr)
open SmallColumn (labelSpace labelCost ideal)
open SmallValid (Label Path label)
open Tableaux (FourierLabel)
open COneCost (Column)
variable {L : ℕ}

abbrev labelBank (k L : ℕ) :=
  max (width (Path k)+(16*0+SmallRows.diagramRoom k)) (SmallColumn.space k L)

abbrev LabelList (k L : ℕ) := Circuit (labelBits k+addrWidth k+labelSpace k L)

def DiagramLoaded (hk : 0 < k) (L : ℕ) (D : LabelList k L) :=
  D.length ≤ 2*(192*0+width (Path k))+SmallRows.diagramPrice k ∧
    Loads (SmallGrowth.table hk) (addrWidth k) (labelBank k L) D

def LabelPrepared (k L : ℕ) (A : LabelList k L) :=
  A.length ≤ labelCost k L ∧ ∃ f : FourierLabel k → Addr (cap k) → ℂ,
    Column label f (labelSpace k L) A ∧
      ∀ x, ∑ z, ‖f x z - ideal x z‖^2 ≤ (SmallGrowth.loss k L)^2

theorem diagram_loaders (hk : 0 < k) (L : ℕ) : ∃ D, DiagramLoaded hk L D := by sorry

def labelList (k L : ℕ) (D : LabelList k L) (C : BookList k L) : LabelList k L :=
  useTable (labelBits k) (addrWidth k) (dataWidth k)
    (show SmallColumn.space k L ≤ labelBank k L from le_max_right _ _) D C

theorem labelList_correct {hk : 0 < k} {D : LabelList k L} {C : BookList k L}
    (hd : DiagramLoaded hk L D) (hc : BookPrepared k L C) :
    LabelPrepared k L (labelList k L D C) := by sorry

variable {u v : ℕ → ℕ}

theorem labelBank_fast (hu : Fast u) (hv : Fast v) :
    Fast (fun q => labelBank (u q) (v q)) := by sorry

theorem uniform_labelList (hu : Fast u) (hv : Fast v)
    {D : ∀ q, LabelList (u q) (v q)} {C : ∀ q, BookList (u q) (v q)}
    (hd : Uniform parameters (fun q => inputCount (u q)+labelSpace (u q) (v q)) D)
    (hc : Uniform parameters (fun q => dataWidth (u q)+addrWidth (u q)+SmallColumn.space (u q) (v q)) C) :
    Uniform parameters (fun q => inputCount (u q)+labelSpace (u q) (v q))
      (fun q => labelList (u q) (v q) (D q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Squared errors over the actual design seed and an arbitrary reference -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseCompact
open FockUnitary HaarPulse HaarPulse.Pulse HaarLoops HaarDynamics PulseCoordinate Finset
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

theorem seed_energy (dual : Bool) (D : Haar.Design (g*r)) (x : States k l g r)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ) (h : ℕ) :
    ∑ z, ‖pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D x p t h z‖^2 = ‖x‖^2 := by sorry

theorem assembled_reference {I : Type*} {J : Type} [Fintype J]
    {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {H : Type} [NormedAddCommGroup H]
    (x : I → H) (v : I → Multi J E) (P : E → B) (f : I → J → ℝ)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (hv : ∀ i, ∑ j, ‖v i j‖^2 = ‖x i‖^2)
    {A R ε : ℝ} (hR : 2 ≤ R) (he : 0 ≤ ε) (he' : ε ≤ 2*Real.exp (-(A+1)*R))
    (hs : Summable fun i => ‖seed P (v i)‖^2)
    (ht : Real.sqrt (∑' i, ‖seed P (v i)‖^2) ≤ Real.exp (-(A+1)*R))
    (hf : ∀ i j, (f i j)^2 ≤ ‖v i j‖^2 * ε^2 + 4*‖P (v i j)‖^2) :
    (Summable fun i => ∑ j, (f i j)^2) ∧ Real.sqrt (∑' i, ∑ j, (f i j)^2) ≤
      Real.exp (-A*R) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Average Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Summed wire error after a common cell average of the input and output -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.PulseCompact
open MeasureTheory hiding average
open PulseCoordinate PulseGrid Model
open scoped Classical
variable {M E : Type} [Fintype M] [DecidableEq M] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {n N L : ℕ} [NeZero L]

theorem integrated_error (v w : PulseGrid.Field M E) {S : Set (M → ℝ)} (hs : MeasurableSet S)
    (h : n ≤ N) (c : Circuit N) (δ : ℝ) (A : (M → ZMod L) → E →L[ℂ] Space n)
    (ha : ∀ z x, ‖A z x‖ = ‖x‖) (he : ∀ᵐ x ∂volume, ‖w x‖ = ‖v x‖)
    (hgood : ∀ z, ∀ᵐ x ∂volume, x ∈ cube z → x ∉ S →
      ‖defect c h (A z (v x)) (A z (w x))‖^2 ≤ ‖v x‖^2 * δ^2) :
    ∑ z, ‖defect c h (A z (average v z)) (A z (average w z))‖^2 ≤
      ‖v‖^2 * δ^2 + 4 * ‖cutMap hs v‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Compact Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Orthogonal assembly of every mask, spectator and overflow branch -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate Tableaux Finset
open scoped Classical Matrix
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

abbrev Index (k l r : ℕ) (a : Fin g) :=
  Word l (2*(g*r)) × (Σ s : Finset (Fin k),
    Spectators (letters r a) s × Option (Word s.card (2*r)))

abbrev Distribution (k l r : ℕ) (a : Fin g) :=
  Word l (2*(g*r)) → ∀ s : Finset (Fin k),
    Spectators (letters r a) s → Word s.card (2*r) → ℂ

def mass {a : Fin g} (x : Distribution k l r a) :=
  ∑ y, ∑ s, ∑ i, ∑ z, ‖x y s i z‖^2

theorem mask_le (hk : k ≤ K) (s : Finset (Fin k)) : s.card ≤ K := by sorry

def distribute {a : Fin g} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (R : ℕ → Input r κ τ) (x : Distribution k l r a) (i : Index k l r a) :=
  packetPart hr hb (mask_le hk i.2.1) (R i.2.1.card) (x i.1 i.2.1 i.2.2.1) i.2.2.2

theorem distribute_mass [NeZero r] {a : Fin g} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (R : ℕ → Input r κ τ) (x : Distribution k l r a) :
    ∑ i, ‖distribute hr hb hk R x i‖^2 = mass x := by sorry

theorem distribute_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let D := distribute (k:=k) (l:=l) (a:=a) hr hb hk
      (fun n => register a dual y n (clockWord τ t) z)
    ∑ i, ‖defect U h (D x i) (D w i)‖^2 ≤ mass x * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Walk Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate-by-gate realization of each word of the design

Decode the product distribution by exactly the equivalence used in
`DesignWalk.design`. The reversed gate list accounts for the convention
that the first member of a circuit acts first. All gates are placed on
adjacent wires and come from one fixed alphabet.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model DesignWalk DesignLocal HaarFinalParam PaddedPhysical
open scoped Classical
variable {n s b T q L d : ℕ}

theorem reverse_run (c : Circuit b) : run c.reverse = (c.map Gate.act).prod := by sorry

namespace PairLibrary
variable (G : PairLibrary)

abbrev Index (b : ℕ) := Fin (b-1) × Fin (G.count+1)

def gateAt (z : G.Index b) : Gate b := localGate (z.1,G.gate z.2)

def circuit (z : Fin n → G.Index b) : Circuit b :=
  (List.ofFn fun j => G.gateAt (z j)).reverse

theorem run_circuit (z : Fin n → G.Index b) :
    run (G.circuit z) = walk (letter G.gate b) z := by sorry

theorem length_circuit (z : Fin n → G.Index b) :
    (G.circuit z).length = n := by sorry

theorem library_circuit (z : Fin n → G.Index b) (u : Gate b) (hu : u ∈ G.circuit z) :
    ∃ i : Fin (b-1), ∃ j, u = localGate (i,G.gate j) := by sorry

theorem uncompute_circuit (z : Fin n → G.Index b) (x : Space b) :
    run (dagger (G.circuit z)) (walk (letter G.gate b) z x) = x := by sorry

def digitEquiv (b : ℕ) : G.Index b ≃ Fin (G.choices b) := finProdFinEquiv

def digits (n b : ℕ) : (Fin n → G.Index b) ≃ Tableaux.Word n (G.choices b) :=
  Equiv.arrowCongr (Equiv.refl _) (G.digitEquiv b)

def decode (b T q : ℕ) (hb : 2 ≤ b) :
    Fin (G.distribution b T q hb).n ≃ (Fin (G.steps b T q) → G.Index b) :=
  (Fintype.equivFin _).symm

theorem distribution_run (b T q : ℕ) (hb : 2 ≤ b) (z : Fin (G.distribution b T q hb).n) :
    (G.distribution b T q hb).U z =
      asMatrix b (run (G.circuit (G.decode b T q hb z))) := by sorry

def sampleWord (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :
    Fin (G.sampler e hL a).n ≃ (Fin (G.length L d a) → G.Index (bits L countPower d)) :=
  (finCongr (transport_size e _)).trans
    (G.decode _ _ _ ((by decide : 2 ≤ 3).trans (bits_lower hL _ _)))

def sampleDigits (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) :
    Fin (G.sampler e hL a).n ≃ Tableaux.Word (G.length L d a) (G.choices (bits L countPower d)) :=
  (G.sampleWord e hL a).trans (G.digits _ _)

def matrixCast (e : s = 2^b) (U : UnitaryOn b) : Haar.Group s := e.symm ▸ asMatrix b U

theorem sampler_run (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ)
    (z : Fin (G.sampler e hL a).n) :
    (G.sampler e hL a).U z = matrixCast e (run (G.circuit (G.sampleWord e hL a z))) := by sorry

theorem sampler_digits (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ)
    (z : Fin (G.sampler e hL a).n) (i : Fin (G.length L d a)) :
    (G.digitEquiv _).symm (G.sampleDigits e hL a z i) = G.sampleWord e hL a z i := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Small Uniform Column Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The same padded list acts on every superposition of incoming path pairs -/
set_option autoImplicit false
set_option maxHeartbeats 200000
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

open BitCircuit (width Encoding)
open COneCoherent (super source run_source energy difference)
open SmallValid (label label_injective)
open SmallColumn (labelSpace ideal)
open SmallCornersBits (cap)
open Finset (sum_le_sum sum_mul)
variable {L : ℕ}

theorem coherent_column {A J : Type} [Encoding A] [Fintype J] {a : J → A}
    (ha : Function.Injective a) {w : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    {c : Circuit (width A+m+w)} {f g : J → Bits m → ℂ}
    (hc : COneCost.Column a f w c) (he : ∀ x, ∑ z, ‖f x z - g x z‖^2 ≤ δ^2)
    (hn : width A+m+w ≤ n) (ψ : EuclideanSpace ℂ J) :
    ‖run (widen hn c) (ReachPad (show width A ≤ n by omega)
      (∑ j, ψ j • ket (BitCircuit.code (a j)))) -
      ReachPad (show width A+m ≤ n by omega) (super a g ψ)‖ ≤ δ * ‖ψ‖ := by sorry

theorem column_pass (hn : inputCount k+labelSpace k L ≤ n)
    (hi : labelBits k ≤ n) (hm : inputCount k ≤ n)
    {D : LabelList k L} (hd : LabelPrepared k L D) : InitialPass k L hi hm (widen hn D) := by sorry

theorem column_fits (h : SmallGrowth.room k L ≤ n) : inputCount k+labelSpace k L ≤ n := by sorry

theorem replacement_fits (h : SmallGrowth.room k L ≤ n) : SmallGrowth.mapRoom k ≤ n := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Propagation through any prefix of the group list
The reference and the retained seed are summed in squared norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 310000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarTail PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics HaarFinalParam
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r K D L c h : ℕ} {a C A : ℝ}

theorem apply_schedule {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : PulseChoice) (hA : Real.exp (A+1+4*(a+1)) ≤ L)
    (b : ℕ) (u : ℝ) (as : List (Fin g)) (ε : ℝ) (he : 0 ≤ ε)
    (he' : ε ≤ 2*Real.exp (-(A+1)*L)) (f : W k l g r → ℝ)
    (hf : ∀ v, (f v)^2 ≤ ‖v‖^2 * ε^2 +
      4*‖failed k l (chosen r (chosen_count hg) dual q) ((L:ℝ)^degree c) v‖^2) :
    let op := chosen r (chosen_count hg) dual
    let V := groupProduct (guardedBlock k l (op q) b u) as
    let e := fun i => ∑ z, (f (V (pulseState (k:=k) (l:=l) (g:=g) (r:=r)
      dual dist (x i) (op ∘ p) t h z)))^2
    Summable e ∧ Real.sqrt (∑' i, e i) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Average Function
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Summed wire error after a common cell average of the input and output -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.PulseCompact
open MeasureTheory hiding average
open PulseCoordinate PulseGrid Model
open scoped Classical
variable {M E : Type} [Fintype M] [DecidableEq M] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {n N L : ℕ} [NeZero L]

theorem integrated_fn (v w : PulseGrid.Field M E) {S : Set (M → ℝ)} (hs : MeasurableSet S)
    (h : n ≤ N) (c : Circuit N) (δ : ℝ) (A : (M → ZMod L) → E → Space n)
    (B : (M → ZMod L) → E →L[ℂ] Space n) (hB : ∀ z x, B z x = A z x)
    (ha : ∀ z x, ‖A z x‖ = ‖x‖) (he : ∀ᵐ x ∂volume, ‖w x‖ = ‖v x‖)
    (hgood : ∀ z, ∀ᵐ x ∂volume, x ∈ cube z → x ∉ S →
      ‖defect c h (A z (v x)) (A z (w x))‖^2 ≤ ‖v x‖^2 * δ^2) :
    ∑ z, ‖defect c h (A z (average v z)) (A z (average w z))‖^2 ≤
      ‖v‖^2 * δ^2 + 4 * ‖cutMap hs v‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Compact Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single placed circuit on the full coherent sum, with arbitrary amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate Tableaux Finset
open ShuffleLift (slot slot_run)
open Control (flat place)
open GridFlagAux (turn)
open TensorCall (controlled controlled_norm)
open scoped Classical Matrix
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ} {I : Type} [Fintype I]

def join (p : I → Bits m) (x : I → Space n) := controlled p x (fun _ => 1)

theorem join_mass (p : I → Bits m) (hp : Function.Injective p) (x : I → Space n) :
    ‖join p x‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem join_error (p : I → Bits m) (hp : Function.Injective p) (x y : I → Space n)
    (U : Circuit N) (h : n ≤ N) :
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m) (join p x) (join p y)‖^2 =
      ∑ i, ‖defect U h (x i) (y i)‖^2 := by sorry

variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

def assembled {a : Fin g} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) (z : Axis g r → ZMod (2^κ)) (x : Distribution k l r a) :=
  join p (distribute hr hb hk (fun n => register a dual y n v z) x)

theorem assembly_mass [NeZero r] {a : Fin g} (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (hp : Function.Injective p) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) (z : Axis g r → ZMod (2^κ)) (x : Distribution k l r a) :
    ‖assembled hr hb hk p dual y v z x‖^2 = mass x := by sorry

theorem assembled_error [NeZero r] (hw : works hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (hp : Function.Injective p)
    (ht : |t| ≤ 1) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let A := assembled hr hb hk p dual y (clockWord τ t) z
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m) (A x) (A w)‖^2 ≤
      mass x * (penalty b q τ δ)^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous preparation and inverse preparation of the walk seed

All inactive fields of the word encodings are independent of the word.
The prepared sum is indexed by the same seed as the physical evolution.
The reverse circuit acts on the identical registers.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model BitCircuit NandCompiler InitUniform HaarFinalParam PaddedPhysical
open scoped Classical
variable {n m b q L s d : ℕ}

def seedWidth (n m q : ℕ) := width (Digits n m q)

def seedStart (n m q : ℕ) : Space (seedWidth n m q) :=
  ket (code (start m q (Fin.last n)))

def seedCode (q : ℕ) (v : Tableaux.Word n m) : Bits (seedWidth n m q) :=
  code (dest q (Fin.last n) v)

theorem seedCode_injective (n m q : ℕ) :
    Function.Injective (seedCode (n:=n) (m:=m) q) := by sorry

theorem prepare_digits (n m' q : ℕ) (hm : 2 ≤ m') :
    ∃ c : Circuit (seedWidth n m' q), c.length ≤ budget n m' q ∧
      ‖run c (seedStart n m' q) -
        ∑ v : Tableaux.Word n m', InitFlag.amplitude n m' • ket (seedCode q v)‖ ≤
        n * error q := by sorry

theorem inverse_prepare {w : ℕ} (c : Circuit w) (x y : Space w) :
    ‖run (dagger c) y - x‖ = ‖run c x - y‖ := by sorry

namespace PairLibrary
variable (G : PairLibrary)

def seedBits (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    Fin (G.sampler e hL a).n →
      Bits (seedWidth (G.length L d a) (G.choices (bits L countPower d)) q) :=
  seedCode q ∘ G.sampleDigits e hL a

theorem seedBits_injective (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ)
    (q : ℕ) : Function.Injective (G.seedBits e hL a q) := by sorry

def seedState (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    Space (seedWidth (G.length L d a) (G.choices (bits L countPower d)) q) :=
  ∑ z, (Real.sqrt ((G.sampler e hL a).p z):ℂ) • ket (G.seedBits e hL a q z)

theorem seedState_eq (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    G.seedState e hL a q = ∑ v : Tableaux.Word (G.length L d a) (G.choices (bits L countPower d)),
      InitFlag.amplitude (G.length L d a) (G.choices (bits L countPower d)) • ket (seedCode q v) := by sorry

theorem prepare_seed (e : s = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (q : ℕ) :
    let n := G.length L d a
    let m' := G.choices (bits L countPower d)
    ∃ c : Circuit (seedWidth n m' q), c.length ≤ budget n m' q ∧
      (dagger c).length ≤ budget n m' q ∧
      ‖run c (seedStart n m' q) - G.seedState e hL a q‖ ≤ n * error q ∧
      ‖run (dagger c) (G.seedState e hL a q) - seedStart n m' q‖ ≤ n * error q := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Walk Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary seeds for genuine design walks

The digits are in base 64(b-1). A digit is the gate index plus 64 times
the left wire index. The seed is an ordinary natural number less than
the number of words. No list of matrix entries or gate records is input.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.WalkPrinter
open Model Model.Generation Computability SmallEraseTM
open RationalPair (library numerators numerators_accurate)

def radix (b n : ℕ) : (Fin n → library.Index b) ≃ Fin (library.choices b ^ n) :=
  (library.digits n b).trans finFunctionFinEquiv

structure Job where
  b : ℕ
  n : ℕ
  z : Fin n → library.Index b

def number (w : Job) : ℕ := (radix w.b w.n w.z).val
def key (w : Job) : ℕ := Nat.pair w.b (Nat.pair w.n (number w))
def gates (w : Job) : Circuit w.b := library.circuit w.z

def readTriple (b n x : ℕ) : Option Job :=
  if h : x < library.choices b ^ n then
    some ⟨b,n,(radix b n).symm ⟨x,h⟩⟩
  else none

def readJob (a : ℕ) := readTriple a.unpair.1 a.unpair.2.unpair.1 a.unpair.2.unpair.2

theorem number_bound (w : Job) : number w < library.choices w.b ^ w.n := by sorry

theorem read_key (w : Job) : readJob (key w) = some w := by sorry

def params : Encoding Job Bool where
  encode w := encodeNat (key w)
  decode x := readJob (decodeNat x)
  decode_encode w := by simp [read_key]

theorem length (w : Job) : (gates w).length = w.n := by sorry

def digit (b x i : ℕ) : ℕ := x / library.choices b ^ i % library.choices b

theorem digit_eq (w : Job) (i : Fin w.n) :
    digit w.b (number w) i.val = (library.digitEquiv _ (w.z i)).val := by sorry

def choice (d : ℕ) : Fin (library.count+1) :=
  ⟨d % (library.count+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def singleTape (d p : ℕ) : Tape :=
  recordTwo (d / 64) (d / 64 + 1) (numerators (library.gate (choice d)) p)

theorem describe_letter {b : ℕ} (v : library.Index b) (p : ℕ) :
    Describes p (library.gateAt v) (singleTape (library.digitEquiv b v).val p) := by sorry

def tape (b n x p : ℕ) :=
  (List.range n).flatMap (fun i => singleTape (digit b x (n-1-i)) p)

theorem tape_correct (w : Job) (p : ℕ) :
    Stream p (gates w) (tape w.b w.n (number w) p) := by sorry

end FourierSchur.OriginalAlphabet.WalkPrinter

end
end

-- Small Uniform Growth Parts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Address and map subcircuits feed the physical amplification stage without changing its budget -/
set_option autoImplicit false
set_option maxHeartbeats 230000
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

open SmallGrowth (bankSize widthLayer spaceLayer)
open SmallLayer (before after calls aux)
open SmallColumn (labelSpace)
open SmallCornersBits (cap)
variable {L : ℕ}

abbrev GrowthParts (k L n : ℕ) :=
  LabelList k L × BookList k L × Driver k L × Circuit n × Circuit n

def GrowthValid (hk : 0 < k) (hn : SmallGrowth.room k L ≤ n)
    (B : GrowthParts k L n) : Prop :=
  DiagramLoaded hk L B.1 ∧ ScoresLoaded k L B.2.1 ∧ Drives k L B.2.2.1 ∧
    ForwardWrite (replacement_fits hn) B.2.2.2.1 ∧ ReverseWrite (replacement_fits hn) B.2.2.2.2

theorem growth_parts (hk : 0 < k) (h : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ n) :
    ∃ B, GrowthValid hk hn B := by sorry

def chooseAddress (hn : SmallGrowth.room k L ≤ n) (B : GrowthParts k L n) :=
  widen (column_fits hn) (labelList k L B.1 (bookList k L B.2.1 B.2.2.1))

def applyAddress (hn : SmallGrowth.room k L ≤ n) (B : GrowthParts k L n) :=
  replacePath (replacement_fits hn) B.2.2.2.1 B.2.2.2.2

theorem chooseAddress_correct {hk : 0 < k} {hn : SmallGrowth.room k L ≤ n}
    {B : GrowthParts k L n} (h : GrowthValid hk hn B) :
    InitialPass k L (SmallGrowth.fits hn).1 (SmallGrowth.fits hn).2.1 (chooseAddress hn B) := by sorry

theorem applyAddress_correct {hk : 0 < k} {hn : SmallGrowth.room k L ≤ n}
    {B : GrowthParts k L n} (h : GrowthValid hk hn B) :
    MapPass k (SmallGrowth.fits hn).2.1 (SmallGrowth.fits hn).2.2 (applyAddress hn B) := by sorry

variable {u v w : ℕ → ℕ}

def PrintGrowth (u v w : ℕ → ℕ) (B : ∀ q, GrowthParts (u q) (v q) (w q)) : Prop :=
  Uniform parameters (fun q => inputCount (u q)+labelSpace (u q) (v q)) (fun q => (B q).1) ∧
  Uniform parameters (fun q => dataWidth (u q)+addrWidth (u q)+SmallColumn.space (u q) (v q))
    (fun q => (B q).2.1) ∧
  Uniform parameters (fun q => scoresWidth (u q) (v q)+addrWidth (u q)+driverRoom (u q) (v q))
    (fun q => (B q).2.2.1) ∧
  Uniform parameters w (fun q => (B q).2.2.2.1) ∧ Uniform parameters w (fun q => (B q).2.2.2.2)

theorem uniform_chooseAddress (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (hn : ∀ q, SmallGrowth.room (u q) (v q) ≤ w q) {B : ∀ q, GrowthParts (u q) (v q) (w q)}
    (h : PrintGrowth u v w B) :
    Uniform parameters w (fun q => chooseAddress (hn q) (B q)) := by sorry

theorem uniform_applyAddress (hu : Fast u) (hw : Fast w) (hk : ∀ q, 0 < u q)
    (hn : ∀ q, SmallGrowth.room (u q) (v q) ≤ w q) {B : ∀ q, GrowthParts (u q) (v q) (w q)}
    (h : PrintGrowth u v w B) :
    Uniform parameters w (fun q => applyAddress (hn q) (B q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Average Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The retained cell register and coherent placement over every grid point -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit PulseCoordinate PulseGrid ShearGatesDigits
open Control (place flat)
open GridFlagAux (turn)
open scoped Classical
variable {g r κ n N : ℕ}

abbrev gridBits (g r κ : ℕ) := width (Axis g r → BitVec κ)

def gridCode (z : Axis g r → ZMod (2^κ)) : Bits (gridBits g r κ) :=
  code (fun i => (toMod κ).symm (z i))

theorem grid_inj (g r κ : ℕ) : Function.Injective (gridCode (g:=g) (r:=r) (κ:=κ)) := by sorry

theorem grid_width (g r κ : ℕ) : gridBits g r κ = 4*g*r*r*κ := by sorry

def beside (m : ℕ) (c : Circuit N) := place (turn (flat m N)) c

theorem beside_length (m : ℕ) (c : Circuit N) : (beside m c).length = c.length := by sorry

def allCells (x : (Axis g r → ZMod (2^κ)) → Space n) :=
  join gridCode x

theorem allCells_error (x y : (Axis g r → ZMod (2^κ)) → Space n) (c : Circuit N) (h : n ≤ N) :
    ‖defect (beside (gridBits g r κ) c) (Nat.add_le_add_left h (gridBits g r κ))
        (allCells x) (allCells y)‖^2 =
      ∑ i, ‖defect c h (x i) (y i)‖^2 := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Compact Labels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Spectator labels of linear word-register size
Zero marks a selected position. Other letters have successor codes.
A separate bit distinguishes the two cases even when a word is empty.
-/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit Tableaux Finset SiteWidth
open scoped Classical
variable {k l g r d u : ℕ}

def fixed (s : Finset (Fin k)) (x : Outside s d) (i : Fin k) : Fin (d+1) :=
  if h : i ∈ s then 0 else (x ⟨i,mem_compl.mpr h⟩).succ

theorem fixed_zero (s : Finset (Fin k)) (x : Outside s d) (i : Fin k) :
    fixed s x i = 0 ↔ i ∈ s := by sorry

theorem fixed_inj (s : Finset (Fin k)) : Function.Injective (fixed (d:=d) s) := by sorry

def saved (s : Finset (Fin k)) : Option (Word s.card u) → Bool × (Fin k → Fin (u+1))
  | none => (false,fun _ => 0)
  | some z => (true,fun i => if h : i.val < s.card then (z ⟨i.val,h⟩).succ else 0)

theorem saved_inj (s : Finset (Fin k)) : Function.Injective (saved (u:=u) s) := by sorry

abbrev Labels (k l g r : ℕ) :=
  Word l (2*(g*r)) × (Fin k → Fin (2*(g*r)+1)) × Bool × (Fin k → Fin (2*r+1))

def label {a : Fin g} (i : Index k l r a) : Labels k l g r :=
  (i.1,fixed i.2.1 i.2.2.1.val,saved i.2.1 i.2.2.2)

theorem label_inj (a : Fin g) : Function.Injective (label (k:=k) (l:=l) (r:=r) (a:=a)) := by sorry

def address {a : Fin g} (i : Index k l r a) : Bits (width (Labels k l g r)) :=
  code (label i)

theorem address_inj (a : Fin g) : Function.Injective (address (k:=k) (l:=l) (r:=r) (a:=a)) := by sorry

theorem label_width (k l g r : ℕ) :
    width (Labels k l g r) = l * Nat.clog 2 (2*(g*r)) +
      (k * Nat.clog 2 (2*(g*r)+1) + (1 + k * Nat.clog 2 (2*r+1))) := by sorry

end FourierSchur.PulseCompact

end
end

-- Original Alphabet Design Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical seed width, gate counts, and exponentially small preparation error -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model InitUniform HaarFinalParam PaddedPhysical
variable {n u L s d q : ℕ} {a A : ℝ}

def seedPrecision (L n : ℕ) (A : ℝ) := L^3 + n + ⌈A+2⌉₊ * L

def rowWidth (u q : ℕ) := w u + w u + w u + m q

theorem seedWidth_eq (n u q : ℕ) : seedWidth n u q = n * rowWidth u q := by sorry

theorem rowWidth_bound (h : u ≤ 2^q) : rowWidth u q ≤ 19*q+1 := by sorry

theorem precision_valid (hu : u ≤ L^3) (n : ℕ) (A : ℝ) : u ≤ 2^seedPrecision L n A := by sorry

theorem precision_error (L n : ℕ) (A : ℝ) :
    n * error (seedPrecision L n A) ≤ Real.exp (-(A+2)*L) := by sorry

theorem seed_budget_bound (n : ℕ) (h : u ≤ 2^q) :
    budget n u q ≤ 10^50*n*(q+1)^20 := by sorry

def maxPrecision (L : ℕ) (A : ℝ) := seedPrecision L (L^seedPower countPower) A

theorem maxPrecision_mono (hn : n ≤ L^seedPower countPower) (A : ℝ) :
    seedPrecision L n A ≤ maxPrecision L A := by sorry

namespace PairLibrary
variable (G : PairLibrary)

theorem seed_resources (e : s = 2^bits L countPower d)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hl : 80*(a+1)+1 ≤ L) (hs : (d:ℝ) ≤ Real.exp (a*L))
    (hm : G.count+1 ≤ L) (hR : G.constant ≤ L) (A : ℝ) :
    let n := G.length L d a
    let u := G.choices (bits L countPower d)
    let q := seedPrecision L n A
    let B := 10^50*L^seedPower countPower*(maxPrecision L A+1)^20
    seedWidth n u q ≤ L^seedPower countPower*(19*maxPrecision L A+1) ∧
    ∃ c : Circuit (seedWidth n u q), c.length + (dagger c).length ≤ 2*B ∧
      ‖run c (seedStart n u q) - G.seedState e hL a q‖ ≤ Real.exp (-(A+2)*L) ∧
      ‖run (dagger c) (G.seedState e hL a q) - seedStart n u q‖ ≤ Real.exp (-(A+2)*L) := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Walk TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform generation of all walk words and their inverses

The binary query contains the qubit width, the number of steps, and the
single mixed-radix seed. Only the step count and requested precision are
expanded in unary, paid for by the actual output length and precision.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.WalkPrinter
open Computability Model Model.Generation SmallEraseTM EffectiveLibraryBits
open EffectiveLibraryBinary A2TM EffectiveLibraryTime
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)
open RationalPair (library numerators numerators_fast library_gaussian)
variable {α β : Type} [Data α] [Data β] {x n b p : α → ℕ}

theorem dispatch {m : ℕ} {f : α → Fin (m+1)} (h : Fast (fun a => (f a).val))
    (F : Fin (m+1) → α → β) (hf : ∀ i, Fast (F i)) :
    Fast (fun a => F (f a) a) := by sorry

theorem power_fast (hx : Fast x) (hn : Small n) : Fast (fun a => x a ^ n a) := by sorry

theorem digit_fast (hb : Fast b) (hx : Fast x) (hn : Small n) :
    Fast (fun a => digit (b a) (x a) (n a)) := by sorry

theorem letter_fast (hx : Fast x) (hp : Small p) :
    Fast (fun a => singleTape (x a) (p a)) := by sorry

theorem tape_fast (hb : Fast b) (hn : Small n) (hx : Fast x) (hp : Small p) :
    Fast (fun a => tape (b a) (n a) (x a) (p a)) := by sorry

abbrev Request := (ℕ × Ix) × Ix

def arg (t : Job × ℕ) : Request := ((key t.1,⟨t.1.n⟩),⟨t.2⟩)

theorem query_eq (t : Job × ℕ) : query params t = unsigned (key t.1) ++ unsigned t.2 := by sorry

theorem parse_arg : Writes (charge params gates) (query params) (fun t => code (arg t)) := by sorry

theorem walk_uniform : Generation.Uniform params Job.b gates := by sorry

theorem walk_inverse_uniform : Generation.Uniform params Job.b (fun w => dagger (gates w)) := by sorry

end FourierSchur.OriginalAlphabet.WalkPrinter

end
end

-- Small Uniform Growth Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The joint gate lists used for both growth directions and their full-stage guarantees -/
set_option autoImplicit false
set_option maxHeartbeats 225000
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

open SmallGrowth (bankSize)
open SmallCornersBits (cap)
variable {L : ℕ}

abbrev Ingredients (k L n p : ℕ) := GrowthParts k L n ×
  (ℕ → Circuit (cycleWidth k p)) × PathTest k × PathTest (k+1)

def joined (hn : SmallGrowth.room k L ≤ n) (R : Ingredients k L n p) : StageParts k n p :=
  ⟨chooseAddress hn R.1,applyAddress hn R.1,R.2⟩

def Works (hk : 0 < k) (hn : SmallGrowth.room k L ≤ n) (R : Ingredients k L n p) : Prop :=
  GrowthValid hk hn R.1 ∧ Cores k p R.2.1 ∧ PathValid k R.2.2.1 ∧ PathValid (k+1) R.2.2.2

theorem joined_valid {hk : 0 < k} {hn : SmallGrowth.room k L ≤ n} {R : Ingredients k L n p}
    (h : Works hk hn R) : PartsValid hn (joined hn R) := by sorry

theorem ingredients_exist (hk : 0 < k) (h : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ n)
    (p : ℕ) : ∃ R : Ingredients k L n p, Works hk hn R := by sorry

def Prints (u v w r : ℕ → ℕ) (R : ∀ q, Ingredients (u q) (v q) (w q) (r q)) : Prop :=
  PrintGrowth u v w (fun q => (R q).1) ∧
  Uniform parameters (fun z => cycleWidth (u z.unpair.1) (r z.unpair.1))
    (indexed (fun q => (R q).2.1)) ∧
  PathMachine u (fun q => (R q).2.2.1) ∧
  PathMachine (fun q => u q+1) (fun q => (R q).2.2.2)

theorem prints_joined {u v w r : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (hk : ∀ q, 0 < u q) (hn : ∀ q, SmallGrowth.room (u q) (v q) ≤ w q)
    {R : ∀ q, Ingredients (u q) (v q) (w q) (r q)} (h : Prints u v w r R) :
    PrintedParts u w r (fun q => joined (hn q) (R q)) := by sorry

abbrev Inputs := ∀ q j, Ingredients (level q j) (timeBits q) (stageBank q j) (timeBits q)

def runInputs (R : Inputs) : Components :=
  fun q j => joined (growth_fits (level q j) (timeBits q) (timeBits q)) (R q j)

def InputsValid (R : Inputs) :=
  ∀ q j, Works (level_pos q j) (growth_fits (level q j) (timeBits q) (timeBits q)) (R q j)

def InputsGenerated (R : Inputs) :=
  Prints (fun z => level z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => stageBank z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => R z.unpair.1 z.unpair.2)

theorem runInputs_valid {R : Inputs} (h : InputsValid R) : ComponentsValid (runInputs R) := by sorry

theorem runInputs_generated {R : Inputs} (h : InputsGenerated R) : ComponentsPrinted (runInputs R) := by sorry

theorem full_inputs : ∃ R : Inputs, InputsValid R ∧ Bounds (built (runInputs R)) := by sorry

theorem print_inputs {R : Inputs} (h : InputsValid R) (hu : InputsGenerated R) :
    Uniform parameters work (assemble (built (runInputs R))) ∧
    Uniform parameters work (fun q => dagger (assemble (built (runInputs R)) q)) ∧
    Bounds (built (runInputs R)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Route Place Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Static wire maps for one row of a table

Wiring witnesses are equivalences of individual wire addresses. They do
not use an arbitrary permutation of the computational basis. A witness
works simultaneously for every value of its indexing type.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open FourierSchur.BitCircuit
namespace FourierSchur.PulseRoutePlace

variable {X A B C D : Type} [Encoding A] [Encoding B] [Encoding C] [Encoding D]

structure Wiring (a : X → A) (b : X → B) where
  wires : Fin (width B) ≃ Fin (width A)
  read : ∀ x i, code (a x) (wires i) = code (b x) i

variable {a : X → A} {b : X → B} {c : X → C} {d : X → D}

def Wiring.refl (a : X → A) : Wiring a a := ⟨Equiv.refl _,fun _ _ => rfl⟩

def Wiring.symm (e : Wiring a b) : Wiring b a where
  wires := e.wires.symm
  read x i := by rw [← e.read,Equiv.apply_symm_apply]

def Wiring.trans (e : Wiring a b) (f : Wiring b c) : Wiring a c where
  wires := f.wires.trans e.wires
  read x i := (e.read x _).trans (f.read x i)

def Reads (a : X → A) (b : X → B) (w : Fin (width B) ≃ Fin (width A)) : Prop :=
  ∀ x i, code (a x) (w i) = code (b x) i

theorem Wiring.pair_read (e : Wiring a b) (f : Wiring c d) :
    Reads (fun x => (a x,c x)) (fun x => (b x,d x)) (
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e.wires f.wires).trans finSumFinEquiv)) := by sorry

def Wiring.pair (e : Wiring a b) (f : Wiring c d) :
    Wiring (fun x => (a x,c x)) (fun x => (b x,d x)) where
  wires := finSumFinEquiv.symm.trans ((Equiv.sumCongr e.wires f.wires).trans finSumFinEquiv)
  read := Wiring.pair_read e f

theorem assoc_read (a : X → A) (b : X → B) (c : X → C) :
    Reads (fun x => (a x,b x,c x)) (fun x => ((a x,b x),c x)) (
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      finSumFinEquiv)))) := by sorry

def assoc (a : X → A) (b : X → B) (c : X → C) :
    Wiring (fun x => (a x,b x,c x)) (fun x => ((a x,b x),c x)) where
  wires := finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      finSumFinEquiv)))
  read := assoc_read a b c

theorem exchange_read (a : X → A) (b : X → B) (c : X → C) (d : X → D) :
    Reads (fun x => ((a x,b x),c x,d x)) (fun x => ((a x,c x),b x,d x)) (
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm
    finSumFinEquiv.symm).trans ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))) := by sorry

def exchange (a : X → A) (b : X → B) (c : X → C) (d : X → D) :
    Wiring (fun x => ((a x,b x),c x,d x)) (fun x => ((a x,c x),b x,d x)) where
  wires := finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm
    finSumFinEquiv.symm).trans ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))
  read := exchange_read a b c d

variable {m n : ℕ}

abbrev Other (t : Fin m) := {i : Fin m // i ≠ t}

def without (t : Fin m) (f : Fin m → A) (i : Other t) := f i.val

def splitIndex (t : Fin m) (n : ℕ) : (Other t × Fin n) ⊕ Fin n ≃ Fin m × Fin n where
  toFun
    | .inl (i,j) => (i.val,j)
    | .inr j => (t,j)
  invFun x := if h : x.1 = t then .inr x.2 else .inl (⟨x.1,h⟩,x.2)
  left_inv := by
    rintro (⟨i,j⟩|j)
    · simp [i.property]
    · simp
  right_inv := by
    rintro ⟨i,j⟩
    by_cases h : i = t <;> simp [h]

theorem cut_read (t : Fin m) (f : X → Fin m → A) :
    Reads f (fun x => (without t (f x),f x t)) (
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (loc (Other t) (width A)).symm
    (Equiv.refl _)).trans ((splitIndex t (width A)).trans (loc (Fin m) (width A))))) := by sorry

def cut (t : Fin m) (f : X → Fin m → A) :
    Wiring f (fun x => (without t (f x),f x t)) where
  wires := finSumFinEquiv.symm.trans ((Equiv.sumCongr (loc (Other t) (width A)).symm
    (Equiv.refl _)).trans ((splitIndex t (width A)).trans (loc (Fin m) (width A))))
  read := cut_read t f

end FourierSchur.PulseRoutePlace

end
end
