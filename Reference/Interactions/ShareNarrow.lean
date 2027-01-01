import Reference.Interactions.SharePulse
import Reference.RowOperations.RowRecursionPathRead
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Interactions.LedgerChosen
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.RowOperations.RowsRealize
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.TensorPowers.ControlledTransform
import Reference.Interactions.LayoutReady
import Reference.Interactions.PriceChecked
import Reference.Synthesis.UniformSynthesis
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Interactions.LedgerNarrow
import Reference.Interactions.SharedLayers
import Reference.QueryCircuits.QueryKeyCost
import Reference.CircuitPrimitives.CFourBlocks
import Reference.CircuitPrimitives.CapacityInput
import Reference.Uniformity.LetterEncoding
import Reference.Hecke.InitialState
import Reference.RepresentationTheory.YoungClassification

-- Interaction Layer Share Narrow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A width-promised two-zone interaction at all lengths. Each branch has
its own signed time. The bound is on Schur width alone, so capacity may
exceed D. Spectator bits and the length-zero coefficient are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open QueryNarrow (Both Supported original)
open QuerySegmentsRotation (source)
open QuerySegmentsBank (Bank)
open InteractionLayerEvolve (Chart)
open InteractionLayerPrice (Paid peak)
open ElementaryFixed (quant W)
variable {M d w D p G R : ℕ} {X : Type} {x : FullFamily M d X}
  {lib : Library} {δ : ℝ}

def narrow (w : ℕ) (x : FullFamily M d X) := ∀ k i, Both w (x k i)

theorem valid (hd : 1 ≤ d) (hw : w ≤ D) (hx : narrow w x)
    (z : X × Positive M) (t : W p) (b : Bool) :
    fits D (left (masked t b z.2.val)) (joined hd x z) ∧
    fits D (right (masked t b z.2.val)) (joined hd x z) := by sorry

def vary (D : ℕ) (s : Clock M → ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k => across D (s k.val) x k

theorem narrow_plan (hd : 1 ≤ d) (hm : 0 < M) (hw : w ≤ D)
    (p : ℕ) (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (hx : narrow w x) :
    InteractionLayerPrice.Plan p M d D (timeCost M d p)
      (stacked hd x) (stacked hd (vary D s x)) := by sorry

def ordinary (M d p G : ℕ) :=
  gateCost M (timeCost M d p) + gateCost M (timeCost M d p) + capBill M*G

theorem vary_paid (hb : Bank lib p M d D G R δ) (hw : w ≤ D)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) (hx : narrow w x)
    (a : X → ℂ) (hn : ∀ i, ‖collect a (stacked hb.letters x) i‖ ≤ 1) :
    Paid lib (collect a (stacked hb.letters x)) (collect a (stacked hb.letters (vary D s x)))
      (ordinary M d p G) (capBill M*G) (peak M D G) (accuracy p M d D δ) := by sorry

theorem supported_pulse (hb : Bank lib p M d D G R δ) (hw : w ≤ D)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1)
    (hx : ∀ k i, Supported w (x k i))
    (a : X → ℂ) (hn : ∀ i, ‖collect a (stacked hb.letters x) i‖ ≤ 1) :
    Close (collect a (stacked hb.letters x)) (collect a (stacked hb.letters (vary D s x)))
      (ordinary M d p G + capBill M*G*R) (accuracy p M d D δ) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Link Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Loading and erasing a pair of timing words has linear cost in the
size of the classical table. The word width contributes separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open BitCircuit
open QueryPulseThreshold (base digits threshold)
open QueryCapacityPack (Seq)
open ElementaryFixed (W)
variable {M d p L t n r a : ℕ} {A : ℝ}

theorem pair_width (hL : 4 ≤ L) (ht : 2 ≤ t) (hp : p ≤ L^t) :
    width (Fin 1 → Bool → W p) ≤ 5*L^t := by sorry

theorem tagged_width (hL : 4 ≤ L) (ht : 2 ≤ t) (hp : p ≤ L^t)
    (hn : n ≤ L^t) (hM : 0 < M) : tagBits n p 1 ≤ M*L^(t+2) := by sorry

theorem current_price (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : n ≤ L^t) (ha : a ≤ M*L^t) :
    currentFee M d a n p ≤ M * L^(2*t+7) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual key, bucket, clock, and inverse circuits on the cut.
Only geometric and sector hypotheses are needed at this interface. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QueryCutLevelRows (Cuts)
open PrefixCoordinates (Sites)
open InteractionLayerWire (enc raw mid target)
open InteractionLayerRoute (forwardFee)
open InteractionLayerUnpack (fee)

variable {J X : Type} {M d w D n p : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {τ : J → Bits n}

def cost (p n b : ℕ) (rs : QueryKey.Layer (Sites M) d) :=
  cutFee p M d n b (sizes rs) (forwardFee p M d (depth rs) (sizes rs)) (fee M d (sizes rs))

theorem write (hr : Cuts rs) (t : J → ℝ) (hc : Clocked τ p t) :
    From (plain d (source M) τ)
      (packed p (source M) rs (depth rs) (sizes rs) τ (signed t))
      (forwardFee p M d (depth rs) (sizes rs)) := by sorry

theorem read (p : ℕ) (τ : J → Bits n) (hr : Cuts rs) (hd : 0 < d) (t : J → ℝ) :
    From (packed p (source M) rs (depth rs) (sizes rs) τ (signed t))
      (plain d (source M) τ) (fee M d (sizes rs)) := by sorry

variable [Fintype J] (b : ℕ) (hτ : Function.Injective τ)
  (hr : Cuts rs) (hd : 0 < d) (hw : w ≤ D) (t : J → ℝ)
  (ht : ∀ j, |t j| ≤ 1) (hc : Clocked τ p t)
  (u : X → J → QueryFlow.Sector (sector (source M) rs w)) (l : Fin 3)

include hr hd hw ht hc
theorem middle_layout :
    QuerySegmentsBank.Layout p M d D b
      (middleFee p M d n b (sizes rs) (forwardFee p M d (depth rs) (sizes rs)) (fee M d (sizes rs)))
      (enc d hτ (raw rs l (input rs u))) (enc d hτ (mid rs D t l (input rs u))) := by sorry

theorem cut_layout :
    QuerySegmentsBank.Layout p M d D b (cost p n b rs)
      (enc d hτ (input rs u)) (enc d hτ (target rs D t l (input rs u))) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Convert QFT
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete fixed-length Fourier circuit in the image-list interface
of the comparison theorem. It acts on all amplitudes with a common phase. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.SmallConvert
open Model Krovi SchurSlice
variable {n : ℕ} {ε : ℝ}

theorem sixth (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    0 ≤ Real.log (n/(ε/6)) ∧ Real.log (n/(ε/6)) ≤ 2 * Real.log (n/ε) := by sorry

theorem scaled (s : ℕ) (hn : 2 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/10) :
    Real.log (n/(ε/6))^s ≤ 2^s * Real.log (n/ε)^(s+3) := by sorry

theorem fixed :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℕ, ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1/10 →
      ∃ a, ∃ c : Circuit (W n+a), Fourier n a c (ε/6) ∧
        (c.length:ℝ) ≤ C*(n:ℝ)^2*Real.sqrt n * Real.log (n/ε)^s := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Uniform Addresses
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The complete binary machine for all layer addresses

A single binary natural encodes (n−2,D), where the requested dyadic error
is 2⁻ᴰ. The original input registers are in decreasing order of digit size.
The transition k → k+1 starts after exactly the registers for n down to k+2.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)

def degree (q : ℕ) := q.unpair.1 + 2
def work (q : ℕ) := allot (degree q) q.unpair.2
def timeBits (q : ℕ) := precision (degree q) q.unpair.2
def count (q : ℕ) := q.unpair.1 + 1
def level (q j : ℕ) := min (j+1) (count q)
def prewidth (n h : ℕ) := SmallDigits.size n - SmallDigits.size h
def offset (q j : ℕ) := prewidth (degree q) (level q j+1)

theorem degree_ge (q : ℕ) : 2 ≤ degree q := by sorry

theorem level_pos (q j : ℕ) : 0 < level q j := by sorry

theorem level_lt (q j : ℕ) : level q j+1 ≤ degree q := by sorry

theorem level_eq {q j : ℕ} (h : j < count q) : level q j = j+1 := by sorry

theorem degree_fast : Fast degree := by sorry

theorem count_fast : Fast count := by sorry

theorem fast_two {f : ℕ → ℕ → ℕ} {u v : ℕ → ℕ}
    (hf : Fast (fun x : ℕ × ℕ => f x.1 x.2)) (hu : Fast u) (hv : Fast v) :
    Fast (fun x : ℕ => f (u x) (v x)) := by sorry

theorem work_fast : Fast work := by sorry

theorem timeBits_fast : Fast timeBits := by sorry

theorem min_fast : Fast (fun x : ℕ × ℕ => min x.1 x.2) := by sorry

theorem prewidth_fast : Fast (fun x : ℕ × ℕ => prewidth x.1 x.2) := by sorry

theorem make_offset {u v : ℕ × ℕ → ℕ} (h : Fast u) (g : Fast v) :
    Fast (fun x => prewidth (u x) (v x+1)) := by sorry

theorem level_base_fast {f : ℕ → ℕ} (h : Fast f) :
    Fast (fun x : ℕ × ℕ => min (x.2+1) (f x.1)) := by sorry

theorem level_pair_fast : Fast (fun x : ℕ × ℕ => level x.1 x.2) := by sorry

theorem level_fast : Fast (fun z : ℕ => level z.unpair.1 z.unpair.2) := by sorry

theorem offset_pair_fast : Fast (fun x : ℕ × ℕ => offset x.1 x.2) := by sorry

theorem offset_fast : Fast (fun z : ℕ => offset z.unpair.1 z.unpair.2) := by sorry

theorem prewidth_step {h n : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    prewidth (n+1) h = registers n + prewidth n h := by sorry

theorem space_prefix {h n : ℕ} (p : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) :
    prewidth n h + SmallDigits.space p p h ≤ SmallDigits.space p p n := by sorry

theorem fits_level {k n : ℕ} (D : ℕ) (hk : 0 < k) (hn : k+1 ≤ n) :
    let p := precision n D
    prewidth n (k+1) + SmallGrowth.spaceLayer k p p ≤ allot n D := by sorry

theorem fits_wires {k n : ℕ} (D : ℕ) (hk : 0 < k) (hn : k+1 ≤ n) :
    prewidth n (k+1) + wires k ≤ allot n D := by sorry

theorem fits_offset (q j : ℕ) : offset q j + wires (level q j) ≤ work q := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct cost of the assembled halving. The sum over basis changes is
taken with multiplicities over the same list as the tensor ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width changes rows)
open InitSchedule (size)
open InitCapacity (factor)
variable {L M r v J b : ℕ} {A B : ℝ}

theorem loop_sum (L M r v J : ℕ) (G : Call → ℝ) :
    ((loop L M r v J).map G).sum =
      ∑ i ∈ Finset.range J, (top L M r v G i + bottom L M r v G i) := by sorry

def overhead (L M : ℕ) (A B K C : ℝ) (e c : ℕ) :=
  3*10^53*M*(factor A B * L)^20 + 22*|K| *M*(L:ℝ)^e +
    22*|C| *M*(L:ℝ)^c + 4035000000*(2*|B|+3)^3*M*(L:ℝ)^3

theorem ordinary (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A B * L) (he : size (base L r) J + M ≤ 2^b)
    (G : Call → ℝ) (g g' K C : ℝ) (e c : ℕ) :
    cost L M r v J b A B G g g' K C e c ≤
      22*((calls L M r v J).map (fun z => |G z|)).sum + 66*(g+g') + overhead L M A B K C e c := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two actual subspace implementations needed by the halving loop.
The underlying gate lists are retained when specializing and reversing
the implementations on a superposition of all lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.RowHalvingScale
open Model NandCompiler RectShift QueryPhysical RowHalving
open CutWidthProjection (Inputs)
open AppendInsert (Source restrict)
open AppendPort (lower label column)
open HalfPhysical (state)
open InitLaunch (Domain)
open RectRegisters (A)
variable {M r d h v : ℕ} {g δ t : ℝ} {lib : Library} {l : List ℕ}

def Shift (lib : Library) (M d v : ℕ) (hd : 1 ≤ d) (t g δ : ℝ) (l : List ℕ) : Prop :=
  TracedMove lib (fun q : Inputs M d v => RectEncoder.output hd (label q)) (column hd t) g δ l

def Extend (lib : Library) (M r d h w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h)) (g δ : ℝ) (l : List ℕ) : Prop :=
  TracedMove lib (fun q : Source M r d h w =>
    front (lower r d h q) (RectEncoder.output hu (label (restrict r d h q))))
    (fun q => RectEncoder.output hs (label q)) g δ l

theorem transform (hd : 2 ≤ d) (hr : r ≤ d)
    (hc : Shift lib M d v (by omega) t g δ l) :
    Trace lib (fun x : Domain M r v => state hd hr 1 x) (state hd hr t) g δ l := by sorry

theorem readout (hd : 2 ≤ r+d) (hs : 2 ≤ r+(d+h))
    (he : Extend lib M r d h v (by omega) (by omega) g δ l) :
    Trace lib (fun x : Domain M (r+d) v => state hs (by omega) 1 x)
      (permutation hd) (g + prefixPrice M (r+d)) δ l.reverse := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Next Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete cuts of the prescribed site tree. The order of the two
children matters. Every pair of live children occurs for each active
alphabet interval at the corresponding depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerNext.BandTree
open Finset TwistTree QueryCutLevel
open QuerySegmentsAncestry (Path Timed)
open QuerySegmentsLayer (Full)
open QuerySegmentsRows (cut)
open InteractionLayerLedger.Comb (tree Run Turn Band)
open InteractionLayerShare (FullFamily stacked)

section
variable {S : Type} [DecidableEq S] {s : Site S} {m i d : ℕ} {xs : Row S d}
  {A B : Finset S}

/-- Ordered children of a common parent at exactly the specified depth. -/
def Sibling : Site S → ℕ → Finset S → Finset S → Prop
  | .empty, _, _, _ | .leaf _, _, _, _ => False
  | .node l r, 0, A, B => A = l.support ∧ B = r.support
  | .node l r, n+1, A, B => Sibling l n A B ∨ Sibling r n A B

theorem Sibling.ancestry (h : Sibling s i A B) :
    QuerySegmentsAncestry.At s i A ∧ QuerySegmentsAncestry.At s i B := by sorry

structure Complete (s : Site S) (m i : ℕ) (xs : Row S d) : Prop where
  level : Level (i%m) xs
  pairs : ∀ z ∈ xs, Sibling s (i/m) z.1.A z.1.B
  cover : ∀ {A B}, Sibling s (i/m) A B → A.Nonempty → B.Nonempty →
    ∀ j : Fin d, 2 ≤ (QueryKey.interval (i%m) j).card →
      ∃ z ∈ xs, z.1.A = A ∧ z.1.B = B ∧ j ∈ z.1.I

theorem Complete.timed (h : Complete s m i xs) : Timed s m i xs := by sorry

/-- The two child sets and the active alphabet cell determine membership
without reference to an independently supplied list of masks. -/
theorem Complete.cell (h : Complete s m i xs) (hA : A.Nonempty) (hB : B.Nonempty)
    (j : Fin d) :
    (∃ z ∈ xs, z.1.A = A ∧ z.1.B = B ∧ j ∈ z.1.I) ↔
      Sibling s (i/m) A B ∧ 2 ≤ (QueryKey.interval (i%m) j).card := by sorry

end

open scoped Classical
variable {M d D k w m : ℕ} {X : Type}

/-- A cut records the actual depth and full sibling coverage. -/
def Cut (D w m i : ℕ) (j : Fin 3) (x y : X → Full k d) :=
  ∃ xs, QueryCutLevelRows.Cuts xs ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    Complete (tree k) (Nat.clog 2 d) i xs ∧ Run w m (cut D xs) j x y

def Slot (D w m : ℕ) (b : Band M d) (x y : X → Full k d) :=
  x = y ∨ Nat.clog 2 k = b.1.val ∧
  match b.2 with
  | .inl (side,e,j) => Turn D w m side e.val j.val x y
  | .inr (i,j) => Cut D w m i.val j x y

def Bus (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ b : Band M d, ∀ x y : FullFamily M d X, (∀ k, Slot D w m b (x k) (y k)) →
    InteractionLayerPrice.Plan p M d D g (stacked hd x) (stacked hd y)

theorem Cut.forget {i : ℕ} {j : Fin 3} {x y : X → Full k d}
    (h : Cut D w m i j x y) : InteractionLayerLedger.Comb.Cut D w m i j x y := by sorry

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Width Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Load signed clock and both scan keys on the actual pair of padded
words, preserving coherence between different word lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open RoutingCircuit BitCircuit PrefixCoordinates QueryPhysical
open InteractionLayerShare (Clock fetch fetchFee FullFamily Positive stacked fullBox)
open InteractionLayerLength (Block port)
open ElementaryFixed (W quant)
open NandCompiler (ket)
open AlphabetMask (Pair)
variable {M n p d : ℕ} {X : Type} (e : Fin (2*M) ≃ Sites M)
  (t : ℕ) (b : Bool) (i : Fin (n+1))
  (enabled : Clock M → Bool) (s : Clock M → ℝ)

abbrev size (M n : ℕ) := width (Fin (2^n+2*M))
abbrev Header (p M n : ℕ) := W p × QueryScan.Input (2*M) (size M n)

def header (p : ℕ) (k : Clock M) : Header p M n :=
  (quant p (s k), readKeys e t b i (enabled k) k)

def headerCost (p M n : ℕ) :=
  (0 + fetchFee M (width (W p × Bool))) + (0 + keyFee M (2*M) (size M n))

theorem header_from (p : ℕ) :
    From (fun k : Clock M => k) (header e t b i enabled s p) (headerCost p M n) := by sorry

abbrev Port (M d : ℕ) := (Clock M × Tableaux.Word M d) × (Clock M × Tableaux.Word M d)

def loadFee (p M n d : ℕ) :=
  192*((0+(0+headerCost p M n))+0)+3*(width (Port M d)+width (Port M d × Header p M n))

def loaded (p : ℕ) (hd : 1 ≤ d) (r : Block M d) :=
  (port hd r.1 r.2,header e t b i enabled s p r.1)

theorem load (p : ℕ) (hd : 1 ≤ d) :
    Reach (fun r : Block M d => ket (code (port hd r.1 r.2)))
      (fun r => ket (code (loaded e t b i enabled s p hd r))) (loadFee p M n d) := by sorry

def prepared (p : ℕ) (hd : 1 ≤ d) (v : FullFamily M d X) (z : X × Positive M) :=
  ∑ u : Pair z.2.val.val d, v z.2 z.1 ((β z.2.val.val d).symm u) •
    ket (code (loaded e t b i enabled s p hd ⟨z.2.val,u⟩))

theorem prepare (p : ℕ) (hd : 1 ≤ d) (v : FullFamily M d X) :
    Reach (stacked hd v) (prepared e t b i enabled s p hd v) (loadFee p M n d) := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Interaction Layer Panel Min
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The first physical wire of every live dyadic parent is independent
of the truncation of its last cell. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset TwistTree
open InteractionLayerShare (Clock grow addSites ordering)
open PrefixCoordinates (Sites)
open QueryKey (index)
variable {M e i : ℕ} {b : Bool} {m : Clock M} {s t : Site (Sites m.val)}

theorem index_val {U : Finset (Sites M)} {j : ℕ}
    (h : ∃ x ∈ U, ((ordering M).symm x).val = j)
    (hc : ∀ x ∈ U, j ≤ ((ordering M).symm x).val) :
    (index (ordering M) U).val = j := by sorry

def offset (M : ℕ) (b : Bool) (i : ℕ) := if b then M+i else i

theorem first_cell (h : Cell b e i s) (hi : i*2^e < m.val) :
    ∃ x ∈ addSites m s.support, ((ordering M).symm x).val = offset M b (i*2^e) := by sorry

theorem before_cell (h : Cell b e i s) {x : Sites M} (hx : x ∈ addSites m s.support) :
    offset M b (i*2^e) ≤ ((ordering M).symm x).val := by sorry

theorem pair_min (hs : Cell b e (2*i) s) (ht : Cell b e (2*i+1) t)
    (hi : (2*i+1)*2^e < m.val) :
    (index (ordering M) (addSites m (s.support ∪ t.support))).val =
      offset M b (2*i*2^e) := by sorry

theorem has_tone (hs : Cell b e i s) (hi : i*2^e < m.val) :
    decide (∃ x ∈ s.support, x.1 = true) = b := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Share Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact signed clock and masks of a dyadic turn. Idle branches
are implemented by a genuinely empty list of rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full Layer)
open QueryCapacity (Row zone requests)
open QueryPhysical (Schedule)
open PrefixCoordinates (Sites)
open InteractionLayerLedger.Comb (Turn turnAt Dyadic)
open InteractionLayerAddress (left right)
open InteractionLayerRoute (total)
open Model (Bits)
open ElementaryFixed (val W)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M k d w D m n e j : ℕ} {b : Bool} {X : Type}

def still (k d : ℕ) : Rotation k d where
  q := 0
  side := false
  P := Fin.elim0
  Q := Fin.elim0
  t := 0
  ht := by simp
  pulse := ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  zone := fun i => Fin.elim0 i

def active (D d : ℕ) (z : Row (Sites k)) (hl : z.n ≤ 2^Nat.clog 2 k)
    (hz : z.Valid (zone k z.b)) (i : Fin (Nat.clog 2 k+1)) (t : W m)
    (ht : |val t| ≤ 1) : Rotation k d :=
  let hr := InteractionLayerAddress.realize (source k) Prod.fst ((D:ℝ):ℂ)⁻¹ d hl hz.1 hz.2.1 hz.2.2 i
  ⟨_,z.b,left hl z.A z.B i,right hl z.A z.B i,-val t,by rw [abs_neg]; exact ht,hr.1,hr.2.1⟩

def Match (D m n : ℕ) (b : Bool) (e j : ℕ) (r : Rotation k d) :=
  r = still k d ∨ Nat.clog 2 k = n ∧
    ∃ (z : Row (Sites k)) (hl : z.n ≤ 2^Nat.clog 2 k) (hz : z.Valid (zone k z.b))
      (i : Fin (Nat.clog 2 k+1)) (t : W m) (ht : |val t| ≤ 1),
      z.b = b ∧ Dyadic z e ∧ i.val = j ∧ r = active D d z hl hz i t ht

theorem extract {x y : X → Full k d}
    (hx : x = y ∨ Nat.clog 2 k = n ∧ Turn D w m b e j x y) :
    ∃ r : Rotation k d, Match D m n b e j r ∧
      (∀ i, Eligible w k d r.q r.side (x i)) ∧
      ∀ i, y i = total r.P r.Q d D r.t (x i) := by sorry

theorem turn_bank {a : ℕ} (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    {x y : FullFamily M d X} (tag : X × Positive M → Bits a)
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j (x k) (y k)) :
    ∃ r : Roster M d, (∀ k, Match D m n b e j (r k)) ∧
      Schedule p D (requests M {d}) (rotFrame p hd r tag x) (rotFrame p hd r tag y) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Common Phase Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute the arm bits once on the length register, apply all
controlled alphabet phases and undo the arm computation. The input
letters occupy the two original padded words throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerCommonPhase
open RoutingCircuit BitCircuit
open NandCompiler (ket)
open QueryKey (Reg bits registers registers_cost half_cost stageFee tableFee)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open InteractionLayerWire (flagAt phaseRate phaseFee phase_bit product phase_apply field site)
open InteractionLayerLength (port)
open InteractionLayerShare (Positive FullFamily stacked fullBox widened ordering combined order_bits
  combine_lane grow)
open AlphabetMask (Pair)
open PrefixCoordinates (Sites β)
open Transport (cis)
open ModeDecomposition (rotation)
open RectRegisters (A)
variable {M d n R : ℕ} {X : Type}

/-- One extra input wire selects the arm. Its source can depend on the
actual length even when the alphabet bisection depth is shared. -/
theorem select_cost (hn : n ≤ Nat.clog 2 d) :
    HasCost (fun a : Bool × Fin d => flagAt a.1 (bits d) (registers n a.2)) (phaseRate d) := by sorry

abbrev Input (M d : ℕ) := Σ k : Positive M, Pair k.val.val d
abbrev Arms (M : ℕ) := Positive M → Fin (2*M) → Bool

def prepare (M d R : ℕ) :=
  192*(R+0)+3*((A M d+A M d)+(A M d+A M d+2*M))

def fee (M d R : ℕ) := prepare M d R + phaseFee M d + prepare M d R

def base (hd : 1 ≤ d) (u : Input M d) := port hd u.1.val u.2
def wired (hd : 1 ≤ d) (a : Arms M) (u : Input M d) := (base hd u,a u.1)

theorem attach (hd : 1 ≤ d) {a : Arms M}
    (hs : From (fun k : Positive M => k.val) a R) :
    Reach (fun u : Input M d => ket (code (base hd u))) (fun u => ket (code (wired hd a u)))
      (prepare M d R) := by sorry

def test (hd : 1 ≤ d) (a : Arms M) (n : ℕ) (s : Sites M) (u : Input M d) :=
  flagAt (a u.1 ((ordering M).symm s)) (bits d) (registers n (widened hd u.1.val u.2 s))

theorem test_cost (hd : 1 ≤ d) (a : Arms M) (hn : n ≤ Nat.clog 2 d) (s : Sites M) :
    From (wired hd a) (test hd a n s) (phaseRate d) := by sorry

def factor (hd : 1 ≤ d) (a : Arms M) (n : ℕ) (θ : ℝ) (s : Sites M) (u : Input M d) : ℂ :=
  if test hd a n s u then cis (if s.1 then -θ else θ) else 1

theorem sweep (hd : 1 ≤ d) (a : Arms M) (hn : n ≤ Nat.clog 2 d) (θ : ℝ) :
    Reach (fun u : Input M d => ket (code (wired hd a u)))
      (fun u => (∏ s, factor hd a n θ s u) • ket (code (wired hd a u))) (phaseFee M d) := by sorry

theorem weight {i j s : ℕ} {v : X → Model.Space i} {w : X → Model.Space j}
    (h : Reach v w s) (f : X → ℂ) :
    Reach (fun x => f x • v x) (fun x => f x • w x) s := by sorry

theorem basis (hd : 1 ≤ d) {a : Arms M}
    (hs : From (fun k : Positive M => k.val) a R)
    (hn : n ≤ Nat.clog 2 d) (θ : ℝ) :
    Reach (fun u : Input M d => ket (code (base hd u)))
      (fun u => (∏ s, factor hd a n θ s u) • ket (code (base hd u))) (fee M d R) := by sorry

abbrev Rows (M d : ℕ) := ∀ k : Positive M, QueryKey.Layer (Sites k.val.val) d

def Exact (rs : Rows M d) (a : Arms M) : Prop :=
  (∀ k s, a k ((ordering M).symm (grow k.val s)) = QueryKey.side (rs k) s) ∧
  ∀ k s, s ∉ Set.range (grow k.val) → a k ((ordering M).symm s) = false

theorem widened_at (hd : 1 ≤ d) (k : Positive M) (u : Pair k.val.val d)
    (s : Sites k.val.val) :
    widened hd k.val u (grow k.val s) = (β k.val.val d).symm u s := by sorry

theorem factors (hd : 1 ≤ d) {rs : Rows M d} {a : Arms M} (ha : Exact rs a)
    (n : ℕ) (θ : ℝ) (k : Positive M) (u : Pair k.val.val d) :
    ∏ s, site (rs k) n θ s ((β k.val.val d).symm u) =
      ∏ s, factor hd a n θ s ⟨k,u⟩ := by sorry

theorem on_words (hd : 1 ≤ d) {rs : Rows M d} (hr : ∀ k, Cuts (rs k))
    (hn : n ≤ Nat.clog 2 d) (hl : ∀ k, Level n (rs k))
    {a : Arms M} (hs : From (fun k : Positive M => k.val) a R) (ha : Exact rs a)
    (θ : ℝ) (x : FullFamily M d X) :
    Reach (stacked hd x) (stacked hd (fun k i => rotation (field (rs k)) θ (x k i)))
      (fee M d R) := by sorry

end FourierSchur.InteractionLayerCommonPhase

end
end

-- Interaction Layer Share Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared two-zone pulse on the actual normalized column input of
the rectangular encoder, with both replicated length registers restored.
The time may differ at every length and no bound M ≤ D is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical InteractionLayerLength
open QuerySegmentsBank (Bank)
open InteractionLayerLedger (data data_starts)
open InteractionLayerPrice (Paid peak)
open PrefixCoordinates (β)
variable {M d w D p G R : ℕ} {lib : Library} {δ : ℝ}

def pulseAmp (D : ℕ) (s : Clock M → ℝ) (x : UnitInput M d w) : Amps M d :=
  fun k => if h : 0 < k.val then
    (fun u => vary D s data ⟨k,h⟩ x ((β k.val d).symm u)) else initial x k

theorem pulse_zero (s : Clock M → ℝ) (x : UnitInput M d w) :
    vacuumAmp (pulseAmp D s x) = weight x := by sorry

theorem unpack_pulse (hd : 1 ≤ d) (s : Clock M → ℝ) :
    stacked hd (vary D s (data (M:=M) (w:=w))) = live hd (pulseAmp D s) := by sorry

theorem data_narrow (M d w : ℕ) : narrow w (data (M:=M) (d:=d) (w:=w)) := by sorry

theorem basis_pulse (hd : 2 ≤ d) (hb : Bank lib p M d D G R δ) (hw : w ≤ D)
    (s : Clock M → ℝ) (hs : ∀ k, |s k| ≤ 1) :
    Paid lib (basis (M:=M) (w:=w) hb.letters 1)
      (fun i => load hb.letters (pulseAmp D s i))
      (charge M d G (gateCost M (timeCost M d p)+gateCost M (timeCost M d p)) (capBill M))
      (capBill M*G) (peak M D G) (accuracy p M d D δ) := by sorry

open BitCircuit (width width_function)
open ElementaryFixed (W)

theorem time_bound (hm : 0 < M) :
    gateCost M (timeCost M d p) ≤ M * (250000*(1+p+Nat.clog 2 (M+1)+Nat.clog 2 d)) := by sorry

theorem time_poly {L t : ℕ} (hm : 0 < M) (hL : 4 ≤ L) (hp : p ≤ L^t)
    (ha : Nat.clog 2 (M+1) ≤ L^t) (hd : Nat.clog 2 d ≤ L^t) :
    gateCost M (timeCost M d p) ≤ M * L^(t+10) := by sorry

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Link Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full wiring for cuts and turns. Both types of layer use one branch
encoding and one worst-case gate allowance over the allowed depths and
sets of alphabet sizes. The finite maximum does not repeat any circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model Finset
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (Allowed cut)
open QueryCutLevelRows (Cuts)
open PrefixCoordinates (Sites)
open QueryCapacityPack (embed)
open InteractionLayerRoute (forwardFee)
open InteractionLayerUnpack (fee)
variable {J X : Type} [Fintype J] {M d w D n p k : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {τ : J → Bits n}

def bands (d : ℕ) := (Icc 1 d).powerset.filter (fun s => s.card ≤ 2)

def rate (p M d n b m : ℕ) (s : Finset ℕ) :=
  cutFee p M d n b s (forwardFee p M d m s) (fee M d s)

def bill (p M d n b : ℕ) :=
  max (InteractionLayerRoute.cost p M d n b)
    ((range (Nat.clog 2 d+1)).sup (fun m => (bands d).sup (rate p M d n b m)))

theorem cost_le (p n b : ℕ) (hr : Cuts rs) : cost p n b rs ≤ bill p M d n b := by sorry

theorem bill_le {g b : ℕ} (ht : InteractionLayerRoute.cost p M d n b ≤ g)
    (hc : ∀ m ≤ Nat.clog 2 d, ∀ s : Finset ℕ, s.card ≤ 2 →
      (∀ j ∈ s, 0 < j ∧ j ≤ d) → rate p M d n b m s ≤ g) :
    bill p M d n b ≤ g := by sorry

theorem wired_reads (b : ℕ) (hτ : Function.Injective τ) (hr : Cuts rs) (hd : 0 < d)
    (hw : w ≤ D) (y : Layer J M d w k) (hy : y.s = cut D rs) (h : Reads τ p y.z) :
    Wired (embed d (source M) hτ) X p M D b (cost p n b rs) y := by sorry

theorem wired_cut (p b l : ℕ) (hτ : Function.Injective τ) (hr : Cuts rs) (hd : 0 < d)
    (hw : w ≤ D) (y : Layer J M d w k) (hy : y.s = cut D rs)
    (hl : ∀ j, (y.z j).length ≤ l) :
    Wired (embed d (source M) (injective hτ p l y.z)) X p M D b (cost p (tagBits n p l) b rs) y := by sorry

theorem wired_allowed (b : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (y : Layer J M d w k) (hy : Allowed D y.s) (h : Reads τ p y.z) :
    Wired (embed d (source M) hτ) X p M D b (bill p M d n b) y := by sorry

theorem wired_script (p b l : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (ys : List (Layer J M d w k)) (ha : ∀ y ∈ ys, Allowed D y.s)
    (hl : ∀ y ∈ ys, ∀ j, (y.z j).length ≤ l) :
    ∀ y ∈ ys, Wired (embed d (source M) (book_injective hτ p l ys)) X p M D b
      (bill p M d (bookBits n p l ys.length) b) y := by sorry

theorem wired_single [Subsingleton J] (p b : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (y : Layer J M d w k) (hy : Allowed D y.s) :
    Wired (embed d (source M) hτ) X p M D b (bill p M d n b) y := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Capacity-m Fourier base case. Fixed-length records can be widened
and restricted by a change of binary word size. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model BitCircuit RoutingCircuit LabelConversion
open RectWire (Packet)
open Tableaux hiding width
open SchurSlice (W)
open scoped Classical
variable {n m k : ℕ}

abbrev Raw (k : ℕ) := Fin k → Fin 4 → Fin k

def frame (a : Fin (n+1)) (r : Raw a.val) : Packet n :=
  ⟨FourierCode.fields ⟨a,r⟩⟩

def symbol (a : Fin (n+1)) (r : Raw a.val) : Bits (W n) :=
  FourierCode.pack n _ (FourierCode.fields ⟨a,r⟩)

theorem frame_bits (a : Fin (n+1)) (r : Raw a.val) :
    code (frame a r) = symbol a r := by sorry

def resize (m : ℕ) (i : Fin (n+1)) : Fin (m+1) :=
  SmallRows.narrow ((toBits i).setWidth (digits m)).toFin

def cost (m : ℕ) := digits m * 2 + digits m * (4*digits m+8) + 2

theorem resize_cost (n m : ℕ) : HasCost (@resize n m) (cost m) := by sorry

theorem resize_val (i : Fin (n+1)) (j : Fin (m+1)) (h : i.val = j.val) :
    resize m i = j := by sorry

theorem constant {A X : Type} [Encoding A] (f : X → A) (a : Fin (m+1)) :
    From f (fun _ => a) (cost m) := by sorry

def route (n : ℕ) := (n*4+1)*cost n

theorem restrict (a : Fin (n+1)) :
    From (frame a) (frame (Fin.last a.val)) (route a.val) := by sorry

theorem widen (a : Fin (n+1)) :
    From (frame (Fin.last a.val)) (frame a) (route n) := by sorry

end FourierSchur.SmallCapacity

end
end

-- Small Capacity Tiny
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lengths zero and one in the image-list convention require no
gates. Their common phase matters for superpositions across lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallCapacity
open Tableaux Model NandCompiler Krovi SchurSlice
open scoped Classical
variable {k : ℕ}

theorem trivial_entry (hk : k < 2) (L : FourierLabel k) (g : Perm k) :
    fourier (YoungForm.young k) L g = 1 := by sorry

theorem trivial_code (hk : k < 2) (L : FourierLabel k) (g : Perm k) :
    (FourierCode.code k).input ⟨Fin.last k,g⟩ =
      (FourierCode.code k).output ⟨Fin.last k,L⟩ := by sorry

theorem trivial_action (hk : k < 2) (x : Perm k → ℂ) : source x = target x := by sorry

theorem trivial_circuit (hk : k < 2) {δ : ℝ} (hd : 0 ≤ δ) : Fourier k 0 [] δ := by sorry

end FourierSchur.SmallCapacity

end
end

-- Small Convert Finish
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma J.2 with a single explicitly placed Fourier block. Both
the cubic composed estimate and the quartic upper bound refer to the
same physical circuit. No hypothesis about an available QFT oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.Krovi
open Model Control GateBounds SchurSlice SchurMiddle

theorem join_bounds {A K x L : ℝ} {s t : ℕ}
    (ha : 0 < A) (hk : 0 < K) (hx : 1 ≤ x) (hl : 1 ≤ L) :
    A*x^2*Real.sqrt x*L^s + K*x*L^t ≤ (A+K)*x^3*L^(s+t) ∧
    (A+K)*x^3*L^(s+t) ≤ (A+K)*x^4*L^(s+t) := by sorry

theorem lemma_J_2 {c : ℝ} (hc : 0 < c) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∃ s t : ℕ, ∀ (n d : ℕ) (ε : ℝ),
      2 ≤ n → 2 ≤ d → (d:ℝ) ≤ (n:ℝ)^c → 0 < ε → ε ≤ 1/10 →
      let L := Real.log (n/ε)
      OneCall n d (K*n*L^t) ε ∧
      ∃ a, ∃ C : Circuit (W n+a), Fourier n a C (ε/6) ∧
        (C.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*L^s ∧
        ∃ b r, ∃ e : Layout (B n d+b) (S n d+(W n+a)) r,
        ∃ u v : Circuit (B n d+b), ((u.length+v.length:ℕ):ℝ) ≤ K*n*L^t ∧
          let D := u ++ place e (place (frame n d a) C) ++ v
          D.length = u.length+C.length+v.length ∧
          CleanImplements D (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
          Accurate n d b D ε ∧
          (D.length:ℝ) ≤ (A+K)*(n:ℝ)^3*L^(s+t) ∧
          (D.length:ℝ) ≤ (A+K)*(n:ℝ)^4*L^(s+t) := by sorry

end FourierSchur.Krovi

end
end

-- Small Uniform Blank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The full blank-register reflection and its adjoint, with no predicate oracle -/
set_option autoImplicit false
set_option maxHeartbeats 350000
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

open SmallReflectionTM (Sets wire reflect uniform_reflect reflect_length reflect_run reflect_inverse_run)
open SmallLayer (isWord)
open SmallCycleControl (bits registers)

theorem succ_fast : Fast (fun x : ℕ => x+1) := by sorry

theorem tw_fast {v : ℕ → ℕ} (hv : Fast v) : Fast (fun i => v i+(1+v i)) := by sorry

theorem testWidth_fast : Fast testWidth := by sorry

theorem readAt_fast : Fast (fun z : ℕ => (readAt z.unpair.1 z.unpair.2).val) := by sorry

theorem acc_address_fast {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun x => u x + (u x - v x)) := by sorry

theorem accAt_fast : Fast (fun z : ℕ => (accAt z.unpair.1 z.unpair.2).val) := by sorry

theorem destAt_fast : Fast (fun z : ℕ => (destAt z.unpair.1 z.unpair.2).val) := by sorry

theorem uniform_testRow :
    Uniform parameters (fun z => testWidth z.unpair.1) (indexed testRow) := by sorry

theorem begin_fast {v : ℕ → ℕ} (hv : Fast v) : Fast (fun i => v i+(v i-0)) := by sorry

theorem uniform_beginTest : Uniform parameters testWidth beginTest := by sorry

theorem testRows_length (n j : ℕ) :
    ((List.range j).flatMap (testRow n)).length = j*7 := by sorry

theorem test_length (n : ℕ) : (blankTest n).length = 1+(n+1)*7 := by sorry

theorem uniform_blankTest : Uniform parameters testWidth blankTest := by sorry

def blankPhase (b : Bool) (n : ℕ) := reflect b (blankTest n)

theorem uniform_blankPhase (b : Bool) : Uniform parameters testWidth (blankPhase b) := by sorry

theorem uniform_blankPhase_inverse (b : Bool) :
    Uniform parameters testWidth (fun n => dagger (blankPhase b n)) := by sorry

theorem blankPredicate (k : ℕ) :
    Sets (isWord (fun _ : Unit => SmallErase.blank k)) (blankTest (bits k)) := by sorry

def digitPhase (b : Bool) (k : ℕ) := blankPhase b (bits k)

theorem uniform_digitPhase (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (digitPhase b) := by sorry

theorem uniform_digitPhase_inverse (b : Bool) :
    Uniform parameters (fun k => registers k+(1+registers k)) (fun k => dagger (digitPhase b k)) := by sorry

theorem digitPhase_bounds (b : Bool) (k : ℕ) :
    (digitPhase b k).length = 2*(1+registers k*7)+1 ∧
    (blankTest (bits k)).length ≤ 192*(2*registers k+2)+1 ∧
    registers k ≤ 16*(2*registers k+2) := by sorry

theorem digitPhase_action (b : Bool) (k : ℕ) (v : Space (registers k)) :
    let z := clean (registers k) (1+registers k)
    let y := z (SmallReflection.phase (isWord (fun _ : Unit => SmallErase.blank k)) b v)
    run (digitPhase b k) (z v) = y ∧ run (dagger (digitPhase b k)) (z v) = y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform placement at the physical addresses of the QFT induction -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)

def onRow (C : ∀ k, Circuit (wires k)) (q j : ℕ) : Circuit (work q) :=
  block (offset q j) (fits_offset q j) (C (level q j))

theorem onRow_length (C : ∀ k, Circuit (wires k)) (q j : ℕ) :
    (onRow C q j).length = (C (level q j)).length := by sorry

theorem uniform_onRow {C : ∀ k, Circuit (wires k)} (hC : Uniform parameters wires C) :
    Uniform parameters (fun z => work z.unpair.1) (indexed (onRow C)) := by sorry

theorem row_count (C : ℕ → Circuit n) (l : List ℕ) (hc : ∀ i ∈ l, 0 < (C i).length) :
    l.length ≤ (l.flatMap C).length := by sorry

theorem uniform_rows {C : ∀ q, ℕ → Circuit (work q)}
    (hC : Uniform parameters (fun z => work z.unpair.1) (indexed C))
    (hc : ∀ q j, j < count q → 0 < (C q j).length) :
    Uniform parameters work (rows C count) := by sorry

theorem after_pos (hk : 0 < k) : 0 < after k := by sorry

theorem uniform_drop_row :
    Uniform parameters (fun z => work z.unpair.1) (indexed (onRow drop)) := by sorry

theorem uniform_erase_row :
    Uniform parameters (fun z => work z.unpair.1) (indexed (onRow erase)) := by sorry

theorem uniform_drop_schedule :
    Uniform parameters work (rows (onRow drop) count) := by sorry

theorem uniform_erase_schedule :
    Uniform parameters work (rows (onRow erase) count) := by sorry

theorem uniform_erase_schedule_inverse :
    Uniform parameters work (fun q => dagger (rows (onRow erase) count q)) := by sorry

theorem uniform_drop_schedule_inverse :
    Uniform parameters work (fun q => dagger (rows (onRow drop) count q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Composition at the level of the generator's actual ordered output

Each prefix circuit is compared with its restriction to the occupied suffix.
The restriction records the same length, rather than just an upper bound,
so the row machine can charge its loop counter to the output size.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)
open SmallGrowth (costLayer errorLayer spaceLayer)
open SmallDigits (space cost loss)

variable {W : ℕ}

def RowSound (n p k : ℕ) (U : Circuit N) : Prop :=
  ∃ h : prewidth n (k+1) + spaceLayer k p p ≤ N,
  ∃ c : Circuit (spaceLayer k p p), run (block _ h c) = run U ∧ c.length = U.length ∧
    c.length ≤ costLayer k p p + wires k ∧ LayerExec k c (errorLayer k p p)

def Prefix (n p t : ℕ) (U : Circuit N) : Prop :=
  ∃ h : prewidth n (t+1) + space p p (t+1) ≤ N,
  ∃ c : Circuit (space p p (t+1)), run (block _ h c) = run U ∧ c.length = U.length ∧
    c.length ≤ cost p p (t+1) ∧ FourierExec (t+1) c (loss p p (t+1))

theorem prewidth_next (hn : k+2 ≤ n) :
    prewidth n (k+1) = prewidth n (k+2) + registers (k+1) := by sorry

theorem prewidth_fits (hn : k+1 ≤ n) (hN : space p p n ≤ N) :
    prewidth n (k+1) + space p p (k+1) ≤ N := by sorry

theorem prefix_zero (hn : 1 ≤ n) (hN : space p p n ≤ N) :
    Prefix n p 0 ([] : Circuit N) := by sorry

theorem prefix_next {U V : Circuit N} (hn : k+2 ≤ n) (hN : space p p n ≤ N)
    (hU : Prefix n p k U) (hV : RowSound n p (k+1) V) :
    Prefix n p (k+1) (U ++ V) := by sorry

theorem prefix_rows {R : ℕ → Circuit N} (hn : k+1 ≤ n) (hN : space p p n ≤ N)
    (h : ∀ j, j < k → RowSound n p (j+1) (R j)) :
    Prefix n p k ((List.range k).flatMap R) := by sorry

theorem prefix_end {C : Circuit N} (h : Prefix (k+1) p k C) :
    C.length ≤ cost p p (k+1) ∧ FourierExec (k+1) C (loss p p (k+1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose one phase program before the alphabet, word length and
physical registers are chosen. Its constant is uniform over all the
changes requested in Algorithm 5.3. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open Matrix PhaseLogHecke PrefixCoordinates HeckeEncoding PhaseLogCoherent
open PhaseLogCalls PhaseLogResult
open QueryPulse TwoGroupsCoherent QuerySegmentsTargets

def Common (N : ℕ) (A : ℝ) (l : List Query) : Prop :=
  l.length ≤ N^3 ∧ Inside (-1) l ∧ (∃ u p, l = program u p (-1)) ∧
  ∀ {k d n : ℕ} [Nonempty (Fin d)] {I X : Type} [Fintype I],
    (k:ℝ) ≤ Real.exp N → (d:ℝ) ≤ Real.exp N →
    ∀ h : I → ℝ, (∀ j, h j ∈ Set.Icc (-1:ℝ) 0) →
    ∀ (P : PiLp 2 (fun _ : I => Reg k d) →ₗᵢ[ℂ] Model.Space n) (x : X → Coeff I k d),
      (∀ i, energy (x i) ≤ 1) →
      Close (fun i => pack P (fun j => op k d
        (run (family k d) (l.map (PhaseLogRetained.scale (-(h j)))))
        (QuerySegmentsTargets.data (fun _ => 0) (x i) j)))
        (fun i => pack P (QuerySegmentsTargets.data h (x i))) 0 (Real.exp (-A*N))

theorem common {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N → B ≤ N → ∃ l : List Query, Common N A l := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Compose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An exact chronological charge list for lines 5–11. The two calls
in each round are the forward top and the adjoint bottom. The physical
alphabet shrink between them uses only ordinary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowHalving (loss stepFee base_le size_next price)
open QueryPhysical (Library)
open InitSchedule (size)
open InitLaunch (Domain)
open InitDecay (parameter)
open HalfPhysical (state)
variable {M v r d B j b J : ℕ} {A C L g g' : ℝ} {lib : Library} {a u : List ℕ}

theorem one_step (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (high : Shift lib M (2*j) v (by omega) (parameter B j L) g (loss A L) a)
    (low : Shift lib M j v (by omega) (parameter B j L) g' (loss A L) u) :
    Trace lib (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
      (state hj (by omega) 1) (stepFee M b g g') (loss A L + loss A L + loss A L) (a ++ u.reverse) := by sorry

def history (U V : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => (U j ++ (V j).reverse) ++ history U V j

def Receipts (lib : Library) (U V : ℕ → List ℕ) (M v B d : ℕ) (A L : ℝ) (G H : ℕ → ℝ) (J : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ i < J,
    Shift lib M (2 * size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (G i) (loss A L) (U i) ∧
    Shift lib M (size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (H i) (loss A L) (V i)

theorem cast_alphabet {d' n : ℕ} {hd : 2 ≤ d} {hd' : 2 ≤ d'} {hr : r ≤ d} {hr' : r ≤ d'}
    {y : Domain M r v → Model.Space n} {g δ : ℝ} (he : d = d') :
    Trace lib (state hd' hr' 1) y g δ a → Trace lib (state hd hr 1) y g δ a := by sorry

theorem halving_loop (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ d) (hw : size d J + M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (G H : ℕ → ℝ) (U V : ℕ → List ℕ) (calls : Receipts lib U V M v B d A L G H J hd) :
    Trace lib (fun x : Domain M r v =>
        state (hd.trans (base_le d J)) (by have := base_le d J; omega) 1 x)
      (state hd (by omega) 1) (price M b G H J)
      (J * (loss A L + loss A L + loss A L)) (history U V J) := by sorry

end FourierSchur.RowHalvingScale

end
end

-- Interaction Layer Next Band Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate the entire row as a finite list from the tree and the two
depths. The pulse disjointness proof rules out repetitions, hence any
complete realized row is a permutation of the generated row. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace FourierSchur.InteractionLayerNext.BandTree
open Finset TwistTree QueryCutLevel QueryKey
open QueryCapacity (Rect)
open QuerySegmentsStatic (Regular item)
variable {S : Type} [DecidableEq S] {d m i n : ℕ} {s : Site S} {xs : Row S d}
  {A B : Finset S}

def siblings : Site S → ℕ → List (Finset S × Finset S)
  | .empty, _ | .leaf _, _ => []
  | .node l r, 0 => [(l.support,r.support)]
  | .node l r, n+1 => siblings r n ++ siblings l n

theorem siblings_iff : (A,B) ∈ siblings s n ↔ Sibling s n A B := by sorry

@[instance_reducible] def rectDec : DecidableEq (Rect S (Fin d)) := fun x y =>
  if h : x.A = y.A ∧ x.B = y.B ∧ x.I = y.I then
    isTrue (by cases x; cases y; simp only at h; rw [h.1,h.2.1,h.2.2])
  else isFalse (by intro h'; subst y; exact h ⟨rfl,rfl,rfl⟩)

attribute [local instance] rectDec

def children (l : ℕ) (I : Finset (Fin d)) :=
  I.filter (fun j => (window l j).1 + I.card / 2 ≤ j.val)

def makeCell (l : ℕ) (g : Finset S × Finset S) (j : Fin d) : Entry S d :=
  (⟨g.1,g.2,interval l j⟩,children l (interval l j))

def cells (s : Site S) (d n l : ℕ) : Row S d :=
  ((siblings s n).flatMap fun g =>
    ((List.finRange d).filter (fun j =>
      decide (g.1.Nonempty ∧ g.2.Nonempty ∧ 2 ≤ (interval l j).card))).map
      (makeCell l g)).dedup

theorem realized {z : Entry S d} (h : Complete s m i xs) (hz : z ∈ xs)
    {j : Fin d} (hj : j ∈ z.1.I) :
    makeCell (i%m) (z.1.A,z.1.B) j = z := by sorry

theorem Complete.cells_perm {o : S → Bool} (h : Complete s m i xs) (hr : Regular o xs) :
    xs.Perm (cells s d (i/m) (i%m)) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

end

-- Interaction Layer Next Band Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Construct the stronger rows directly by zipping the two descendants
after the current node's alphabet traversal. If either child is empty
there are no paired sites to enumerate at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.InteractionLayerNext.BandTree
open Finset TwistTree TwistSites HilbertConnection MixedConnection QueryCutLevel
open QueryCapacity (agenda plan)
open QueryCut (Fixed Arms)
open TwoGroupsSibling (Ordered)
open QuerySegmentsAncestry (attach)

variable {S : Type} [DecidableEq S] {d m i : ℕ} {l r : Site S} {xs ys : Row S d}

theorem root (hi : i < m) (h : Local l.support r.support univ i xs)
    (hf : ∀ z ∈ xs, Fixed l.support r.support z.1) :
    Complete (.node l r) m i xs := by sorry

theorem zip (hx : Complete r m i xs) (hy : Complete l m i ys)
    (t : ℕ) (ha : t%m = i%m) (hb : t/m = i/m + 1) :
    Complete (.node l r) m t (xs ++ ys) := by sorry

theorem schedule_complete [Fintype S] [Nonempty (Fin d)]
    (b : S → Bool) (t : TwistTree.Tree (univ : Finset (Fin d)))
    (ho : Ordered t) (hbal : TwistTree.Balanced t) {s : Site S} (hs : s.Valid)
    (hArms : Arms b s) (n : ℕ) (hn : height s ≤ n) :
    Track (Complete s (depth t)) (fun _ => True) b s.support univ 0 (plan t n)
      (fun h => eval b h t s) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (tree template rotations)
open QuerySegmentsAncestry
open Finset PrefixCoordinates TwistTree QueryCutLevel
open QueryCapacity (Rect Wire plan plan_length zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_complete (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (QueryCutLevel.Row (Sites k) d)),
      rs = rotations k ∧ rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧ Later rows ∧
      (∀ xs ∈ rows, ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, Complete (tree k) (Nat.clog 2 d) i xs) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by sorry

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Panel Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A complete band has a unique real pair of siblings at every live
site. A padded site, a missing child, or the absence of a wide alphabet
cell gives the identical inactive instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset
open PrefixCoordinates (Sites)
open QueryKey (Layer Static interval)
open QueryCutLevelRows (Cuts)
open InteractionLayerRoute (panel Instruction)
open InteractionLayerLink (liftList liftItem lift_sites lift_regular lift_static)
open InteractionLayerNext.BandTree (Complete Sibling)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerShare (Clock grow ordering addSites)
open InteractionLayerEvolve (signAt signBit signAt_eq)
variable {M d m i : ℕ} {k : Clock M} {rs : Layer (Sites k.val) d}
  {a : Sites M} {A B C D : Finset (Sites k.val)}

def read (k : Clock M) (rs : Layer (Sites k.val) d) (a : Sites M) :=
  panel (ordering M) Prod.fst (liftList k rs) ((ordering M).symm a)

def idle (M : ℕ) : Instruction (2*M) := (Fin.last (2*M),false,false,false)

def shade (A : Finset (Sites M)) := decide (∃ x ∈ A, x.1 = true)

def value (k : Clock M) (a : Sites M) (A B : Finset (Sites k.val)) : Instruction (2*M) :=
  (QueryKey.index (ordering M) (addSites k (A ∪ B)),true,decide (a ∈ addSites k B),
    shade A ^^ shade B)

def Live (k : Clock M) (m i : ℕ) (a : Sites M) (A B : Finset (Sites k.val)) :=
  Sibling (tree k.val) (i/m) A B ∧ A.Nonempty ∧ B.Nonempty ∧ a ∈ addSites k (A ∪ B)

theorem value_ne (k : Clock M) (a : Sites M) (A B : Finset (Sites k.val)) :
    value k a A B ≠ idle M := by sorry

theorem shade_add (k : Clock M) (A : Finset (Sites k.val)) :
    shade (addSites k A) = shade A := by sorry

theorem shade_sign (xs : Layer (Sites M) d) (b : Fin xs.length) :
    signBit Prod.fst xs b = (shade (xs.get b).1.A ^^ shade (xs.get b).1.B) := by sorry

theorem static_cut (hc : Cuts rs) : Static rs := by sorry

theorem observed (hc : Cuts rs) {r : QueryKey.Item (Sites k.val) d} (hr : r ∈ rs)
    (ha : a ∈ addSites k (r.1.A ∪ r.1.B)) :
    read k rs a = value k a r.1.A r.1.B := by sorry

theorem unobserved (k : Clock M) (rs : Layer (Sites k.val) d) (a : Sites M)
    (hn : ¬ ∃ y ∈ liftList k rs, a ∈ y.1.sites) :
    read k rs a = idle M := by sorry

variable (ht : Complete (tree k.val) m i rs) (hc : Cuts rs)
  (hw : ∃ j : Fin d, 2 ≤ (interval (i%m) j).card)

theorem live_of_row (h : Complete (tree k.val) m i rs) (hr : Cuts rs)
    {r : QueryKey.Item (Sites k.val) d} (hz : r ∈ rs)
    (ha : a ∈ addSites k (r.1.A ∪ r.1.B)) : Live k m i a r.1.A r.1.B := by sorry

include ht hc in
theorem read_none (hn : ¬ ∃ A B, Live k m i a A B) :
    read k rs a = idle M := by sorry

include ht hc in
theorem read_small (hn : ¬ ∃ j : Fin d, 2 ≤ (interval (i%m) j).card) (a : Sites M) :
    read k rs a = idle M := by sorry

include ht hw in
theorem matching_row (h : Live k m i a A B) :
    ∃ r ∈ rs, r.1.A = A ∧ r.1.B = B := by sorry

include ht hc hw
theorem read_live (h : Live k m i a A B) :
    read k rs a = value k a A B := by sorry

omit hw in
theorem read_idle (hn : ¬ ∃ A B, Live k m i a A B) :
    read k rs a = idle M := by sorry

theorem read_iff (a : Sites M) (v : Instruction (2*M)) :
    read k rs a ≠ idle M ∧ read k rs a = v ↔
      ∃ A B, Live k m i a A B ∧ v = value k a A B := by sorry

theorem unique (hAB : Live k m i a A B) (hCD : Live k m i a C D) :
    A = C ∧ B = D := by sorry

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Erase a scan key without a second lookup on the length register. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open BitCircuit Model RoutingCircuit RoutingRecord
open InteractionLayerEvolve (Copies)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (code_bijective)
open QueryScan (Input)
open NandCompiler (join ket)
variable {X A B : Type} [Encoding A] [Encoding B] {s m n w : ℕ}

theorem raw {u : X → A} {v : X → B} (h : From u v s) :
    From (fun x => Reg.mk (code (u x))) (fun x => Reg.mk (code (v x))) s := by sorry

theorem code_keys (n w : ℕ) :
    Function.Surjective (code (A:=Input n w)) := by sorry

theorem strip_keys (u : X → Bits m) (z : X → Input n w) :
    From (fun x => Reg.mk (join (u x) (code (z x)))) z 0 := by sorry

theorem encode {u : X → A} {v : X → B} (h : From u v s) :
    From u (fun x => Reg.mk (code (v x))) s := by sorry

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Short
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A bank indexed by genuine positive lengths. Its occupied masks and
Hamiltonian may depend on the length, including the empty list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model (Bits)
open QueryKey (Layer)
open PrefixCoordinates (Sites)
open QueryCutLevel (Level)
open QueryCutLevelRows (Cuts)
open QueryPhysical (Schedule)
open QueryCapacity (requests)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QuerySegmentsLayer (Full)
open QueryPrecision (evolution)
open InteractionLayerShare (Positive FullFamily ordering inflate)
open InteractionLayerWire (field hamiltonian)
open InteractionLayerEvolve (clocks cutFrame)
open ModeDecomposition (rotation)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {X : Type} {M d D w n m : ℕ}

abbrev Strips (M d : ℕ) := ∀ k : Positive M, Layer (Sites k.val.val) d

def full (rs : Strips M d) (k : Positive M) := liftList k.val (rs k)

def phased (rs : Strips M d) (j : Fin 3) (x : FullFamily M d X) : FullFamily M d X :=
  fun k a => rotation (field (rs k)) (-QuerySegments.sample j) (x k a)

def shortFrame (p : ℕ) (hd : 1 ≤ d) (rs : Strips M d) (m : ℕ)
    (t : Positive M → ℝ) (tag : X × Positive M → Bits n)
    (x : FullFamily M d X) (z : X × Positive M) :=
  cutFrame p (clocks (t z.2)) (ordering M) (full rs z.2) m (pool d m)
    (tag z) (inflate hd z.2.val (x z.2 z.1))

attribute [local irreducible] cutFrame inflate evolution hamiltonian

theorem shared_on (p : ℕ) (hw : w ≤ D)
    {rs : X → Layer (Sites M) d} (hl : ∀ z, Level m (rs z))
    (hs : ∀ z, QueryKey.Static (rs z)) (hr : ∀ z, QuerySegmentsStatic.Regular Prod.fst (rs z))
    {t : X → ℝ} (ht : ∀ z, |t z| ≤ 1) (tag : X → Bits n) {x y : X → Full M d}
    (hx : ∀ z, ∃ u : QueryFlow.Sector (sector (ordering M) (rs z) w),
      QueryFlow.embed (ordering M) _ u = x z)
    (hy : ∀ z, evolution (hamiltonian (rs z)) D (t z) (x z) = y z) :
    let f := fun z => cutFrame p (clocks (t z)) (ordering M) (rs z) m (pool d m) (tag z)
    Schedule p D (requests M (pool d m)) (fun z => f z (x z)) (fun z => f z (y z)) := by sorry

theorem short_cut (p : ℕ) (hd : 1 ≤ d) (hw : w ≤ D)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) (hr : ∀ k, Cuts (rs k))
    {t : Positive M → ℝ} (ht : ∀ k, |t k| ≤ 1) (tag : X × Positive M → Bits n)
    {x y : FullFamily M d X}
    (hx : ∀ k a, ∃ u : QueryFlow.Sector (sector (source k.val.val) (rs k) w),
      QueryFlow.embed (source k.val.val) _ u = x k a)
    (hy : ∀ k a, evolution (hamiltonian (rs k)) D (t k) (x k a) = y k a) :
    Schedule p D (requests M (pool d m))
      (shortFrame p hd rs m t tag x) (shortFrame p hd rs m t tag y) := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Common
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Turns on different lengths use one common address width. An inactive
length is assigned the same number of rectangles, all of them empty.
This keeps its state unrestricted, even between the individual slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerCommon
open Model (Bits)
open QueryPhysical (Schedule)
open QueryCapacity (Pulse zone requests)
open QuerySegmentsLayer (Full)
open PrefixCoordinates (Sites)
open InteractionLayerLedger.Comb (Turn)
open InteractionLayerShare
open InteractionLayerAddress (readKeys read_disabled read_enabled blankArm)
open InteractionLayerEvolve (rects rotationKey rotation_bound)
open InteractionLayerRoute (fullFrame rotating total)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d D w m n e j : ℕ} {b : Bool} {X : Type}

theorem vacant (v : Full M d) :
    v ∈ QueryNarrow.localWord (ordering M) ∅ d w := by sorry

def index (n j : ℕ) : Fin (n+1) := if h : j < n+1 then ⟨j,h⟩ else 0

theorem index_hit (i : Fin (n+1)) (h : i.val = j) : index n j = i := by sorry

/-- The physical masks of one branch, together with their scan key and
the local-width invariant at each intermediate subset of rectangles. -/
structure Branch (hd : 1 ≤ d) (D w n e j : ℕ) (b : Bool)
    (k : Positive M) (x y : X → Full k.val.val d) where
  en : Bool
  t : ℝ
  P : Fin (2^n) → Finset (Sites M)
  Q : Fin (2^n) → Finset (Sites M)
  ht : |t| ≤ 1
  pulse : Pulse (rects P Q d)
  side : ∀ l, P l ∪ Q l ⊆ zone M b
  key : readKeys (ordering M) e b (index n j) en k.val = rotationKey (ordering M) P Q
  safe : ∀ a U, guarded w (ordering M) P Q
    (InteractionLayerEvolve.run Prod.fst (rects P Q d) D t U (inflate hd k.val (x a)))
  result : ∀ a, inflate hd k.val (y a) = total P Q d D t (inflate hd k.val (x a))

theorem branch (hd : 1 ≤ d) (k : Positive M) {x y : X → Full k.val.val d}
    (h : x = y ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j x y) :
    Nonempty (Branch hd D w n e j b k x y) := by sorry

def extend {A : Type} (a : A) (f : Positive M → A) (k : Clock M) : A :=
  if h : 0 < k.val then f ⟨k,h⟩ else a

theorem extend_at {A : Type} (a : A) (f : Positive M → A) (k : Positive M) :
    extend a f k.val = f k := by sorry

theorem combine (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    {x y : FullFamily M d X}
    (r : ∀ k, Branch hd D w n e j b k (x k) (y k)) :
    ∃ (i : Fin (n+1)) (en : Clock M → Bool) (f : Clock M → ℝ),
      (∀ (k : Positive M) a, QueryScan.len (readKeys (ordering M) e b i (en k.val) k.val) a ≤ M) ∧
      ∀ {a : ℕ} (tag : X × Positive M → Bits a), Schedule p D (requests M {d})
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (x z.2 z.1)))
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (y z.2 z.1))) := by sorry

theorem turn_bank (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j (x k) (y k)) :
    ∃ (i : Fin (n+1)) (en : Clock M → Bool) (f : Clock M → ℝ),
      (∀ (k : Positive M) a, QueryScan.len (readKeys (ordering M) e b i (en k.val) k.val) a ≤ M) ∧
      ∀ {a : ℕ} (tag : X × Positive M → Bits a), Schedule p D (requests M {d})
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (x z.2 z.1)))
        (fun z => fullFrame p (fun _ => f z.2.val) (readKeys (ordering M) e b i (en z.2.val) z.2.val)
          (ordering M) ⟨0,hd⟩ (fun _ => false) (tag z) (inflate hd z.2.val (y z.2 z.1))) := by sorry

end FourierSchur.InteractionLayerCommon

end
end

-- Interaction Layer Common Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same lifted panel that controls routing supplies the arm bits
for both conjugating phases. A padded site belongs to no lifted arm. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerCommonPhase
open RoutingCircuit
open QueryKey (side)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open InteractionLayerWire (field)
open InteractionLayerShare (Positive FullFamily stacked ordering grow)
open InteractionLayerLink (liftList liftItem)
open InteractionLayerRoute (panel)
open ModeDecomposition (rotation)
variable {M d n R : ℕ} {X : Type} {rs : Rows M d}

theorem exact_arms (rs : Rows M d) :
    Exact rs (fun k i => side (liftList k.val (rs k)) (ordering M i)) := by sorry

theorem from_panel
    (hp : From (fun k : Positive M => k.val)
      (fun k => panel (ordering M) Prod.fst (liftList k.val (rs k))) R) :
    From (fun k : Positive M => k.val)
      (fun k i => side (liftList k.val (rs k)) (ordering M i)) R := by sorry

theorem phase (hd : 1 ≤ d) (hr : ∀ k, Cuts (rs k))
    (hn : n ≤ Nat.clog 2 d) (hl : ∀ k, Level n (rs k))
    (hs : From (fun k : Positive M => k.val)
      (fun k i => side (liftList k.val (rs k)) (ordering M i)) R)
    (θ : ℝ) (x : FullFamily M d X) :
    Reach (stacked hd x) (stacked hd (fun k i => rotation (field (rs k)) θ (x k i)))
      (fee M d R) := by sorry

theorem panel_phase (hd : 1 ≤ d) (hr : ∀ k, Cuts (rs k))
    (hn : n ≤ Nat.clog 2 d) (hl : ∀ k, Level n (rs k))
    (hp : From (fun k : Positive M => k.val)
      (fun k => panel (ordering M) Prod.fst (liftList k.val (rs k))) R)
    (θ : ℝ) (x : FullFamily M d X) :
    Reach (stacked hd x) (stacked hd (fun k i => rotation (field (rs k)) θ (x k i)))
      (fee M d R) := by sorry

end FourierSchur.InteractionLayerCommonPhase

end
end

-- Interaction Layer Link Priced
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All cuts and rotations have the same session price. The time
register lives outside the selected slots and is included in the
price of both changes of layout. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model QuerySegmentsSession
open QuerySegmentsRows (Allowed)
open QuerySegmentsRotation (source)
open QueryPulseThreshold (threshold base callBits)
open QueryCapacityPack (embed)
variable {J X : Type} [Fintype J] {M d w D n p L r t : ℕ}
  {A : ℝ} {τ : J → Bits n}

theorem bill_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : n ≤ M*L^t) :
    bill p M d n 0 ≤ M * L^(4*t+43) := by sorry

theorem priced_single [Subsingleton J] (hτ : Function.Injective τ)
    (hd₀ : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (hn : n ≤ M*L^t)
    (ys : Layers J M d w L r A) (ha : ∀ y ∈ ys, Allowed D y.s) :
    Priced (embed d (source M) hτ) X M D L r (4*t+43) A ys := by sorry

theorem priced_book (hτ : Function.Injective τ) (hd₀ : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t)
    (ys : Layers J M d w L r A) (ha : ∀ y ∈ ys, Allowed D y.s)
    (l : ℕ) (hl : ∀ y ∈ ys, ∀ j, (y.z j).length ≤ l)
    (hn : bookBits n (callBits L (A+6) 1 r) l ys.length ≤ M*L^t) :
    Priced (embed d (source M) (book_injective hτ (callBits L (A+6) 1 r) l ys))
      X M D L r (4*t+43) A ys := by sorry

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Copy the length into the leading spectator register, and erase it
from the final tableau frame. The routing is exact on all lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model BitCircuit NandCompiler RoutingCircuit GateBounds
open Tableaux hiding width
open SchurSlice (W)
open SmallCycleControl (Digit off registers tagged)
open SchurControl (store)
open RectWire (Packet)
open scoped Classical
variable {n : ℕ}

def tagCost (n : ℕ) := 192*2+3*(width (Packet n)+(registers n+width (Packet n)))

theorem copy {I : Type} (a : I → Digit n) (r : ∀ i, Raw (a i).val) :
    Reach (fun i => ket (symbol (a i) (r i)))
      (fun i => tagged (off (a i)) (ket (symbol (a i) (r i)))) (tagCost n) := by sorry

def src (x : Images n → ℂ) (a : Digit n) : Space (W n) :=
  ∑ g : Perm a.val, x ⟨a,g⟩ • ket ((FourierCode.code n).input ⟨a,g⟩)

def dst (x : Images n → ℂ) (a : Digit n) : Space (W n) :=
  ∑ L : FourierLabel a.val, qft YoungForm.young x ⟨a,L⟩ • ket ((FourierCode.code n).output ⟨a,L⟩)

theorem input (n : ℕ) :
    Reach (fun x : Images n → ℂ => load (FourierCode.code n).input x)
      (fun x => store off (src x)) (tagCost n) := by sorry

theorem output (n : ℕ) :
    Reach (fun x : Images n → ℂ => store off (dst x))
      (fun x => load (FourierCode.code n).output (qft YoungForm.young x)) (tagCost n) := by sorry

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Main Boost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generated reflection probes and actual amplification, with a reusable
work bank of 1+N wires for an N-wire input program. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform SmallReflectionTM
open SmallEraseTM (parameters)
open NandCompiler (join zeros right ket)
open EffectiveLibraryBits
open Control (flat)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket slot_run)
variable {n t N s p : ℕ}

theorem blank_sets (n : ℕ) : Sets blank (blankTest n) := by sorry

theorem tail_room (n t : ℕ) : n+testWidth t ≤ testWidth (n+t) := by sorry

def success (n t : ℕ) := widen (tail_room n t) (SchurControl.carry n (blankPhase true t))

theorem phase_tail (n t : ℕ) (x : Bits n) (y : Bits (t+1)) :
    SmallReflection.phase (emptyTail n (t+1)) true (slot (turn (flat n (t+1))) x (ket y)) =
    slot (turn (flat n (t+1))) x (SmallReflection.phase blank true (ket y)) := by sorry

theorem success_ket (n t : ℕ) (x : Bits n) (y : Bits (t+1)) :
    let W := clean (n+(t+1)) (1+(n+(t+1)))
    run (success n t) (W (ket (join x y))) =
      W (SmallReflection.phase (emptyTail n (t+1)) true (ket (join x y))) := by sorry

theorem success_run (n t : ℕ) (v : Space (n+(t+1))) :
    let W := clean (n+(t+1)) (1+(n+(t+1)))
    run (success n t) (W v) = W (SmallReflection.phase (emptyTail n (t+1)) true v) := by sorry

def amplify (A : Circuit (n+(t+1))) (p : ℕ) :=
  SmallAmplify.program (widen (Nat.le_add_right _ (1+(n+(t+1)))) A)
    (success n t) (blankPhase false (n+t)) p

theorem amplify_cost (A : Circuit (n+(t+1))) (p : ℕ) :
    (amplify (n:=n) (t:=t) A p).length ≤ (2*p+1)*A.length + p*(28*(n+(t+1))+6) := by sorry

theorem amplify_run (A : Circuit (n+(t+1))) (p : ℕ) (x : Space (n+(t+1))) :
    let W := clean (n+(t+1)) (1+(n+(t+1)))
    run (amplify (n:=n) (t:=t) A p) (W x) =
      W ((SmallAmplify.step (run A) (SmallReflection.phase (emptyTail n (t+1)) true)
        (SmallReflection.phase blank false))^[p] (run A x)) := by sorry

theorem amplify_error {A : Circuit (n+(t+1))} {v z : Space n} {δ : ℝ} (hp : 1 ≤ p)
    (hs : signal A = (Real.sin (GridAmplification.angle p) : ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖run (amplify (n:=n) (t:=t) A p) (ket (zeros (testWidth (n+t)))) -
      clean _ (1+(n+(t+1))) (clean n (t+1) z)‖ ≤
        (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by sorry

variable {a b r : ℕ → ℕ}

theorem plus (ha : Fast a) (hb : Fast b) : Fast (fun q => a q+b q) := by sorry

theorem amplify_uniform {A : ∀ q, Circuit (a q+(b q+1))}
    (ha : Fast a) (hb : Fast b) (hr : Fast r) (hp : ∀ q, 1 ≤ r q)
    (hA : Uniform parameters (fun q => a q+(b q+1)) A) :
    Uniform parameters (fun q => testWidth (a q+b q)) (fun q => amplify (n:=a q) (t:=b q) (A q) (r q)) := by sorry

end FourierSchur.DiscreteGaussianMain

end
end
