import Reference.PulseCircuits.RetainedRegistersPath
import Reference.RowOperations.RowRecursionPathRead
import Reference.PulseCircuits.RegisterBusProgram
import Reference.QueryCircuits.QueryKeyCost
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.Interactions.NextTracePlan
import Reference.SchurTransform.TrimmingCircuit
import Reference.Interactions.NextPrintGrid
import Reference.Uniformity.Program
import Reference.Uniformity.RankTM
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Uniformity.AssemblyTM
import Reference.QueryCircuits.QueryScanSort
import Reference.AlphabetCircuits.GridSurround
import Reference.Interactions.LedgerNarrow
import Reference.Interactions.ShareNarrow
import Reference.Gaussian.CutoffCircuit
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Interactions.SharePulse
import Reference.Interactions.LedgerChosen

-- Main Physical Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open PhaseLogCoherent (Wref)
open InteractionLayerShare (Positive)
open QuerySegmentsTargets (data)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {J X : Type}
  {M d D G N n b : ℕ} {δ ε : ℝ}

theorem exact_nil (x : X → Space n) (he : 0 ≤ ε) :
    Exact V lib N M d D G δ x x b ε := by sorry

theorem mono_letter (k : ℕ) (h : ℝ) : Wref k 1 h = Wref k 1 0 := by sorry

theorem basis_idle (f : J → ℝ) (x : Coeffs X J M d) (h : M = 0 ∨ d = 1) :
    RetainedRegisters.basis f x = RetainedRegisters.basis (fun _ => 0) x := by sorry

theorem idle {a : ℕ} [Fintype J] (τ : J → Bits a) (hd : 1 ≤ d)
    (f : J → ℝ) (x : Coeffs X J M d) (z : X × J → ℂ)
    (h : M = 0 ∨ d = 1) (he : 0 ≤ ε) :
    Exact V lib N M d D G δ (bus τ hd z (RetainedRegisters.basis (fun _ => 0) x))
      (bus τ hd z (RetainedRegisters.basis f x)) b ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The linear charge is preserved by layouts and reversal. A controlled
slot is billed according to the actual expansion of its source. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerLedger (Guard)
open InteractionLayerGeneral (Legal)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X : Type}
    {M d D G R N n k b : ℕ} {δ ε : ℝ} {l : List ℕ}
    {c : Circuit n} {x y : X → Space n}

def ByCapacity (lib : Library) (v : ℕ) := ∀ n K c, lib n K c → c.length ≤ K*v

theorem placed {v : ℕ} (hl : ByCapacity lib v) : ByCapacity (Extended lib) v := by sorry

theorem guarded {v : ℕ} (hl : ByCapacity lib v) : ByCapacity (Guard lib) (22*v) := by sorry

theorem literal {v : ℕ} (hl : ByCapacity lib v) (h : Billed lib c k l) :
    c.length ≤ k + l.sum*v := by sorry

theorem actual (hi : Installed V lib N M D G R δ) (hD : d ≤ D) :
    ByCapacity (Legal V lib N M d D G δ) (G*(1+R)) := by sorry

theorem charge (hi : Installed V lib N M D G R δ) (hD : d ≤ D)
    (hb : Billed (Extended (Guard (Legal V lib N M d D G δ))) c k l) :
    c.length ≤ k + l.sum*(22*(G*(1+R))) ∧
    (dagger c).length ≤ k + l.reverse.sum*(22*(G*(1+R))) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Spare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cut delivery remains exact on any reversible encoding of the spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (join ket)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

variable {n m a b t k j p K D G : ℕ} {lib : Library} {δ : ℝ}

open PrefixCoordinates (Sites)
open InteractionLayerRoute (table)
open InteractionLayerEvolve (cutFrame cutWidth clocks)
open InteractionLayerShare (Positive collect sizes)
open QueryCutLevel QuerySegmentsTemplate QueryCutLevelRows
open InteractionLayerWire (hamiltonian field)
open ModeDecomposition (rotation)
variable {M d N R w : ℕ} {V : ℕ → Σ n, Circuit n} {X : Type}

variable {b : ℕ}
  (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, QuerySegmentsStatic.Regular Prod.fst (rs i) ∧ QueryKey.Static (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (sector (e i) (rs i) w)) (a : X → ℂ)
include hi hg hd hD hb hl hr hj hw ht

theorem retag_depth (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := (realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho).trans
      (retag (bits N) (orderedNodup M (widthsAt_valid hd hb).1) f)
    delivered V lib N M d D G R (M*N^t) δ (depthGrid V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i))))) := by sorry

end FourierSchur.InteractionLayerNext.Slot

namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext QueryPhysical
open InteractionLayerShare (Positive FullFamily collect ordering inflate sizes live_sizes)
open InteractionLayerLink (Branch Strips full phased lift_level lift_regular lift_static
    static_of_cut grow_sector extend_evolution)
open InteractionLayerEvolve (cutWidth cutFrame clocks)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open QueryCutLevel (Level)
open InteractionLayerWire (hamiltonian)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d D w N G R m t n : ℕ} {V : CircuitPrinter.Family} {lib : Library}
  {X : Type} {δ : ℝ} {x y : FullFamily M d X}

def cutReordered (N : ℕ) (hd : 1 ≤ d) (hm : m ≤ Nat.clog 2 d)
    (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) (rs : Strips M d) (τ : Positive M → ℝ) (tag : X × Positive M → Bits n)
    (a : X → ℂ) (x : FullFamily M d X) :=
  let ho := Slot.ordered_perm M (Slot.widthsAt_perm hd hm)
  let enc := (Slot.realize (Slot.bits N) (cutWidth n M d)
    (Slot.orderedNodup M (Slot.widthsAt_valid hd hm).1) ho).trans
    (Slot.retag (Slot.bits N) (Slot.orderedNodup M (Slot.widthsAt_valid hd hm).1) f)
  collect a fun z => enc (cutFrame (Slot.bits N) (clocks (τ z.2)) (ordering M) (full rs z.2)
    m (sizes d m) (tag z) (inflate hd z.2.val (x z.2 z.1)))

theorem retag_pulse (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 1 ≤ d) (hD : d ≤ D) (hw : w ≤ D) (hm : m ≤ Nat.clog 2 d)
    {rs : Strips M d} (hl : ∀ k, Level m (rs k)) {τ : Positive M → ℝ} {j : Fin 3}
    (hb : ∀ k, Branch D w j (rs k) (τ k) (x k) (y k))
    (tag : X × Positive M → Bits n) (a : X → ℂ)
    (f : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d)) :
    Pointwise (Slot.depthGrid V t N D M d m (cutWidth n M d))
      (cutReordered N hd hm f rs τ tag a (phased rs j x))
      (cutReordered N hd hm f rs τ tag a (phased rs j y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Lane Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Split the error into the two values of the selected bit. Within
each block the remaining control labels are orthogonal. This costs a
factor of two, independent of the number of clock values. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open scoped InnerProductSpace
open SchurControl (store energy)

variable {J : Type} [Fintype J] {τ : J → Bits a} {ε : ℝ}

def part (e : Layout n m a) (τ : J → Bits a) (k : Fin a) (s : Bool)
    (u : J → Space m) (j : J) :=
  if τ j k = s then slot e (clear (τ j) k) (u j) else 0

theorem part_energy (e : Layout n m a) (hτ : Function.Injective τ)
    (k : Fin a) (s : Bool) (u : J → Space m) :
    ‖∑ j, part e τ k s u j‖^2 ≤ ∑ j, ‖u j‖^2 := by sorry

theorem sum_error (e : Layout n m a) (hτ : Function.Injective τ)
    (k : Fin a) (x : J → Space b) (u : J → Space m) (hε : 0 ≤ ε)
    (he : ∀ j, ‖u j‖ ≤ ε*‖x j‖) :
    ‖∑ j, slot e (clear (τ j) k) (u j)‖ ≤ 2*ε*‖store τ x‖ := by sorry

theorem attach_step (c : Σ n, Circuit n) (hτ : Function.Injective τ)
    (k : Fin a) (x y : J → Space (b+n)) (hε : 0 ≤ ε) (hw : b+(1+n) ≤ c.1)
    (he : ∀ j, step c (insert b n (τ j k) (x j)) (insert b n (τ j k) (y j)) (ε*‖x j‖)) :
    step (attach a b k.val c) (store τ x) (store τ y) (2*ε*‖store τ x‖) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A row contains many calls at a common digit width. Accumulate the
individual gate defects within each row, then compare its endpoint to
the analytic row exactly once. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model QueryPhysical CircuitPrinter InteractionLayerNext
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerLedger (err wide_precision)
open InteractionLayerLedger.Comb (band_price)
open scoped Classical

variable {n w rows times groups q i j : ℕ} {ε δ : ℝ} {U : Family}

theorem stream_run {f : Family} {r : ℕ} (x : ℕ → Space n) (hn : n ≤ w+1)
    (hs : ∀ i < r, (f i).1 ≤ w+1 ∧ step (f i) (x i) (x (i+1)) ε) :
    step (stream w r f) (x 0) (x r) (r*ε) := by sorry

theorem row_run (x : ℕ → Space n) (hn : n ≤ w+1)
    (h : ∀ c < times, ∀ b < groups,
      let v := U (itemKey q i j rows c b)
      v.1 ≤ w+1 ∧ step v (x (c*groups+b)) (x (c*groups+b+1)) ε) :
    let f := fun c => stream w groups fun b => U (itemKey q i j rows c b)
    step (stream w times f) (x 0) (x (times*groups)) (times*(groups*ε)) := by sorry

theorem slab_run (x : ℕ → Space n) (y : ℕ → ℕ → Space n) (hn : n ≤ w+1)
    (hstart : ∀ r < rows, y r 0 = x r)
    (hend : ∀ r < rows, ‖y r (times*groups) - x (r+1)‖ ≤ δ)
    (h : ∀ r < rows, ∀ c < times, ∀ b < groups,
      let v := U (itemKey q i j r c b)
      v.1 ≤ w+1 ∧ step v (y r (c*groups+b)) (y r (c*groups+b+1)) ε) :
    step (slab U w rows times groups (placeKey q i j)) (x 0) (x rows)
      (rows*(δ+times*(groups*ε))) := by sorry

def slotError (N M d D : ℕ) (δ : ℝ) :=
  (capBill M:ℝ) * (δ + roundoff (slotBits N) M d D)

variable {M d D L N r : ℕ}

def Sufficient (L N r : ℕ) := (r = 10 ∧ N = L) ∨ multiplier r * L ≤ N

theorem accuracy (hn : Sufficient L N r)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10*N)) :
    callBits L target 1 r ≤ slotBits N ∧
      δ ≤ Real.exp (-callExponent target 1 r * L) := by sorry

theorem total_error (hL : threshold target 1 r ≤ L)
    (hn : Sufficient L N r) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hD : 0 < D) (hδ : δ ≤ Real.exp (-callExponent target 1 10*N)) :
    ((L^6:ℕ):ℝ) * (err L (1+4) + iterations L r * (bandSize M d * slotError N M d D δ))
      ≤ Real.exp (-5*L) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two unequal-width banks of updates and requests. Retain the history
only on an exact match, so unmatched slots have zero digits. The TM
accesses the answer and the final per-request mux separately. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform A2TM EffectiveLibraryBits
open LabelRankJoin (Source lookup)
variable {n m k a b : ℕ} {X Y A : DataBank} {v : ℕ → Bool}

def Carries (v : ℕ → Bool) {k a : ℕ} (X : DataBank) (x : Fin k → RoutingRecord.Word a) :=
  ∀ i, Encodes v a (X i.val) (x i).val

theorem raiseBank {t : ℕ} (hx : Available n m b X) (ht : n ≤ t) : Available t m b X := by sorry

def lookupCount (m k a b : ℕ) := 2+(answerCost (m+k) a b+4*b*k)
def payloads (n m : ℕ) (Y : DataBank) := mixBanks m Y (fun _ => fixedWord n 0)
def lookupFlag (n m k a b i : ℕ) := answerAddr (n+2) (m+k) a b (m+i)
def lookupBase (n m k a b i : ℕ) := n+2+answerCost (m+k) a b+4*b*i
def lookupBank (n m k a b i : ℕ) := moved (lookupBase n m k a b i)
def lookupRows (n m k a b : ℕ) (X Y A : DataBank) :=
  let tags := mixKeys n m X A
  let data := payloads n m Y
  concatAt 2 firstPair (concatAt (answerCost (m+k) a b)
    (answerRows (n+2) (m+k) a b tags data)
    (tile (4*b) fun i => moveRows (lookupBase n m k a b i) (lookupFlag n m k a b i)
      (historyBank (n+2) (m+k) a b tags data (m+i)) (fixedWord n 0)))

theorem lookup_ready (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    ReadyRows (n+2) (a+1) b (m+k) (mixKeys n m X A) (payloads n m Y) := by sorry

theorem lookup_safe (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Live n (lookupCount m k a b) (lookupRows n m k a b X Y A) := by sorry

theorem lookup_before (hp : ReadyRows n a b m X Y) (hq : Available n k a A) :
    Accepts (n+lookupCount m k a b) k (lookupFlag n m k a b) ∧
    Available (n+lookupCount m k a b) k b (lookupBank n m k a b) := by sorry

theorem lookup_inputs {r : Source a b m k} (hp : RecordInputs v r.1 X Y)
    (hq : Carries v A r.2) (hz : FixedPair v n) :
    RecordInputs v (LabelRankJoin.input r) (mixKeys n m X A) (payloads n m Y) := by sorry

theorem lookup_run (r : Source a b m k) (hp : RecordInputs v r.1 X Y)
    (hq : Carries v A r.2)
    (hr : Runs n (lookupCount m k a b) (lookupRows n m k a b X Y A) v) (i : Fin k) :
    v (lookupFlag n m k a b i.val) = (lookup r i).1 ∧
    Encodes v b (lookupBank n m k a b i.val) (lookup r i).2.val := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Rack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Consecutive bands in the same order as the pulsed jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model Control SmallUniform InteractionLayerNext InteractionLayerNext.Slot
variable {p M n k j K : ℕ} {v : ℕ → Bool} {A : ℕ → ℕ}

def Peek (v : ℕ → Bool) (A : ℕ → ℕ) (a : ℕ) (z : Bits n) :=
  Reads v (fun i => A (a+i)) z

theorem peek_pair (x : Bits k) (z : Bits n) (a : ℕ) :
    Peek v A a (pack (flat k n) z x) ↔ Peek v A a x ∧ Peek v A (a+k) z := by sorry

noncomputable def Seen (v : ℕ → Bool) (A : ℕ → ℕ) (u : Payload p) (a : ℕ) : List Item → Prop
  | [] => True
  | g::l => Peek v A a (u g) ∧ Seen v A u (a+width p g.K g.j) l

theorem seen_append (u : Payload p) (a : ℕ) (l r : List Item) :
    Seen v A u a (l++r) ↔ Seen v A u a l ∧ Seen v A u (a+footprint p l) r := by sorry

theorem peek_iff (u : Payload p) (z : Bits n) (a : ℕ) (l : List Item) :
    Peek v A a (rows₀ p u z l) ↔ Seen v A u a l ∧ Peek v A (a+footprint p l) z := by sorry

theorem succ_all {f : ℕ → Prop} (n : ℕ) :
    ((∀ i < n, f i) ∧ f n) ↔ ∀ i < n+1, f i := by sorry

theorem seen_copies (u : Payload p) (a : ℕ) :
    Seen v A u a (copies M j K) ↔
      ∀ r < 4*M/K, Peek v A (a+width p K j*r) (u ⟨K,j,r⟩) := by sorry

theorem seen_bands (u : Payload p) (a : ℕ) :
    Seen v A u a (perAlphabet M j) ↔
      ∀ i < bandCount M, ∀ r < gridCopies M i,
        Peek v A (a+subtotal p M j i+width p (bandK M i) j*r) (u ⟨bandK M i,j,r⟩) := by sorry

end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A bit of the compact bank is located by counting completed bands.
The binary summation visits at most one plus the binary length of M
entries. It does not enumerate individual jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
open A2TM EffectiveLibraryBits EffectiveLibraryBinary
variable {p M n k j K x : ℕ} {v : ℕ → Bool}

def cursor (p M j x k : ℕ) :=
  ((List.range k).map fun i => if x < subtotal p M j i + slab p M j i then 0 else 1).sum

theorem cursor_succ (p M j x k : ℕ) :
    cursor p M j x (k+1) = cursor p M j x k +
      if x < subtotal p M j k + slab p M j k then 0 else 1 := by sorry

theorem step (p M j k : ℕ) :
    subtotal p M j (k+1) = subtotal p M j k + slab p M j k := by sorry

theorem cursor_end (h : subtotal p M j k ≤ x) : cursor p M j x k = k := by sorry

theorem inside (h : x < subtotal p M j k) :
    let i := cursor p M j x k
    i < k ∧ subtotal p M j i ≤ x ∧ x < subtotal p M j i + slab p M j i := by sorry

theorem cursor_here {i : ℕ} (hk : i < k) (hl : subtotal p M j i ≤ x)
    (hh : x < subtotal p M j i + slab p M j i) : cursor p M j x k = i := by sorry

def taps (p M j : ℕ) (T : ℕ → DataBank) (x : ℕ) :=
  let i := cursor p M j x (bandCount M)
  interleave (width p (bandK M i) j) (T i) (x-beforeBand p M j i)

theorem before_eq {i : ℕ} (hi : i < bandCount M) :
    beforeBand p M j i = subtotal p M j i := by sorry

theorem taps_safe {T : ℕ → DataBank} (hT : ∀ i < bandCount M,
    Available n (gridCopies M i) (width p (bandK M i) j) (T i)) :
    Accepts n (used p M j) (taps p M j T) := by sorry

theorem taps_seen {T : ℕ → DataBank} (u : Payload p) (hT : ∀ i < bandCount M,
    ∀ r < gridCopies M i, Reads v (T i r) (u ⟨bandK M i,j,r⟩)) :
    Seen v (taps p M j T) u 0 (perAlphabet M j) := by sorry

section
variable {α : Type} [Data α] {p M j x : α → ℕ}

theorem cursor_fast (hp : Fast p) (hm : Fast M) (hj : Fast j) (hx : Fast x) :
    Fast (fun q => cursor (p q) (M q) (j q) (x q) (bandCount (M q))) := by sorry

end

theorem taps_fast {p M j : ℕ → ℕ} {T : ℕ → ℕ → DataBank}
    (hp : Fast p) (hm : Fast M) (hj : Fast j)
    (hT : ∀ {i : ℕ → ℕ}, Fast i → BinaryBank (fun q => T q (i q))) :
    TableBits (fun q => taps (p q) (M q) (j q) (T q)) := by sorry

end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joining two alphabets and the final spectator to the compact bank. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
variable {p M n j m a b : ℕ} {v : ℕ → Bool} {A B : ℕ → ℕ} {l r : List Item}
    {u : Payload p}

theorem Seen.shift (hs : Seen v A u a l)
    (h : ∀ i < footprint p l, B (b+i) = A (a+i)) : Seen v B u b l := by sorry

theorem Seen.concat (hl : Seen v A u 0 l) (hr : Seen v B u 0 r) :
    Seen v (joinAt (footprint p l) A B) u 0 (l++r) := by sorry

theorem Seen.result {z : Bits n} (hl : Seen v A u 0 l) (hz : Reads v B z) :
    Reads v (joinAt (footprint p l) A B) (rows₀ p u z l) := by sorry

theorem finish_safe (l : List Item) (ha : Accepts n (footprint p l) A) (hb : Accepts n m B) :
    Accepts n (Slot.span p m l) (joinAt (footprint p l) A B) := by sorry

end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reusing a fixed number of NAND rows per band. Unused rows are
fixed zeros and all address bounds refer to the actual padded bank. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
open A2TM EffectiveLibraryBits
variable {n t s m : ℕ} {v : ℕ → Bool} {R : ℕ → ℕ → ℕ → Step} {T : ℕ → ℕ}

def rows (n s : ℕ) (T : ℕ → ℕ) (R : ℕ → ℕ → ℕ → Step) :=
  tile s fun i => concatAt (T i) (R i (n+s*i)) (fun _ => fixedStep false)

theorem rows_safe (h : ∀ i < m, Live (n+s*i) (T i) (R i (n+s*i))) :
    Live n (s*m) (rows n s T R) := by sorry

theorem rows_run (h : Runs n (s*m) (rows n s T R) v) (i : ℕ) (hi : i < m)
    (ht : T i ≤ s) : Runs (n+s*i) (T i) (R i (n+s*i)) v := by sorry

theorem within (n : ℕ) {i : ℕ} (hi : i < m) (ht : t ≤ s) :
    n+s*i+t ≤ n+s*m := by sorry

section
variable {α : Type} [Data α] {n s : α → ℕ} {T : α → ℕ → ℕ} {R : α → ℕ → ℕ → ℕ → Step}

theorem rows_fast (hn : Fast n) (hs : Fast s) (ht : TableBits T)
    (hr : ∀ {i k : α → ℕ}, Fast i → Fast k → TableRows (fun q => R q (i q) (k q))) :
    TableRows (fun q => rows (n q) (s q) (T q) (R q)) := by sorry

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Register Loading Rack Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joining compact addresses of the distinct alphabet sizes before the
retained spectator. The second address aliases the first if sizes agree. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RegisterLoading.Rack
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot
open A2TM EffectiveLibraryBits
variable {p M f g n m : ℕ} {v : ℕ → Bool} {A B Z : ℕ → ℕ} {u : Payload p} {z : Bits m}

def secondAt (p M f g : ℕ) := if f=g then 0 else used p M f
def coalesce (p M f g : ℕ) (A B : ℕ → ℕ) :=
  if f=g then A else joinAt (used p M f) A B
def links (p M f g : ℕ) (A B Z : ℕ → ℕ) :=
  joinAt (footprint p (orderedTable M (two f g))) (coalesce p M f g A B) Z

theorem links_before (ha : Accepts n (used p M f) A) (hb : Accepts n (used p M g) B)
    (hz : Accepts n m Z) :
    Accepts n (Slot.span p m (orderedTable M (two f g))) (links p M f g A B Z) := by sorry

theorem links_read (ha : Seen v A u 0 (perAlphabet M f)) (hb : Seen v B u 0 (perAlphabet M g))
    (hz : Reads v Z z) :
    Reads v (links p M f g A B Z) (rows₀ p u z (orderedTable M (two f g))) := by sorry

theorem open_links (h : Peek v A 0 (rows₀ p u z (orderedTable M (two f g)))) :
    Seen v A u 0 (perAlphabet M f) ∧
    Seen v A u (secondAt p M f g) (perAlphabet M g) ∧
    Peek v A (footprint p (orderedTable M (two f g))) z := by sorry

section
variable {p M f g : ℕ → ℕ} {A B Z : ℕ → ℕ → ℕ}

theorem secondAt_fast (hp : Fast p) (hm : Fast M) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => secondAt (p q) (M q) (f q) (g q)) := by sorry

theorem pair_fast (hp : Fast p) (hm : Fast M) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => footprint (p q) (orderedTable (M q) (two (f q) (g q)))) := by sorry

theorem links_fast (hp : Fast p) (hm : Fast M) (hf : Fast f) (hg : Fast g)
    (ha : TableBits A) (hb : TableBits B) (hz : TableBits Z) :
    TableBits (fun q => links (p q) (M q) (f q) (g q) (A q) (B q) (Z q)) := by sorry

end
end FourierSchur.RegisterLoading.Rack

end
end

-- Ordering Inverse Rack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two projections of a row use the same slot addresses. Every
capacity and side occurs at a unique entry, including the last band. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform InteractionLayerNext InteractionLayerNext.Slot RegisterLoading.Rack
open A2TM EffectiveLibraryBits
variable {M n j p i a k : ℕ} {v : ℕ → Bool} {R : ℕ → ℕ}

def entryCount (M : ℕ) := 2*bandCount M
def entryK (M i : ℕ) := bandK M (i/2)
def entrySide (i : ℕ) := decide (i%2 = 1)

theorem entry_lt (hi : i < entryCount M) : i/2 < bandCount M := by sorry

theorem entry_exists (hk : k ∈ QueryCapacity.buckets M) (c : Bool) :
    ∃ i < entryCount M, entryK M i = k ∧ entrySide i = c := by sorry

theorem entry_inj (hi : i < entryCount M) (hk : k < entryCount M)
    (he : entryK M i = entryK M k) (hc : entrySide i = entrySide k) : i = k := by sorry

def slotBank (R : ℕ → ℕ) (a p M j i t b : ℕ) :=
  R (a+beforeBand p M j (i/2)+width p (entryK M i) j*t+b)

theorem slot_safe (hs : Accepts n (used p M j) (fun b => R (a+b)))
    (hi : i < entryCount M) :
    Available n (4*M/entryK M i) (width p (entryK M i) j) (slotBank R a p M j i) := by sorry

theorem slot_seen {u : Payload p}
    (ht : Seen v R u a (perAlphabet M j)) (hi : i < entryCount M)
    (t : Fin (4*M/entryK M i)) :
    Reads v (slotBank R a p M j i t.val) (u ⟨entryK M i,j,t.val⟩) := by sorry

theorem slot_read {u : Payload p} {l : List Item} {z : Bits k}
    (ht : Peek v R a (rows₀ p u z (perAlphabet M j ++ l))) (hi : i < entryCount M)
    (t : Fin (4*M/entryK M i)) :
    Reads v (slotBank R a p M j i t.val) (u ⟨entryK M i,j,t.val⟩) := by sorry

section
variable {a p M j i : ℕ → ℕ} {R : ℕ → ℕ → ℕ}

theorem entryCount_fast (hm : Fast M) : Fast (fun q => entryCount (M q)) := by sorry

theorem entryK_fast (hm : Fast M) (hi : Fast i) : Fast (fun q => entryK (M q) (i q)) := by sorry

theorem entrySide_fast (hi : Fast i) : Fast (fun q => entrySide (i q)) := by sorry

theorem slotBank_fast (hr : TableBits R) (ha : Fast a) (hp : Fast p) (hm : Fast M)
    (hj : Fast j) (hi : Fast i) :
    BinaryBank (fun q => slotBank (R q) (a q) (p q) (M q) (j q) (i q)) := by sorry

end

end FourierSchur.OrderingInverse

end
end

-- Ordering Inverse Blend
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select a recovered letter, or the retained idle digit. Both alphabet
sizes may refer to the same physical bank. The second result has priority. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading.Rack
open A2TM EffectiveLibraryBits

variable {n w m : ℕ} {F G : ℕ → ℕ} {X Y Z : DataBank} {v : ℕ → Bool}
def blendCount (m w : ℕ) := (4*w+4*w)*m
def blendRows (n w : ℕ) (F G : ℕ → ℕ) (X Y Z : DataBank) :=
  tile (4*w+4*w) fun i =>
    let a := n+(4*w+4*w)*i
    concatAt (4*w) (moveRows a (F i) (X i) (Z i))
      (moveRows (a+4*w) (G i) (Y i) (moved a))
def blendWord (n w i : ℕ) := moved (n+(4*w+4*w)*i+4*w)

theorem blend_safe (hf : Accepts n m F) (hg : Accepts n m G)
    (hx : Available n m w X) (hy : Available n m w Y) (hz : Available n m w Z) :
    Live n (blendCount m w) (blendRows n w F G X Y Z) := by sorry

theorem blend_before (n m w : ℕ) : Available (n+blendCount m w) m w (blendWord n w) := by sorry

theorem blend_read {x : Bits w} (h : Runs n (blendCount m w) (blendRows n w F G X Y Z) v)
    (i : Fin m) (hx : v (F i.val) = true → Reads v (X i.val) x)
    (hy : v (G i.val) = true → Reads v (Y i.val) x)
    (hz : v (F i.val) ≠ true → v (G i.val) ≠ true → Reads v (Z i.val) x) :
    Reads v (blendWord n w i.val) x := by sorry

section
variable {l e g : ℕ → ℕ} {T U : ℕ → ℕ → ℕ} {P Q V : ℕ → DataBank}

theorem blendCount_fast (hm : Fast e) (hw : Fast g) :
    Fast (fun q => blendCount (e q) (g q)) := by sorry

theorem blendWord_fast (hn : Fast l) (hw : Fast g) :
    BinaryBank (fun q => blendWord (l q) (g q)) := by sorry

theorem blendRows_fast (hn : Fast l) (hw : Fast g) (hf : TableBits T) (hg : TableBits U)
    (hx : BinaryBank P) (hy : BinaryBank Q) (hz : BinaryBank V) :
    TableRows (fun q => blendRows (l q) (g q) (T q) (U q) (P q) (Q q) (V q)) := by sorry

end

end FourierSchur.OrderingInverse

end
end

-- Main Physical Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open InteractionLayerWindow (clog_fast)
open SmallUniform (npow nplus)
variable {D B k m : ℕ}

def shift (D B : ℕ) := Nat.clog 2 D - Nat.clog 2 B - 1

theorem shift_fast {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) :
    Fast (fun x => shift (a x) (b x)) := by sorry

theorem upper (hB : 0 < B) : D ≤ 4 * B * 2 ^ shift D B := by sorry

theorem lower (h : 0 < shift D B) : 2 ^ shift D B * B < D := by sorry

theorem stretch {z : ℝ} (hb : 0 < B) (hz : 0 ≤ z) (hu : z ≤ 1) (hv : (D:ℝ)*z ≤ B) :
    (2:ℝ)^shift D B * z ≤ 1 := by sorry

def unitTime (D B : ℕ) : ℝ := -((2:ℝ)^shift D B)⁻¹

theorem unitTime_valid (hb : 0 < B) :
    -1 ≤ unitTime D B ∧ unitTime D B ≤ 0 ∧ D*|unitTime D B| ≤ 4*(B:ℝ) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model RetainedRegisters EffectiveLibraryBits
open SmallUniform (nplus)
variable {J : Type} {a k D B : ℕ} {τ : J → Bits a}

def spin (a : ℕ) (k : ℕ) : Equiv.Perm (Fin a) :=
  Nat.rec (motive:=fun _ => Equiv.Perm (Fin a))
    (Equiv.refl _) (fun _ f => (finRotate a).trans f) k

theorem spin_value (i : Fin a) : (spin a k i).val = (i.val + k) % a := by sorry

theorem spin_index {i n r : ℕ → ℕ} (hi : Fast i) (hn : Fast n) (hr : Fast r) :
    Fast (fun q => (i q+r q) % n q) := by sorry

theorem spin_mul (j : J) (h : (2:ℝ)^k * magnitude τ j ≤ 1) :
    magnitude (fun x => τ x ∘ spin a k) j = 2^k * magnitude τ j := by sorry

theorem encoding (hb : 0 < B) (ht : Function.Injective τ)
    (hu : ∀ j, magnitude τ j ≤ 1) (hv : ∀ j, (D:ℝ) * magnitude τ j ≤ B) :
    let q := fun z => τ z ∘ spin a (shift D B)
    Function.Injective q ∧ ∀ j, magnitude q j ≤ 1 ∧
      unitTime D B * magnitude q j = -magnitude τ j := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open InteractionLayerNext EffectiveLibraryBits A2TM
open SmallUniform (npow)
open OriginalAlphabet.Hot.Actual (pair_nat)
variable {D B L N : ℕ}

def denominator (D B : ℕ) := 2 ^ shift D B

theorem denom_bounds (hD : 0 < D) (hb : 0 < B) :
    0 < denominator D B ∧ denominator D B ≤ D := by sorry

theorem time_eq (D B : ℕ) :
    -((1:ℝ)/denominator D B) = unitTime D B := by sorry

theorem denom_fast {d b : ℕ → ℕ} (hd : Fast d) (hb : Fast b) :
    Fast (fun z => denominator (d z) (b z)) := by sorry

def address (N M d w D B a : ℕ) :=
  Nat.pair (request N M d w D 1 (denominator D B)) a

theorem address_fast {N M d w D B a : ℕ → ℕ}
    (hn : Fast N) (hm : Fast M) (hd : Fast d) (hw : Fast w)
    (hD : Fast D) (hb : Fast B) (ha : Fast a) :
    Fast (fun z => address (N z) (M z) (d z) (w z) (D z) (B z) (a z)) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Register Bus Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock for the requested coherent length is looked up once for the whole
band. Two constant wires feed the entire table. Every stage is a comparison
against a public index followed by a single multiplexed field transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits

abbrev Plan := ℕ → ℕ → Bool
def row (T : Plan) (i h : ℕ) : Bits h := fun j => T i j.val
def fee (w h : ℕ) := (1+7*w)+(1+3*h)
def count (w h M : ℕ) := 2+fee w h*(M+1)
def start (n w h i : ℕ) := n+2+fee w h*i
def gate (n w h i : ℕ) := start n w h i + (1+7*w)
def prev (n w h i j : ℕ) := if i = 0 then n else muxWord (gate n w h (i-1)) j
def stage (n w h : ℕ) (X : ℕ → ℕ) (T : Plan) (i : ℕ) :=
  concatAt (1+7*w) (compareRows (start n w h i) X (fixedWord n i))
    (muxRows (gate n w h i) (start n w h i + 7*w) (prev n w h i) (fun j => bitAddr n (T i j)))
def rows (n w h : ℕ) (X : ℕ → ℕ) (T : Plan) :=
  concatAt 2 firstPair (tile (fee w h) (stage n w h X T))
def word (n w h M : ℕ) := muxWord (gate n w h M)

theorem step (n w h i : ℕ) :
    start n w h (i+1) = gate n w h i + (1+3*h) := by sorry

theorem before (n w h M : ℕ) : Accepts (n+count w h M) h (word n w h M) := by sorry

theorem prev_safe (n w h i : ℕ) : Accepts (start n w h i) h (prev n w h i) := by sorry

section
variable {n w h M k : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool} {T : Plan}
theorem safe (hx : Accepts n w X) (h M : ℕ) (T : Plan) :
    Live n (count w h M) (rows n w h X T) := by sorry

theorem run_to (hx : Encodes v w X k) (hk : k ≤ M) (hm : M < 2^w)
    (hr : Runs n (count w h M) (rows n w h X T) v) :
    Reads v (word n w h M) (row T k h) := by sorry

end

def Indexed (T : ℕ → Plan) : Prop :=
  ∀ {i j : ℕ → ℕ}, Fast i → Fast j → Fast (fun q => T q (i q) (j q))

section
variable {n w h M i : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {T : ℕ → Plan}

theorem fee_fast (hw : Fast w) (hh : Fast h) : Fast (fun q => fee (w q) (h q)) := by sorry

theorem count_fast (hw : Fast w) (hh : Fast h) (hM : Fast M) :
    Fast (fun q => count (w q) (h q) (M q)) := by sorry

theorem start_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    Fast (fun q => start (n q) (w q) (h q) (i q)) := by sorry

theorem gate_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    Fast (fun q => gate (n q) (w q) (h q) (i q)) := by sorry

theorem word_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    TableBits (fun q => word (n q) (w q) (h q) (i q)) := by sorry

theorem prev_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i) :
    TableBits (fun q => prev (n q) (w q) (h q) (i q)) := by sorry

theorem stage_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hx : TableBits X)
    (ht : Indexed T) (hi : Fast i) :
    TableRows (fun q => stage (n q) (w q) (h q) (X q) (T q) (i q)) := by sorry

theorem rows_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hx : TableBits X)
    (ht : Indexed T) : TableRows (fun q => rows (n q) (w q) (h q) (X q) (T q)) := by sorry

end
end FourierSchur.RegisterBus.Clock

end
end

-- Register Loading
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical NAND controller for a routed slot. Two flag tests select
the clock and zero-fill both masks and all letter bits together. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.RegisterLoading
open Model SmallUniform A2TM EffectiveLibraryBits InteractionLayerWindow
open NandCompiler (join)
variable {n a b c h s w : ℕ} {X Y Z : ℕ → ℕ} {v : ℕ → Bool}

def conjunction (n a b i : ℕ) : Step :=
  if i = 0 then nand a b else nand n n

theorem conj_safe (ha : a < n) (hb : b < n) : Live n 2 (conjunction n a b) := by sorry

theorem conj_run (h : Runs n 2 (conjunction n a b) v) : v (n+1) = (v a && v b) := by sorry

def screen (n a : ℕ) (X : ℕ → ℕ) :=
  tile 2 (fun i => conjunction (n+2*i) a (X i))

def channel (n i : ℕ) := n+2*i+1

theorem screen_safe (ha : a < n) (hx : Accepts n w X) : Live n (2*w) (screen n a X) := by sorry

theorem channel_safe (n w : ℕ) : Accepts (n+2*w) w (channel n) := by sorry

theorem screen_run {x : Bits w} (hx : Reads v X x) (hr : Runs n (2*w) (screen n a X) v) :
    Reads v (channel n) (fun i => v a && x i) := by sorry

def count (w h : ℕ) := 2+(2+((1+3*w)+2*h))
def runRows (n w a b c : ℕ) (X Y Z : ℕ → ℕ) :=
  concatAt 2 (conjunction n a b)
    (concatAt 2 (conjunction (n+2) (n+1) c)
      (concatAt (1+3*w) (muxRows (n+2+2) (n+2+1) Y X)
        (screen (n+2+2+(1+3*w)) (n+1) Z)))
def bank (n w s : ℕ) :=
  let last := n+2+2+(1+3*w)
  joinAt (w+(1+s)) (joinAt w (muxWord (n+2+2)) (joinAt 1 (fun _ => n+2+1) (channel last)))
    (beyond s (channel last))

theorem safe (ha : a < n) (hb : b < n) (hc : c < n)
    (hx : Accepts n w X) (hy : Accepts n w Y) (hz : Accepts n h Z) :
    Live n (count w h) (runRows n w a b c X Y Z) := by sorry

theorem bank_safe (n w s h : ℕ) :
    Accepts (n+count w (s+h)) (w+(1+s)+h) (bank n w s) := by sorry

def out (A B C : Bool) (x y : Bits w) (z : Bits s) (u : Bits h) : Bits (w+(1+s)+h) :=
  let live := A && B
  let neg := live && C
  join (join (if neg then y else x) (join (fun _ => neg) (fun i => live && z i)))
    (fun i => live && u i)

theorem split_reads {x : Bits s} {y : Bits h} (h : Reads v X (join x y)) :
    Reads v X x ∧ Reads v (beyond s X) y := by sorry

theorem evaluate {x y : Bits w} {z : Bits s} {u : Bits h}
    (hx : Reads v X x) (hy : Reads v Y y) (hz : Reads v Z (join z u))
    (hr : Runs n (count w (s+h)) (runRows n w a b c X Y Z) v) :
    Reads v (bank n w s) (out (v a) (v b) (v c) x y z u) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Ordering Inverse Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Copy a flagged word from an addressed family, keeping the default all-zero
word when no flag is set. The same scan computes the presence bit. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open scoped Classical

variable {n m w : ℕ} {F : ℕ → ℕ} {Y : DataBank} {v : ℕ → Bool}

def mergeCount (m w : ℕ) := m + scanCost m (1+w)
def candidates (F : ℕ → ℕ) (Y : DataBank) (i : ℕ) := joinAt 1 (fun _ => F i) (Y i)
def mergeRows (n m w : ℕ) (F : ℕ → ℕ) (Y : DataBank) :=
  concatAt m (invertRows F) (scanRows (n+m) (1+w) (fun i => n+i) (candidates F Y))
def mergeOut (n m w : ℕ) := scanPrev (n+m) (1+w) m
def mergeFlag (n m w : ℕ) := mergeOut n m w 0
def mergeWord (n m w b : ℕ) := mergeOut n m w (1+b)

theorem merge_safe (hf : Accepts n m F) (hy : Available n m w Y) :
    Live n (mergeCount m w) (mergeRows n m w F Y) := by sorry

theorem merge_before (n m w : ℕ) :
    Accepts (n+mergeCount m w) (1+w) (mergeOut n m w) := by sorry

theorem merge_bit {b : ℕ} (hb : b < 1+w) {t : Bool}
    (h : Runs n (mergeCount m w) (mergeRows n m w F Y) v)
    (ht : ∀ i < m, v (F i) = true → v (candidates F Y i b) = t) :
    v (mergeOut n m w b) = if ∃ i < m, v (F i) = true then t else false := by sorry

theorem merge_flag (h : Runs n (mergeCount m w) (mergeRows n m w F Y) v) :
    v (mergeFlag n m w) = true ↔ ∃ i < m, v (F i) = true := by sorry

theorem merge_word {x : Bits w} (h : Runs n (mergeCount m w) (mergeRows n m w F Y) v)
    (hx : ∀ i < m, v (F i) = true → Reads v (Y i) x) :
    Reads v (mergeWord n m w) (if ∃ i < m, v (F i) = true then x else NandCompiler.zeros w) := by sorry

variable {l e g : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {U : ℕ → DataBank}
theorem mergeCount_fast (hm : Fast e) (hw : Fast g) :
    Fast (fun q => mergeCount (e q) (g q)) := by sorry

theorem mergeFlag_fast (hn : Fast l) (hm : Fast e) (hw : Fast g) :
    Fast (fun q => mergeFlag (l q) (e q) (g q)) := by sorry

theorem mergeWord_fast (hn : Fast l) (hm : Fast e) (hw : Fast g) :
    TableBits (fun q => mergeWord (l q) (e q) (g q)) := by sorry

theorem mergeRows_fast (hn : Fast l) (hm : Fast e) (hw : Fast g)
    (hf : TableBits T) (hy : BinaryBank U) :
    TableRows (fun q => mergeRows (l q) (e q) (g q) (T q) (U q)) := by sorry

end FourierSchur.OrderingInverse

end
end

-- Main Physical Rotate Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control PulseRoutePlace EffectiveLibraryBits
open EffectiveLibraryBinary (nat_lt)
open InteractionLayerNext (Printed)
open InteractionLayerNext.Slot (stack)
open InteractionLayerNext.Order (layout placed)
open SmallEraseTM (parameters)
open SmallUniform (binary_k)
open OriginalAlphabet (Rewire.uniform)
variable {a n m k : ℕ}

def route (a k i : ℕ) := if i < a then (i+k)%a else i

theorem route_fast {a k : ℕ → ℕ} (ha : Fast a) (hk : Fast k) :
    Fast (fun z : ℕ × ℕ => route (a z.1) (k z.1) z.2) := by sorry

theorem route_core (i : Fin (a+n)) :
    route a k i.val = (stack (spin a k) (Equiv.refl (Fin n)) i).val := by sorry

theorem route_full (h : a+n ≤ m) (i : Fin m) :
    route a k i.val = (padWires (stack (spin a k) (Equiv.refl (Fin n)))
      (m-(a+n)) (Nat.add_sub_of_le h) (Nat.add_sub_of_le h) i).val := by sorry

def mounted (k : ℕ) (h : a+n ≤ m) :=
  padWires (stack (spin a k) (Equiv.refl (Fin n))) (m-(a+n))
    (Nat.add_sub_of_le h) (Nat.add_sub_of_le h)

theorem print {T : ℕ → Σ n, Circuit n} (hp : Printed T)
    {a n k : ℕ → ℕ} (ha : Fast a) (hk : Fast k) (hw : ∀ i, a i + n i ≤ (T i).1) :
    Printed (fun i => ⟨(T i).1,relabel (mounted (k i) (hw i)) (T i).2⟩) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerGeneral (target multiplier)
open QueryPulseThreshold (threshold)
open InteractionLayerNext.Slot (stack)
open EffectiveLibraryBits
open SmallUniform (npow)
variable {J X : Type} [Fintype J] {V : ℕ → Σ n, Circuit n} {lib : Library}
  {N M d D G R L r t a w : ℕ} {δ : ℝ} {τ : J → Bits a}

theorem public_index {i n p q : ℕ → ℕ}
    (hi : Fast i) (hn : Fast n) (hp : Fast p) (hq : Fast q) (r : ℕ) :
    Fast (fun x => (i x + shift (q x) (p x ^ r)) % n x) := by sorry

theorem rescale (hl : 4 ≤ L) :
    let h := unitTime D (L^r);
    -1 ≤ h ∧ h ≤ 0 ∧ (D:ℝ) * |h| ≤ (L:ℝ)^(r+1) := by sorry

theorem recover [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hl : threshold target 1 (r+1) ≤ L) (hn : InteractionLayerGeneral.multiplier (r+1) * L ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hj : d ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hi : Installed V lib N M D G R δ)
    (ha : a ≤ L^t) (hf : 2*Nat.factorial (t+1) ≤ L)
    (hb : scriptBase ≤ L) (h24 : 2*Nat.factorial (3+1) ≤ L)
    (hτ : Function.Injective τ) (hc : ∀ j, magnitude τ j ≤ 1)
    (htime : ∀ j, (D:ℝ)*magnitude τ j ≤ (L:ℝ)^r)
    (x : Coeffs X J M d) (b : X × J → ℂ)
    (hu : Narrow w x)
    (hx : ∀ i, ‖bus τ (by omega : 1 ≤ d) b (RetainedRegisters.basis (fun _ => 0) x) i‖ ≤ 1) :
    Receipt V lib N M d D G δ (bus τ (by omega : 1 ≤ d) b (RetainedRegisters.basis (fun _ => 0) x))
      (bus τ (by omega) b (RetainedRegisters.basis (fun j => -magnitude τ j) x))
      (L^3 * credit M L (r+1) t a) (Real.exp (-((3:ℝ))*L)) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Lane
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A lane scans the cut positions on its dyadic path. Every comparison
reads the original length register. The last applicable table row wins. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

abbrev Field := ℕ → Bool
abbrev Walls := ℕ → ℕ
abbrev Values := ℕ → Field
def addr (n : ℕ) (u : Field) := fun j => bitAddr n (u j)
def prior (n w h i : ℕ) (u : Field) (j : ℕ) :=
  if i = 0 then addr n u j else word n w h (i-1) j

def tick (n w h : ℕ) (X : ℕ → ℕ) (Y : Walls) (T : Values) (u : Field) (i : ℕ) :=
  concatAt (1+7*w) (compareRows (start n w h i) (fixedWord n (Y i)) X)
    (muxRows (gate n w h i) (start n w h i+7*w) (addr n (T i)) (prior n w h i u))
def span (w h r : ℕ) := RegisterBus.Clock.count w h r + (1+3*h)
def mask (n w h r : ℕ) := n + RegisterBus.Clock.count w h r
def lane (n w h r c : ℕ) (X : ℕ → ℕ) (Y : Walls) (T : Values) (u : Field) :=
  concatAt (RegisterBus.Clock.count w h r)
    (concatAt 2 firstPair (tile (RegisterBus.Clock.fee w h) (tick n w h X Y T u)))
    (muxRows (mask n w h r) c (word n w h r) (addr n u))
def choose (k : ℕ) (Y : Walls) (T : Values) (u : Field) : ℕ → Field :=
  Nat.rec (motive:=fun _ => Field) u (fun i z => if Y i < k then T i else z)

theorem choose_more (k : ℕ) (Y : Walls) (T : Values) (u : Field) (i : ℕ) :
    choose k Y T u (i+1) = if Y i < k then T i else choose k Y T u i := by sorry

theorem addr_safe (n h : ℕ) (u : Field) : Accepts (n+2) h (addr n u) := by sorry

theorem prior_safe (n w h i : ℕ) (u : Field) :
    Accepts (start n w h i) h (prior n w h i u) := by sorry

section
variable {n w h r c k : ℕ} {X : ℕ → ℕ} {Y : Walls} {T : Values} {u : Field}
  {v : ℕ → Bool}
theorem lane_safe (hx : Accepts n w X) (hc : c < n)
    (h r : ℕ) (Y : Walls) (T : Values) (u : Field) :
    Live n (span w h r) (lane n w h r c X Y T u) := by sorry

theorem lane_before (n w h r : ℕ) :
    Accepts (n+span w h r) h (muxWord (mask n w h r)) := by sorry

def bits (h : ℕ) (f : Field) : Bits h := fun j => f j.val

theorem lane_run (hx : Encodes v w X k) (hk : k < 2^w) (hy : ∀ i ≤ r, Y i < 2^w)
    (hr : Runs n (span w h r) (lane n w h r c X Y T u) v) :
    Reads v (muxWord (mask n w h r))
      (if v c then bits h (choose k Y T u (r+1)) else bits h u) := by sorry

end
end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Loading Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Xor-load the two masks and the clocked word into a fresh or occupied
slot. The NAND scratch rows are uncomputed and the sentinel stays fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterLoading
open Model SmallUniform NandCompiler
variable {n s h w : ℕ}

def input (w s h : ℕ) := 1+(1+(1+(w+(w+(s+h)))))
def span (w s h : ℕ) := w+(1+s)+h
def raw (a b c : Bool) (x y : Bits w) (z : Bits s) (u : Bits h) : Bits (input w s h) :=
  join (fun _ => a) (join (fun _ => b) (join (fun _ => c) (join x (join y (join z u)))))
def start := beyond 1 (beyond 1 (beyond 1 id))
def steps (w s h : ℕ) := 1+count w (s+h)
def rows (w s h : ℕ) :=
  concatAt 1 (fun _ => fixedStep false)
    (runRows (input w s h+1) w 0 1 2 start (beyond w start) (beyond w (beyond w start)))
def outputs (w s h : ℕ) :=
  joinAt (span w s h) (bank (input w s h+1) w s) (fun _ => input w s h)

theorem rows_safe (w s h : ℕ) : Live (input w s h) (steps w s h) (rows w s h) := by sorry

theorem outputs_safe (w s h : ℕ) : Results (input w s h) (span w s h)
    (steps w s h) (outputs w s h) := by sorry

def space (w s h : ℕ) := flatWidth (input w s h) (span w s h) (steps w s h)
def circuit (w s h : ℕ) : Circuit (space w s h) := emitFlat (rows_safe w s h) (outputs_safe w s h)
def base (w s h : ℕ) := (straightBank (input w s h) (span w s h) (steps w s h)).input
def target (w s h : ℕ) := flatOut (input w s h) (span w s h) (steps w s h)
def temp (w s h : ℕ) := flatTemp (input w s h) (span w s h) (steps w s h)

theorem rows_run {a b c : Bool} {x y : Bits w} {z : Bits s} {u : Bits h} {v : ℕ → Bool}
    (hi : Reads v id (raw a b c x y z u)) (hr : Runs (input w s h) (steps w s h) (rows w s h) v) :
    Reads v (outputs w s h) (join (out a b c x y z u) (zeros 1)) := by sorry

theorem circuit_cost (w s h : ℕ) :
    (circuit w s h).length ≤ 12*steps w s h+(span w s h+1) := by sorry

theorem xor {a b c : Bool} {x y : Bits w} {z : Bits s} {u : Bits h}
    (d : Bits (space w s h)) (hi : ∀ i, d (base w s h i) = raw a b c x y z u i)
    (ht : ZeroOn (temp w s h) d) :
    ∃ e, run (circuit w s h) (ket d) = ket e ∧ run (dagger (circuit w s h)) (ket e) = ket d ∧
      Frame (target w s h) d e ∧
      ∀ i, e (target w s h i) =
        (d (target w s h i) ^^ join (out a b c x y z u) (zeros 1) i) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Ordering Inverse Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At each site merge all restored candidates. The group test is exact,
so a site contributes its prescribed letter precisely when active. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading.Rack
open A2TM EffectiveLibraryBits
open scoped Classical

variable {n w M : ℕ} {F : DataBank} {Y : ℕ → DataBank} {v : ℕ → Bool}

def sweepCount (M w : ℕ) := mergeCount (entryCount M) w * (2*M)
def sweepRows (n M w : ℕ) (F : DataBank) (Y : ℕ → DataBank) :=
  tile (mergeCount (entryCount M) w) fun i =>
    mergeRows (n+mergeCount (entryCount M) w*i) (entryCount M) w (fun k => F k i) (fun k => Y k i)
def sweepFlag (n M w i : ℕ) := mergeFlag (n+mergeCount (entryCount M) w*i) (entryCount M) w
def sweepWord (n M w i : ℕ) := mergeWord (n+mergeCount (entryCount M) w*i) (entryCount M) w

theorem sweep_safe (hf : Available n (entryCount M) (2*M) F)
    (hy : ∀ k < entryCount M, Available n (2*M) w (Y k)) :
    Live n (sweepCount M w) (sweepRows n M w F Y) := by sorry

theorem sweep_before (n M w : ℕ) :
    Accepts (n+sweepCount M w) (2*M) (sweepFlag n M w) ∧
    Available (n+sweepCount M w) (2*M) w (sweepWord n M w) := by sorry

theorem sweep_run {P : Prop} [Decidable P] {K : ℕ} {c : Bool} {x : Bits w}
    (h : Runs n (sweepCount M w) (sweepRows n M w F Y) v) (i : Fin (2*M))
    (hk : K ∈ QueryCapacity.buckets M)
    (ht : ∀ k < entryCount M,
      (v (F k i.val) = true ↔ P ∧ K = entryK M k ∧ c = entrySide k) ∧
      (v (F k i.val) = true → Reads v (Y k i.val) x)) :
    (v (sweepFlag n M w i.val) = true ↔ P) ∧
    Reads v (sweepWord n M w i.val) (if P then x else NandCompiler.zeros w) := by sorry

section
variable {l m g : ℕ → ℕ} {T : ℕ → DataBank} {U : ℕ → ℕ → DataBank}
theorem sweepCount_fast (hm : Fast m) (hw : Fast g) :
    Fast (fun q => sweepCount (m q) (g q)) := by sorry

theorem sweepFlag_fast (hn : Fast l) (hm : Fast m) (hw : Fast g) :
    TableBits (fun q => sweepFlag (l q) (m q) (g q)) := by sorry

theorem sweepWord_fast (hn : Fast l) (hm : Fast m) (hw : Fast g) :
    BinaryBank (fun q => sweepWord (l q) (m q) (g q)) := by sorry

theorem sweepRows_fast (hn : Fast l) (hm : Fast m) (hw : Fast g)
    (hf : BinaryBank T) (hy : ∀ {k : ℕ → ℕ}, Fast k → BinaryBank (fun q => U q (k q))) :
    TableRows (fun q => sweepRows (l q) (m q) (g q) (T q) (U q)) := by sorry

end

end FourierSchur.OrderingInverse

end
end

-- Main Physical Mounted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control QueryPhysical PulseRoutePlace EffectiveLibraryBits
open InteractionLayerNext (Printed)
open InteractionLayerNext.Slot (stack)
open SchurControl (store)
variable {J : Type} [Fintype J] {a m n k g : ℕ} {τ : J → Bits a}
    {lib : Library} {l : List ℕ} {c : Circuit m}

theorem defect (h : a+n ≤ m) (τ : J → Bits a) (k : ℕ) (c : Circuit m) (x y : J → Space n) :
    let ρ := fun j => τ j ∘ spin a k
    ‖run (relabel (mounted k h) c) (ReachPad h (store τ x)) - ReachPad h (store τ y)‖ =
      ‖run c (ReachPad h (store ρ x)) - ReachPad h (store ρ y)‖ := by sorry

def mountedList (T : ℕ → Σ n, Circuit n) (a n k : ℕ → ℕ)
    (h : ∀ i, a i + n i ≤ (T i).1) : ℕ → Σ m, Circuit m :=
  fun i => ⟨(T i).1,relabel (mounted (k i) (h i)) (T i).2⟩

theorem compiled {T : ℕ → Σ n, Circuit n} {a n k : ℕ → ℕ}
    (ht : Printed T) (ha : Fast a) (hk : Fast k) (h : ∀ i, a i + n i ≤ (T i).1) :
    let U := mountedList T a n k h
    Printed U ∧ ∀ i, (U i).2.length = (T i).2.length ∧
      (∀ (lib : Library) (g : ℕ) (l : List ℕ), Billed (Extended lib) (T i).2 g l →
        Billed (Extended lib) (U i).2 g l ∧
          Billed (Extended lib) (dagger (U i).2) g l.reverse) ∧
      ∀ (J : Type) [Fintype J] (τ : J → Bits (a i)) (x y : J → Space (n i)),
        let ρ := fun j => τ j ∘ spin (a i) (k i)
        let e := ‖run (T i).2 (ReachPad (h i) (store ρ x)) - ReachPad (h i) (store ρ y)‖
        let h' : a i+n i ≤ (U i).1 := h i
        ‖run (U i).2 (ReachPad h' (store τ x)) - ReachPad h' (store τ y)‖ = e ∧
        ‖run (dagger (U i).2) (ReachPad h' (store τ y)) - ReachPad h' (store τ x)‖ = e := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Public
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same circuit acts on all columns, including the vacuum, and all
admissible binary time words at once. The slot precision and the
analytic time budget use different fixed multiples of L. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerGeneral (target dilation analytic multiplier factor device sizeRate cost_device)
open QueryPulseThreshold (threshold)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {J X : Type} [Fintype J]
    {A C p δ : ℝ} {M d w D G R a t L : ℕ} {τ : J → Bits a}

def start (A C p : ℝ) (t : ℕ) :=
  max (max 88 (threshold target 1 (⌈p⌉₊+1)))
    (max (factor A (sizeRate C) (⌈p⌉₊+1)) (max (2*Nat.factorial (2*t+1)) ⌈scriptBase⌉₊))

def frequency (A C p : ℝ) (L : ℕ) := device A (sizeRate C) (⌈p⌉₊+1) L

theorem simultaneous (hl : start A C p t ≤ L)
    (hd : 1 ≤ d) (hj : d ≤ D) (hw : w ≤ D) (hm : M ≤ D^2) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hG : G ≤ frequency A C p L ^ t)
    (hi : Installed V lib (frequency A C p L) M D G R δ) (ha : a ≤ L^t)
    (hτ : Function.Injective τ) (hc : ∀ j, magnitude τ j ≤ 1)
    (htime : ∀ j, (D:ℝ)*magnitude τ j ≤ (L:ℝ)^p)
    (x : Coeffs X J M d) (z : X × J → ℂ)
    (hu : Narrow w x)
    (hx : ∀ i, ‖bus τ hd z (RetainedRegisters.basis (fun _ => 0) x) i‖ ≤ 1) :
    Exact V lib (frequency A C p L) M d D G δ (bus τ hd z (RetainedRegisters.basis (fun _ => 0) x))
      (bus τ hd z (RetainedRegisters.basis (fun j => -magnitude τ j) x))
      (M * L^total ⌈p⌉₊ t) (Real.exp (-A*L)) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Walls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At a fixed lane the boundaries are the ends of its dyadic blocks.
Duplicate ends and boundaries beyond M need no exceptional cases. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open InteractionLayerNext
open EffectiveLibraryBinary (nat_sub)
def nextEnd (x e : ℕ) := (x/2^e + 1)*2^e
def fence (M x j : ℕ) :=
  min M (if j = 0 then x else nextEnd x (min (j-1) (Nat.clog 2 M)))
def fork (x e : ℕ) := (2*(x/2^(e+1))+1)*2^e

theorem fence_fast {α : Type} [Data α] {M x j : α → ℕ} (hm : Fast M) (hx : Fast x) (hj : Fast j) :
    Fast (fun q => fence (M q) (x q) (j q)) := by sorry

theorem nextEnd_gt (x e : ℕ) : x < nextEnd x e := by sorry

theorem nextEnd_le (x : ℕ) : Monotone (nextEnd x) := by sorry

theorem fence_le (M x : ℕ) : Monotone (fence M x) := by sorry

theorem fork_end {x e : ℕ} (he : x < fork x e) : fork x e = nextEnd x e := by sorry

theorem choose_hit {Y : Walls} {k : ℕ} (hm : Monotone Y) (h : Y 0 < k)
    (T : Values) (u : Field) (r : ℕ) :
    ∃ j ≤ r, Y j < k ∧ (∀ i ≤ r, Y i < k → Y i ≤ Y j) ∧
      choose k Y T u (r+1) = T j := by sorry

theorem fence_choose {M k x : ℕ} (hk : k ≤ M) (u : Field) (f : ℕ → Field)
    (ha : x ≥ k → f k = u)
    (hb : ∀ l, x < l → l ≤ k → (∀ e < Nat.clog 2 M, fork x e < k → fork x e < l) →
      f l = f k) :
    choose k (fence M x) (fun j => f (fence M x j+1)) u (Nat.clog 2 M+1) = f k := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Channel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compare an interval width with a requested alphabet size. The live
flag is cleared by either strict comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Keys Fields fitsCard notices shifts parts)
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)
open BitCircuit (code)
open RegisterLoading (Carries)
variable {n m d j z w : ℕ} {v : ℕ → Bool} {X Y A : DataBank} {P L U : ℕ → ℕ}

def testFee (w : ℕ) := (1+7*w)+((1+7*w)+(4+4))
def testAfter (n w : ℕ) := n+(1+7*w)+(1+7*w)
def testOut (n w : ℕ) := testAfter n w+4+3

def testRows (n z w j c : ℕ) (X : ℕ → ℕ) :=
  let u := 1+7*w
  let p := testAfter n w
  concatAt u (compareRows n X (fixedWord z j))
    (concatAt u (compareRows (n+u) (fixedWord z j) X)
      (concatAt 4 (selectBody p z c (n+7*w))
        (selectBody (p+4) z (p+3) (n+u+7*w))))

theorem test_safe {c : ℕ} (hz : z+2 ≤ n) (hc : c < n) (hp : Accepts n w P)
    (j : ℕ) : Live n (testFee w) (testRows n z w j c P) := by sorry

theorem test_before (n w : ℕ) : testOut n w < n+testFee w := by sorry

theorem test_run {c : ℕ} {x : BitVec w} (hz : FixedPair v z) (hx : Stores v P x)
    (hj : j < 2^w) (hr : Runs n (testFee w) (testRows n z w j c P) v) :
    v (testOut n w) = (v c && InteractionLayerRoute.same x (BitVec.ofNat w j)) := by sorry

def fee (w : ℕ) := diffFee w + testFee w
def checks (n z w j c : ℕ) (L U : ℕ → ℕ) :=
  concatAt (diffFee w) (diffRows n z w U L)
    (testRows (n+diffFee w) z w j c (diffWord n w))

theorem checks_safe {c : ℕ} (hz : z+2 ≤ n) (hc : c < n) (hl : Accepts n w L)
    (hu : Accepts n w U) (j : ℕ) : Live n (fee w) (checks n z w j c L U) := by sorry

theorem checks_run {c : ℕ} (hz : FixedPair v z) (p : Fields d)
    (hc : v c = p.1) (hl : Stores v L p.2.1) (hu : Stores v U p.2.2)
    (hj : j ≤ d) (hr : Runs n (fee (bits d)) (checks n z (bits d) j c L U) v) :
    v (testOut (n+diffFee (bits d)) (bits d)) = fitsCard j p := by sorry

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Loading Site
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Real lane instructions, including the arm number and the live flag,
come from wires. The index, side and sign may depend coherently on the
length register. No compile-time list of active sites is used. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Instruction chooseKey)
open InteractionLayerFlag (stepCount stepOut wideRows wide_safe wide_run step_before)
open QueryKey (bits keyBits)
open BitCircuit (code)
variable {n z m d : ℕ} {P L U : ℕ → ℕ} {v : ℕ → Bool}

def head (m : ℕ) := Nat.clog 2 (m+1)
def field (z m d : ℕ) (P L U : ℕ → ℕ) :=
  joinAt (1+head m) (joinAt 1 (fun _ => z+1) P) (joinAt (bits d) L U)
def fee (m d : ℕ) := stepCount (bits d) + (2+(1+3*keyBits m d))
def rows (n z m d i : ℕ) (P L U : ℕ → ℕ) :=
  let t := n+stepCount (bits d)
  concatAt (stepCount (bits d)) (wideRows n z (bits d) L U)
    (concatAt 2 (conjunction t (P (head m)) (stepOut n (bits d)))
      (muxRows (t+2) (t+1) (field z m d P L U)
        (rawWord z m d i false (fun _ => z) (fun _ => z))))
def cell (n m d : ℕ) (P : ℕ → ℕ) :=
  joinAt (keyBits m d) (muxWord (n+stepCount (bits d)+2)) (fun _ => P (head m+1))

theorem safe (hz : z+2 ≤ n) (hp : Accepts n (head m+3) P) (hl : Accepts n (bits d) L)
    (hu : Accepts n (bits d) U) (i : ℕ) : Live n (fee m d) (rows n z m d i P L U) := by sorry

theorem before (hp : Accepts n (head m+3) P) (d : ℕ) :
    Accepts (n+fee m d) (keyBits m d+1) (cell n m d P) := by sorry

theorem read {l h : BitVec (bits d)} {a : Instruction m} (hz : FixedPair v z)
    (hp : Reads v P (code a)) (hl : Stores v L l) (hu : Stores v U h)
    (x : BitVec (bits d)) (i : Fin m) (hr : Runs n (fee m d) (rows n z m d i.val P L U) v) :
    let k := chooseKey d i (a,x,l,h)
    Reads v (cell n m d P) (code (RectMark.addr k.1,k.2)) := by sorry

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Rotor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The address printer is total even on malformed requests. On the
admissible domain it has precisely the desired action on the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext PulseRoutePlace EffectiveLibraryBits
open CircuitPrinter (step)
open SchurControl (store)
variable {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library}
    {N M d D B a n m k : ℕ} {H ε : ℝ} {v : Σ n, Circuit n} {l : List ℕ}
    {J : Type} [Fintype J] {τ : J → Bits a}

def axes (a k m : ℕ) : Equiv.Perm (Fin m) :=
  mounted (a:=min a m) (n:=0) k (by simp)

def rotor (a k : ℕ) (v : Σ n, Circuit n) : Σ n, Circuit n :=
  ⟨v.1,relabel (axes a k v.1) v.2⟩

theorem axes_eq (h : a+n ≤ m) : axes a k m = mounted k h := by sorry

theorem rotor_print {a k : ℕ → ℕ} (hv : Printed V) (ha : Fast a) (hk : Fast k) :
    Printed (fun i => rotor (a i) (k i) (V i)) := by sorry

theorem rotor_trace (h : Trace V lib N M d D B H v l) (a k : ℕ) :
    Trace V lib N M d D B H (rotor a k v) l := by sorry

theorem rotor_step (τ : J → Bits a) (k : ℕ) (x y : J → Space n)
    (h : let ρ := fun j => τ j ∘ spin a k
         step v (store ρ x) (store ρ y) ε) :
    step (rotor a k v) (store τ x) (store τ y) ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerShare (Positive)
open QuerySegmentsTargets (Coeff)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {J : Type} [Fintype J]
    {A C p δ : ℝ} {M d w D G R a t L : ℕ} {τ : J → Bits a}

/-- Every digital word in the promised interval is present, including the
integer bit, the all-zero word and arbitrary allowed precision. -/
abbrev Words (a D L : ℕ) (p : ℝ) :=
  {j : Bits a // magnitude id j ≤ 1 ∧ (D:ℝ)*magnitude id j ≤ (L:ℝ)^p}

def bits (a D L : ℕ) (p : ℝ) (j : Words a D L p) : Bits a := j.val

abbrev Raw (J : Type) (M d : ℕ) :=
  (J → ℂ) × (∀ k : Positive M, Coeff J k.val.val d)

def vector (τ : J → Bits a) (hd : 1 ≤ d) (f : J → ℝ) (q : Raw J M d) :=
  bus τ hd (fun z : Unit × J => q.1 z.2)
    (RetainedRegisters.basis (M:=M) (d:=d) f (fun k _ => q.2 k)) ()

abbrev Data (τ : J → Bits a) (hd : 1 ≤ d) (M w : ℕ) :=
  {q : Raw J M d // (∀ (k : Positive M) (j : J) (u : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width u.1.val → q.2 k j u = 0) ∧
    ‖vector τ hd (fun _ => 0) q‖ ≤ 1}

def allInputs (τ : J → Bits a) (hd : 1 ≤ d) (M w : ℕ) (f : J → ℝ)
    (q : Data τ hd M w) := vector τ hd f q.val

theorem binary_all (hl : start A C p t ≤ L)
    (hd : 1 ≤ d) (hj : d ≤ D) (hw : w ≤ D) (hm : M ≤ D^2) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hG : G ≤ frequency A C p L ^ t)
    (hi : 0 < M → 2 ≤ d → Installed V lib (frequency A C p L) M D G R δ) (ha : a ≤ L^t) :
    let τ := bits a D L p
    Exact V lib (frequency A C p L) M d D G δ (allInputs τ hd M w (fun _ => 0))
      (allInputs τ hd M w (fun j => -magnitude τ j))
      (M * L^total ⌈p⌉₊ t) (Real.exp (-A*L)) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Register Bus Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The alphabet test reads an arm bit from the coherent input,
so a single printed sweep can act on all lengths at once. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open InteractionLayerFlag (answer Holds count output sampleGate)
open DiscreteGaussianPrint (emit emit_bounds emit_uniform)
open RowRecursionPrint (latched xor_run)
open SmallEraseTM (parameters)
open NandCompiler (ket join zeros right left join_right join_left)
open QuerySegments (sample)
open Transport (cis)

def size (d k : ℕ) := count d k + 4
def port (n d k : ℕ) := n + count d k + 3
def body (n d k a : ℕ) (X : ℕ → ℕ) :=
  concatAt (count d k) (InteractionLayerFlag.rows n d k true X)
    (selectBody (n+count d k) (output n d k) n a)

def work (d k : ℕ) := size d k + 1
abbrev scratch (d k : ℕ) := 1 + work d k
abbrev room (n d k : ℕ) := n + scratch d k

theorem port_lt (n d k : ℕ) : port n d k < n + size d k := by sorry

section
variable {n d k a : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool} {x : Bits n} {j : Fin d}

theorem live (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (ha : a < n) :
    Live n (size d k) (body n d k a X) := by sorry

theorem output_value (hx : Encodes v (Nat.clog 2 d) X j.val)
    (h : Runs n (size d k) (body n d k a X) v) :
    v (port n d k) = answer k (v a) j := by sorry

def oracle (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Fin n) :
    Circuit (room n d k) :=
  emit (Nat.lt_succ_self _) (live hx k a.isLt) (port_lt _ _ _)

theorem oracle_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a : Fin n) :
    run (oracle hx k a) (ket (join x (zeros (scratch d k)))) =
      ket (latched x (answer k (x a) j) (work d k)) := by sorry

def mark (n d k : ℕ) : Fin (room n d k) := right n _ (left 1 (work d k) 0)

def phase (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Fin n) (p : Fin 3)
    (neg : Bool) : Circuit (room n d k) :=
  oracle hx k a ++ [sampleGate (mark n d k) p neg] ++ dagger (oracle hx k a)

theorem phase_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a : Fin n) (p : Fin 3) (neg : Bool) :
    run (phase hx k a p neg) (ket (join x (zeros (scratch d k)))) =
      (if answer k (x a) j then cis (if neg then -sample p else sample p) else 1) •
        ket (join x (zeros (scratch d k))) := by sorry

theorem phase_length (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Fin n)
    (p : Fin 3) (neg : Bool) :
    4*size d k+3 ≤ (phase hx k a p neg).length ∧
      (phase hx k a p neg).length ≤ 24*size d k+3 := by sorry

end

section
variable {n d k i : ℕ → ℕ} {a : ∀ q, Fin (n q)} {X : ℕ → ℕ → ℕ}
  {p : ℕ → Fin 3} {neg : ℕ → Bool}

theorem size_fast (hd : Fast d) (hk : Fast k) : Fast (fun q => size (d q) (k q)) := by sorry

theorem work_fast (hd : Fast d) (hk : Fast k) : Fast (fun q => work (d q) (k q)) := by sorry

theorem room_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => room (n q) (d q) (k q)) := by sorry

theorem body_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) (hi : Fast i)
    (hx : TableBits X) :
    TableRows (fun q => body (n q) (d q) (k q) (i q) (X q)) := by sorry

theorem oracle_uniform (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast (fun q => (a q).val))
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q)) :
    Uniform parameters (fun q => room (n q) (d q) (k q)) (fun q => oracle (hx q) (k q) (a q)) := by sorry

theorem phase_uniform (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast (fun q => (a q).val))
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q))
    (hp : Fast (fun q => (p q).val)) (hneg : Fast neg) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => phase (hx q) (k q) (a q) (p q) (neg q)) := by sorry

end
end FourierSchur.RegisterBus

end
end

-- Circuit Printer Push
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounded binary stack, one bit per surviving node. The transducer
stores the next height in unary and a word of at most that height. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open EffectiveLibraryTime Polynomial
def push (ok bit : ℕ → Bool) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i z => if ok i then Nat.bit (bit i) z else z)

theorem push_nil (ok bit : ℕ → Bool) : push ok bit 0 = 0 := by sorry

theorem push_more (ok bit : ℕ → Bool) (i : ℕ) : push ok bit (i+1) =
    if ok i then Nat.bit (bit i) (push ok bit i) else push ok bit i := by sorry

theorem push_bound (ok bit : ℕ → Bool) (i : ℕ) : push ok bit i < 2^i := by sorry

variable {α : Type} [Data α] {n : α → ℕ} {z : α → Bool} {x : α → ℕ}
theorem bit_fast_aux (hb : Fast z) (hx : Fast x) :
    Fast (fun a => Nat.bit (z a) (x a)) := by sorry

def advance (ok bit : α → ℕ → Bool) (v : α × Ix × ℕ) : α × Ix × ℕ :=
  (v.1,⟨v.2.1.val+1⟩,if ok v.1 v.2.1.val then Nat.bit (bit v.1 v.2.1.val) v.2.2 else v.2.2)

omit [Data α] in
theorem advance_apply (ok bit : α → ℕ → Bool) (a : α) (j : ℕ) :
    (advance ok bit)^[j] (a,⟨0⟩,0) = (a,⟨j⟩,push (ok a) (bit a) j) := by sorry

theorem push_fast (hn : Small n) (ok bit : α → ℕ → Bool)
    (ho : Fast (fun z : α × Ix => ok z.1 z.2.val))
    (hb : Fast (fun z : α × Ix => bit z.1 z.2.val)) :
    Fast (fun a => push (ok a) (bit a) (n a)) := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Notice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Access to a bank of arbitrary scan keys, conditional only on the
semantic invariant that decoding and re-encoding each raw key is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Keys Fields fitsCard notices shifts parts)
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)

open RegisterLoading (Carries)
variable {n m d j z w : ℕ} {v : ℕ → Bool} {X Y A : DataBank} {P L U : ℕ → ℕ}

open InteractionLayerEvolve (decodeKey)

def lower (m : ℕ) (P : ℕ → ℕ) := beyond (1+Nat.clog 2 (m+1)) P
def upper (m d : ℕ) (P : ℕ → ℕ) := beyond (bits d) (lower m P)

theorem key_safe (hp : Accepts n (keyBits m d+1) P) :
    P 0 < n ∧ Accepts n (bits d) (lower m P) ∧ Accepts n (bits d) (upper m d P) := by sorry

theorem raw_reads {a : QueryKey.Raw m d} (hp : Reads v P (BitCircuit.code (RectMark.addr a))) :
    Reads v P (BitCircuit.code a) := by sorry

theorem key_reads {x : Keys m d} (i : Fin m) (hp : Reads v P (BitCircuit.code (x i)))
    (hx : RectMark.addr (decodeKey m d (x i).1) = (x i).1) :
    v (P 0) = (parts d x i).1 ∧ Stores v (lower m P) (parts d x i).2.1 ∧
      Stores v (upper m d P) (parts d x i).2.2 := by sorry

def noticeCount (m d : ℕ) := 2+fee (bits d)*m
def noticeBank (n d : ℕ) (P : ℕ → ℕ) :=
  fun i => joinAt 1 (fun _ => testOut (n+2+fee (bits d)*i+diffFee (bits d)) (bits d))
    (fun _ => P i)

def noticeRows (n m d j : ℕ) (X : DataBank) :=
  concatAt 2 firstPair (tile (fee (bits d)) fun i =>
    checks (n+2+fee (bits d)*i) n (bits d) j (X i 0) (lower m (X i)) (upper m d (X i)))

theorem notice_safe (hx : Available n m (keyBits m d+1) X) (j : ℕ) :
    Live n (noticeCount m d) (noticeRows n m d j X) := by sorry

theorem notice_before (hp : Accepts n m P) (d : ℕ) :
    Available (n+noticeCount m d) m 2 (noticeBank n d P) := by sorry

theorem notice_run {x : Keys m d} {neg : Fin m → Bool}
    (hx : ∀ i : Fin m, Reads v (X i.val) (BitCircuit.code (x i)))
    (ha : ∀ i, RectMark.addr (decodeKey m d (x i).1) = (x i).1)
    (hp : ∀ i : Fin m, v (P i.val) = neg i)
    (hj : j ≤ d)
    (hr : Runs n (noticeCount m d) (noticeRows n m d j X) v) :
    Carries v (noticeBank n d P) (notices d j neg x) := by sorry

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Bus Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical row of arm-controlled phases. Both arm choices and
letters are read coherently in the canonical input order. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open InteractionLayerFlag (answer Holds address address_safe slot)
open OriginalAlphabet
open InteractionLayerNext (Printed Trace)
open SmallEraseTM (parameters)
open NandCompiler (ket join zeros right left join_right join_left)
open QuerySegments (sample)
open Transport (cis)
open BitCircuit (code)

abbrev input (n m d : ℕ) := n+m + m*Nat.clog 2 d
abbrev bank (n m d k : ℕ) := room (input n m d) d k

section
variable {n m d k : ℕ}

def bits (tag : Bits n) (a : Bits m) (x : Fin m → Fin d) : Bits (input n m d) :=
  join (join tag a)
    ((GridTensorCore.read (Hot.rows m (Nat.clog 2 d))).symm fun i => code (x i))

def arm (n d : ℕ) (i : Fin m) : Fin (input n m d) :=
  left (n+m) _ (right n m i)

theorem arm_at (tag : Bits n) (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :
    bits tag a x (arm n d i) = a i := by sorry

theorem holds (tag : Bits n) (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :
    Holds (address_safe (n+m) d i) (bits tag a x) (x i) := by sorry

def sign (M : ℕ) (back : Bool) (i : ℕ) :=
  if back then decide (i < M) else !(decide (i < M))

def entry (hm : 0 < m) (n d k M : ℕ) (p : Fin 3) (back : Bool) (i : ℕ) :
    Circuit (bank n m d k) :=
  phase (address_safe (n+m) d (slot hm i)) k (arm n d (slot hm i)) p (sign M back i)

def sweep (hm : 0 < m) (n d k M : ℕ) (p : Fin 3) (back : Bool) : Circuit (bank n m d k) :=
  (List.range m).flatMap (entry hm n d k M p back)

def factor (k M : ℕ) (p : Fin 3) (back : Bool) (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :=
  if answer k (a i) (x i) then cis (if sign M back i.val then -sample p else sample p) else 1

theorem entry_run (hm : 0 < m) (k M : ℕ) (p : Fin 3) (back : Bool) (tag : Bits n)
    (a : Bits m) (x : Fin m → Fin d) (i : Fin m) :
    run (entry hm n d k M p back i.val) (ket (join (bits tag a x) (zeros (scratch d k)))) =
      factor k M p back a x i • ket (join (bits tag a x) (zeros (scratch d k))) := by sorry

theorem sweep_run (hm : 0 < m) (k M : ℕ) (p : Fin 3) (back : Bool) (tag : Bits n)
    (a : Bits m) (x : Fin m → Fin d) :
    run (sweep hm n d k M p back) (ket (join (bits tag a x) (zeros (scratch d k)))) =
      (∏ i, factor k M p back a x i) • ket (join (bits tag a x) (zeros (scratch d k))) := by sorry

theorem sweep_length (hm : 0 < m) (n d k M : ℕ) (p : Fin 3) (back : Bool) :
    m*(4*size d k+3) ≤ (sweep hm n d k M p back).length ∧
      (sweep hm n d k M p back).length ≤ m*(24*size d k+3) := by sorry

theorem sweep_cost (hm : 0 < m) (n : ℕ) (hk : k ≤ Nat.clog 2 d) (M : ℕ)
    (p : Fin 3) (back : Bool) :
    (sweep hm n d k M p back).length + scratch d k ≤ m*(384*InteractionLayerWire.phaseRate d+3) := by sorry

end
section
variable {n m d k M i : ℕ → ℕ} {back : ℕ → Bool} {p : ℕ → Fin 3}

theorem input_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) :
    Fast (fun q => input (n q) (m q) (d q)) := by sorry

theorem bank_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => bank (n q) (m q) (d q) (k q)) := by sorry

theorem entry_uniform (hm : ∀ q, 0 < m q) (hn : Fast n) (hw : Fast m)
    (hd : Fast d) (hk : Fast k) (hM : Fast M) (hp : Fast (fun q => (p q).val))
    (hb : Fast back) (hi : Fast i) :
    Uniform parameters (fun q => bank (n q) (m q) (d q) (k q))
      (fun q => entry (hm q) (n q) (d q) (k q) (M q) (p q) (back q) (i q)) := by sorry

theorem sweep_uniform (hm : ∀ q, 0 < m q) (hn : Fast n) (hw : Fast m)
    (hd : Fast d) (hk : Fast k) (hM : Fast M) (hp : Fast (fun q => (p q).val))
    (hb : Fast back) :
    Uniform parameters (fun q => bank (n q) (m q) (d q) (k q))
      (fun q => sweep (hm q) (n q) (d q) (k q) (M q) (p q) (back q)) := by sorry

theorem sweep_printed (hm : ∀ q, 0 < m q) (hn : Fast n) (hw : Fast m)
    (hd : Fast d) (hk : Fast k) (hM : Fast M) (hp : Fast (fun q => (p q).val))
    (hb : Fast back) :
    Printed (fun q => ⟨bank (n q) (m q) (d q) (k q),
      sweep (hm q) (n q) (d q) (k q) (M q) (p q) (back q)⟩) := by sorry

end
end FourierSchur.RegisterBus

end
end

-- Circuit Printer Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary stack per requested output bit suffices to calculate
a clipped ancestor instruction. Missing frames decode to the idle word. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open ExactPanel
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
def frame (M x : ℕ) (b : Bool) (e : ℕ) : Code :=
  (InteractionLayerPanel.offset M b (2*(x/2^(e+1))*2^e),true,
    decide (x/2^e=2*(x/2^(e+1))+1) ^^ b,false)

theorem stack_nil (M k x : ℕ) (b : Bool) (d : ℕ) : stack M k x b 0 d = empty M := by sorry

theorem stack_more (M k x : ℕ) (b : Bool) (n d : ℕ) :
    stack M k x b (n+1) d = if fork x n < k then
      if d=0 then frame M x b n else stack M k x b n (d-1)
    else stack M k x b n d := by sorry

theorem stack_bit (M k x : ℕ) (b : Bool) (f : Code → Bool) (n d : ℕ) :
    f (stack M k x b n d) =
      ((push (fun e => decide (fork x e < k))
        (fun e => f (frame M x b e) ^^ f (empty M)) n).testBit d ^^ f (empty M)) := by sorry

def atBit (h j : ℕ) (z : Code) : Bool :=
  if j < h then z.1.testBit j
  else if j = h then z.2.1 else if j = h+1 then z.2.2.1 else z.2.2.2

variable {α : Type} [Data α] {M k x n d h j : α → ℕ} {b : α → Bool} {z : α → Code}

theorem atBit_fast (hh : Fast h) (hj : Fast j) (hz : Fast z) :
    Fast (fun q => atBit (h q) (j q) (z q)) := by sorry

theorem empty_fast (hm : Fast M) : Fast (fun q => empty (M q)) := by sorry

theorem fork_fast (hx : Fast x) (hn : Small n) :
    Fast (fun q => fork (x q) (n q)) := by sorry

theorem frame_fast (hm : Fast M) (hx : Fast x) (hb : Fast b) (hn : Small n) :
    Fast (fun q => frame (M q) (x q) (b q) (n q)) := by sorry

theorem stack_fast (hm : Fast M) (hk : Fast k) (hx : Fast x) (hb : Fast b)
    (hn : Small n) (hd : Fast d) (hh : Fast h) (hj : Fast j) :
    Fast (fun q => atBit (h q) (j q) (stack (M q) (k q) (x q) (b q) (n q) (d q))) := by sorry

theorem eval_fast (hm : Fast M) (hk : Fast k) (hx : Fast x) (hb : Fast b)
    (hn : Small n) (hd : Fast d) (hh : Fast h) (hj : Fast j) :
    Fast (fun q => atBit (h q) (j q) (eval (M q) (k q) (x q) (b q) (n q) (d q))) := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unconditional forward and backward alphabet shifts on a bank of sites.
The inverse uses a ripple adder. Bits above the physical digit width
can be discarded once the lower endpoint sum fits the large alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerRoute (Keys Fields fitsCard notices shifts parts)
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)

open RegisterLoading (Carries)
variable {n m d j z w : ℕ} {v : ℕ → Bool} {X Y A : DataBank} {P L U : ℕ → ℕ}

open InteractionLayerEvolve (decodeKey)
def shiftCount (m d : ℕ) := 2+diffFee (bits d)*m
def shiftBank (n d : ℕ) := fun i => diffWord (n+2+diffFee (bits d)*i) (bits d)
def shiftRows (n m d : ℕ) (X Y : DataBank) :=
  concatAt 2 firstPair (tile (diffFee (bits d)) fun i =>
    diffRows (n+2+diffFee (bits d)*i) n (bits d) (letter n d (Y i)) (lower m (X i)))

theorem shift_safe (hx : Available n m (keyBits m d+1) X)
    (hy : Available n m (Nat.clog 2 d) Y) :
    Live n (shiftCount m d) (shiftRows n m d X Y) := by sorry

theorem shift_before (n m d : ℕ) :
    Available (n+shiftCount m d) m (bits d) (shiftBank n d) := by sorry

theorem shift_run {x : Keys m d} {y : Fin m → Fin d}
    (hx : ∀ i : Fin m, Reads v (X i.val) (BitCircuit.code (x i)))
    (ha : ∀ i, RectMark.addr (decodeKey m d (x i).1) = (x i).1)
    (hy : ∀ i : Fin m, Encodes v (Nat.clog 2 d) (Y i.val) (y i).val)
    (hr : Runs n (shiftCount m d) (shiftRows n m d X Y) v) :
    Carries v (shiftBank n d) (shifts x y) := by sorry

def restoreCount (m d : ℕ) := 2+sumFee (bits d)*m
def restoreBank (n d : ℕ) := fun i => sumWord (n+2+sumFee (bits d)*i)
def restoreRows (n m d j : ℕ) (X Y : DataBank) :=
  concatAt 2 firstPair (tile (sumFee (bits d)) fun i =>
    sumRows (n+2+sumFee (bits d)*i) (letter n j (Y i)) (lower m (X i)))

theorem restore_safe (hx : Available n m (keyBits m d+1) X)
    (hy : Available n m (Nat.clog 2 j) Y) :
    Live n (restoreCount m d) (restoreRows n m d j X Y) := by sorry

theorem restore_before (n m d : ℕ) :
    Available (n+restoreCount m d) m (Nat.clog 2 d) (restoreBank n d) := by sorry

theorem restore_run {x : Keys m d} {y : Fin m → Fin j} {a : Fin m → Fin d}
    (hx : ∀ i : Fin m, Reads v (X i.val) (BitCircuit.code (x i)))
    (ha : ∀ i, RectMark.addr (decodeKey m d (x i).1) = (x i).1)
    (hy : ∀ i : Fin m, Encodes v (Nat.clog 2 j) (Y i.val) (y i).val)
    (he : ∀ i, (y i).val+(parts d x i).2.1.toNat = (a i).val)
    (hr : Runs n (restoreCount m d) (restoreRows n m d j X Y) v) :
    ∀ i : Fin m, Encodes v (Nat.clog 2 d) (restoreBank n d i.val) (a i).val := by sorry

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Loading Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On an idle key retain the original letter with one extra possible
value. On a live key retain only the sentinel d. This is the spectator
of the cut isometry, not an extra copy of the transformed data. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow
open BitCircuit (code)
open QueryKey (idle keyBits Static Layer)
open InteractionLayerEvolve (fiber idleLetter decoded_idle decode_site)
open InteractionLayerRoute (Keys)
open CircuitPrinter.Channel (key_reads key_safe)
open QueryCutLevel (Level)

variable {n z m d M : ℕ} {A X : DataBank} {v : ℕ → Bool}

def keepCost (d : ℕ) := 1+3*Nat.clog 2 (d+1)
def keepRows (n z d : ℕ) (A X : DataBank) :=
  tile (keepCost d) (fun i => muxRows (n+keepCost d*i) (A i 0)
    (fixedWord z d) (zeroHigh z (Nat.clog 2 d) (X i)))
def keepBank (n d : ℕ) (i : ℕ) := muxWord (n+keepCost d*i)

theorem keep_safe (hz : z+2 ≤ n) (ha : Available n m (keyBits m d+1) A)
    (hx : Available n m (Nat.clog 2 d) X) :
    Live n (keepCost d*m) (keepRows n z d A X) := by sorry

theorem keep_before (n m d : ℕ) :
    Available (n+keepCost d*m) m (Nat.clog 2 (d+1)) (keepBank n d) := by sorry

theorem cast_read {x : Fin d} {Y : ℕ → ℕ} (hz : FixedPair v z) (hx : Reads v Y (code x)) :
    Reads v (zeroHigh z (Nat.clog 2 d) Y) (code x.castSucc) := by sorry

theorem keep_run {S : Type} [Fintype S] [DecidableEq S] {e : Fin (2*M) ≃ S}
    {rs : Layer S d} {x : S → Fin d} {q : Keys (2*M) d}
    (hl : Level m rs) (hs : Static rs) (hf : fiber e rs m q x)
    (hz : FixedPair v z) (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (q i)))
    (hx : ∀ i : Fin (2*M), Reads v (X i.val) (code (x (e i))))
    (hr : Runs n (keepCost d*(2*M)) (keepRows n z d A X) v) (i : Fin (2*M)) :
    Reads v (keepBank n d i.val) (code (idleLetter e q x i)) := by sorry

section
open A2TM EffectiveLibraryBits
variable {n z d : ℕ → ℕ} {A X : ℕ → DataBank}

theorem keepCost_fast (hd : Fast d) : Fast (fun q => keepCost (d q)) := by sorry

theorem keepBank_fast (hn : Fast n) (hd : Fast d) :
    BinaryBank (fun q => keepBank (n q) (d q)) := by sorry

theorem keepRows_fast (hn : Fast n) (hz : Fast z) (hd : Fast d)
    (ha : BinaryBank A) (hx : BinaryBank X) :
    TableRows (fun q => keepRows (n q) (z q) (d q) (A q) (X q)) := by sorry

end
end FourierSchur.RegisterLoading.Site

end
end

-- Register Bus Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same phase circuit on a superposition of all lengths, with the
zero component bypassed by its empty arms. Every work bit is restored. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RegisterBus
open Model
open InteractionLayerCommonPhase (Exact Arms Rows factors)
open InteractionLayerShare (ordering Positive FullFamily widened collect)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open QuerySegmentsLayer (Full)
open InteractionLayerWire (phase_apply field)
open PrefixCoordinates (β)
open NandCompiler (ket join zeros clean_ket)
open AlphabetMask (Pair)
open QuerySegments (sample)
open ModeDecomposition (rotation)
open SmallCycleControl (registers off off_injective)
open InteractionLayerNext (Printed Trace)

variable {M d n k m : ℕ} {X : Type}

def angle (p : Fin 3) (back : Bool) := if back then -sample p else sample p

theorem sign_at (i : Fin (2*M)) (back : Bool) :
    sign M back i.val = ((ordering M i).1 ^^ back) := by sorry

def word (hd : 1 ≤ d) (l : Positive M) (u : Pair l.val.val d) :=
  widened hd l.val u ∘ ordering M

theorem product (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M} (he : Exact xs a)
    (k : ℕ) (p : Fin 3) (back : Bool) (l : Positive M) (u : Pair l.val.val d) :
    (∏ i, factor k M p back (a l) (word hd l u) i) =
    ∏ s, InteractionLayerWire.site (xs l) k (angle p back) s ((β l.val.val d).symm u) := by sorry

def frame (hd : 1 ≤ d) (a : Arms M) (tag : Bits n) (l : Positive M) (v : Full l.val.val d) :
    Space (input n (2*M) d) :=
  ∑ u : Pair l.val.val d, v ((β l.val.val d).symm u) • ket (bits tag (a l) (word hd l u))

def packed (hd : 1 ≤ d) (a : Arms M) (tag : X × Positive M → Bits n) (x : FullFamily M d X)
    (i : X × Positive M) := frame hd a (tag i) i.2 (x i.2 i.1)

theorem frame_run (hm : 0 < M) (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M}
    (he : Exact xs a) (l : Positive M) (hc : Cuts (xs l)) (hl : Level k (xs l))
    (tag : Bits n) (p : Fin 3) (back : Bool) (v : Full l.val.val d) :
    run (sweep (by omega : 0 < 2*M) n d k M p back)
      (ReachPad (Nat.le_add_right _ (scratch d k)) (frame hd a tag l v)) =
      ReachPad (Nat.le_add_right _ (scratch d k))
        (frame hd a tag l (rotation (field (xs l)) (angle p back) v)) := by sorry

theorem vacuum_run (hm : 0 < m) (hd : 1 ≤ d) (n k M : ℕ) (p : Fin 3) (back : Bool) :
    run (sweep hm n d k M p back)
      (ReachPad (Nat.le_add_right _ (scratch d k)) (ket (zeros (input n m d)))) =
      ReachPad (Nat.le_add_right _ (scratch d k)) (ket (zeros (input n m d))) := by sorry

def carry (hm : 0 < M) (n d k : ℕ) (p : Fin 3) (back : Bool) :
    Circuit (registers M + bank n (2*M) d k) :=
  SchurControl.carry (registers M) (sweep (by omega : 0 < 2*M) n d k M p back)

theorem fits (M n d k : ℕ) :
    registers M + input n (2*M) d ≤ registers M + bank n (2*M) d k := by sorry

def changed (xs : Rows M d) (p : Fin 3) (back : Bool) (x : FullFamily M d X) :
    FullFamily M d X :=
  fun l i => rotation (field (xs l)) (angle p back) (x l i)

theorem carry_run (hm : 0 < M) (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M}
    (he : Exact xs a) (hc : ∀ l, Cuts (xs l)) (hl : ∀ l, Level k (xs l))
    (tag : X × Positive M → Bits n) (p : Fin 3) (back : Bool)
    (x : FullFamily M d X) (u : X → ℂ) (i : X) :
    run (carry hm n d k p back)
      (ReachPad (fits M n d k) (collect u (packed hd a tag x) i)) =
      ReachPad (fits M n d k) (collect u (packed hd a tag (changed xs p back x)) i) := by sorry

def bill (n M d : ℕ) := registers M + input n (2*M) d + InteractionLayerWire.phaseFee M d

theorem carry_price (hm : 0 < M) (n : ℕ) (hk : k ≤ Nat.clog 2 d) (p : Fin 3) (back : Bool) :
    registers M + bank n (2*M) d k ≤ bill n M d ∧
      (carry hm n d k p back).length ≤ bill n M d := by sorry

theorem carry_trace {V : ℕ → Σ v, Circuit v} {lib : QueryPhysical.Library}
    {N D : ℕ} {H : ℝ} (hm : 0 < M) (n : ℕ) (hk : k ≤ Nat.clog 2 d)
    (p : Fin 3) (back : Bool) :
    Trace V lib N M d D (bill n M d) H
      ⟨registers M + bank n (2*M) d k,carry hm n d k p back⟩ [] := by sorry

open EffectiveLibraryBits SmallUniform

theorem carry_printed {M n d k : ℕ → ℕ} {p : ℕ → Fin 3} {back : ℕ → Bool}
    (hm : ∀ q, 0 < M q) (hn : Fast n) (hM : Fast M) (hd : Fast d) (hk : Fast k)
    (hp : Fast (fun q => (p q).val)) (hb : Fast back) :
    Printed (fun q => ⟨registers (M q) + bank (n q) (2*M q) (d q) (k q),
      carry (hm q) (n q) (d q) (k q) (p q) (back q)⟩) := by sorry

end FourierSchur.RegisterBus

end
end

-- Circuit Printer Shift TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to every row and every output bit of the alphabet
conversion circuits. The request size is the binary size of the key. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryKey (bits)
open InteractionLayerFlag (letter letter_fast)

variable {n m d j z w c : ℕ → ℕ} {X Y : ℕ → DataBank} {P L U : ℕ → ℕ → ℕ}

theorem fee_fast (hw : Fast w) : Fast (fun q => fee (w q)) := by sorry

theorem testOut_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => testOut (n q) (w q)) := by sorry

theorem test_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hj : Fast j) (hc : Fast c)
    (hp : TableBits P) : TableRows (fun q => testRows (n q) (z q) (w q) (j q) (c q) (P q)) := by sorry

theorem checks_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hj : Fast j) (hc : Fast c)
    (hl : TableBits L) (hu : TableBits U) :
    TableRows (fun q => checks (n q) (z q) (w q) (j q) (c q) (L q) (U q)) := by sorry

theorem lower_fast (hm : Fast m) (hp : TableBits P) :
    TableBits (fun q => lower (m q) (P q)) := by sorry

theorem noticeCount_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => noticeCount (m q) (d q)) := by sorry

theorem noticeBank_fast (hn : Fast n) (hd : Fast d) (hp : TableBits P) :
    BinaryBank (fun q => noticeBank (n q) (d q) (P q)) := by sorry

theorem noticeRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hj : Fast j)
    (hx : BinaryBank X) :
    TableRows (fun q => noticeRows (n q) (m q) (d q) (j q) (X q)) := by sorry

theorem shiftCount_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => shiftCount (m q) (d q)) := by sorry

theorem shiftBank_fast (hn : Fast n) (hd : Fast d) :
    BinaryBank (fun q => shiftBank (n q) (d q)) := by sorry

theorem shiftRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d)
    (hx : BinaryBank X) (hy : BinaryBank Y) :
    TableRows (fun q => shiftRows (n q) (m q) (d q) (X q) (Y q)) := by sorry

theorem restoreCount_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => restoreCount (m q) (d q)) := by sorry

theorem restoreBank_fast (hn : Fast n) (hd : Fast d) :
    BinaryBank (fun q => restoreBank (n q) (d q)) := by sorry

theorem restoreRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hj : Fast j)
    (hx : BinaryBank X) (hy : BinaryBank Y) :
    TableRows (fun q => restoreRows (n q) (m q) (d q) (j q) (X q) (Y q)) := by sorry

theorem notice_count (m d : ℕ) : noticeCount m d = 2+(33*bits d+12)*m := by sorry

theorem shift_count (m d : ℕ) : shiftCount m d = 2+(19*bits d+2)*m := by sorry

theorem restore_count (m d : ℕ) : restoreCount m d = 2+(9*bits d+1)*m := by sorry

theorem total_count (m d : ℕ) :
    noticeCount m d + shiftCount m d + restoreCount m d = 6+(61*bits d+15)*m := by sorry

end FourierSchur.CircuitPrinter.Channel

end
end

-- Register Bus Item
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Addressing, costing and coherent action of the physical phase sweep at
a single entry of the common direction-independent band schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model EffectiveLibraryBits SmallUniform
open InteractionLayerNext
open InteractionLayerLedger.Comb (Band enumerate)
open CircuitPrinter (requestAt bandAt itemKey depth)
open InteractionLayerShare (FullFamily Positive collect)
open InteractionLayerCommonPhase (Rows Arms Exact)
open QueryPulseThreshold (base digits threshold)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open SmallCycleControl (registers)
open QueryPhysical (Library)

def index (M d r : ℕ) : Fin 3 :=
  ⟨CircuitPrinter.phase M d r,Nat.mod_lt _ (by decide)⟩

def moduleAt (M d n k : ℕ) (hm : 0 < M) (p : Fin 3) (back : Bool) :
    Σ v, Circuit v := ⟨registers M + bank n (2*M) d k,carry hm n d k p back⟩

def itemPhase (n : ℕ → ℕ) (back : Bool) (z : ℕ) :=
  let M := reqM (requestAt z)
  let d := reqd (requestAt z)
  moduleAt (max 1 M) d (n z) (depth M d (bandAt z)) (Nat.succ_le_iff.mp (le_max_left 1 M))
    (index M d (bandAt z)) back

theorem itemPhase_printed {n : ℕ → ℕ} (hn : Fast n) (back : Bool) :
    Printed (itemPhase n back) := by sorry

section
variable {N M d w D a b i j r c s k t u : ℕ} {A H : ℝ} {n : ℕ → ℕ}
  {V : ℕ → Σ v, Circuit v} {lib : Library}

theorem itemPhase_eq (n : ℕ → ℕ) (back : Bool)
    (N M d w D a b i j r c s : ℕ) (hm : 0 < M) :
    let z := itemKey (request N M d w D a b) i j r c s
    itemPhase n back z = moduleAt M d (n z) (depth M d s) hm (index M d s) back := by sorry

theorem bill_bound (hN : threshold A 1 u ≤ N) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hk : k ≤ M*N^t) : bill k M d ≤ M*N^(t+15) := by sorry

theorem itemPhase_trace (back : Bool) (hN : threshold A 1 u ≤ N) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hn : n (itemKey (request N M d w D a b) i j r c s) ≤ M*N^t) :
    let z := itemKey (request N M d w D a b) i j r c s
    Trace V lib N M d D (M*N^(t+15)) H (itemPhase n back z) [] := by sorry

end
section
variable {M d n k : ℕ} {X : Type}

theorem module_action (hm : 0 < M) (hd : 1 ≤ d) {xs : Rows M d} {a : Arms M}
    (he : Exact xs a) (hc : ∀ l, Cuts (xs l)) (hl : ∀ l, Level k (xs l))
    (tag : X × Positive M → Bits n) (p : Fin 3) (back : Bool)
    (x : FullFamily M d X) (u : X → ℂ) :
    PortAction (moduleAt M d n k hm p back).2
      (collect u (packed hd a tag x)) (collect u (packed hd a tag (changed xs p back x))) 0 := by sorry

theorem index_cut (g : Fin (bandCount M)) (i : Fin (CircuitPrinter.cuts M d)) (p : Fin 3) :
    index M d (enumerate M d (g,.inr (i,p))).val = p := by sorry

theorem index_turn (g : Fin (bandCount M)) (b : Bool) (e j : Fin (bandCount M)) :
    index M d (enumerate M d (g,.inl (b,e,j))).val = 0 := by sorry

open SmallCycleControl (off off_injective)

theorem idle_action (hm : 0 < M) (hd : 1 ≤ d) (a : Arms M)
    (tag : X × Positive M → Bits n) (back : Bool) (x : FullFamily M d X) (u : X → ℂ) :
    PortAction (moduleAt M d n k hm 0 back).2
      (collect u (packed hd a tag x)) (collect u (packed hd a tag x)) 0 := by sorry

end
end FourierSchur.RegisterBus

end
end

-- Register Bus Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Arbitrary coherent columns, including the vacuum, follow from the
action of the same gate list on each padded basis word. -/
set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterBus
open Model InteractionLayerNext
open InteractionLayerShare (collect FullFamily Positive inflate inflated_sum ordering widened)
open InteractionLayerCommonPhase (Arms)
open PrefixCoordinates (Sites β)
open NandCompiler (join ket zeros)
open SmallCycleControl (off registers)
open scoped Classical
variable {M d N n m : ℕ} {X : Type}

abbrev Outputs (M d m : ℕ) := Positive M → (Sites M → Fin d) → Bits m

def basisPort (a : Arms M) (t : Positive M → Bits n) (f : Outputs M d m) (c : Circuit N) :=
  ∃ hl : registers M + input n (2*M) d ≤ N, ∃ hr : registers M + m ≤ N,
    run c (ReachPad hl (ket (join (off (0 : Fin (M+1))) (zeros (input n (2*M) d))))) =
      ReachPad hr (ket (join (off (0 : Fin (M+1))) (zeros m))) ∧
    ∀ k : Positive M, ∀ x : Sites M → Fin d,
      run c (ReachPad hl (ket (join (off k.val) (bits (t k) (a k) (x ∘ ordering M))))) =
        ReachPad hr (ket (join (off k.val) (f k x)))

def finished (hd : 1 ≤ d) (f : Outputs M d m) (x : FullFamily M d X) (z : X × Positive M) :=
  ∑ i, inflate hd z.2.val (x z.2 z.1) i • ket (f z.2 i)

theorem basisPort.lift {a : Arms M} {t : Positive M → Bits n} {f : Outputs M d m}
    {c : Circuit N} (h : basisPort a t f c) (hd : 1 ≤ d) (α : X → ℂ)
    (x : FullFamily M d X) :
    PortAction c (collect α (packed hd a (fun z => t z.2) x))
      (collect α (finished hd f x)) 0 := by sorry

end FourierSchur.RegisterBus

end
end
