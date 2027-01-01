import Reference.CollectiveSwaps.WideStamp
import Reference.Gaussian.CutoffCircuit
import Reference.PulseCircuits.CircuitPrinterAssemble
import Reference.Workspace.Core
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.PulseCircuits.RegisterBusProgram
import Reference.Interactions.WindowMarks
import Reference.CollectiveSwaps.Paths
import Reference.PulseCircuits.RegisterLoadingPatch
import Reference.CircuitAssembly.Budget
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.Interactions.LedgerChosen
import Reference.MatrixMultiplication.Tables
import Reference.Interactions.LedgerNarrow
import Reference.Workspace.PrintDraw

-- Main Swap Wide Branches
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherence on the whole length bus and both bisection branches. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide
open InteractionLayerNext InteractionLayerNext.Slot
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
  (hi : Pool V lib N M D G δ) (hM : 0 < M) (hg : G ≤ N^t) (hd : 0 < d) (hD : d ≤ D)
  (hb : b ≤ Nat.clog 2 d)
  (e : X × Positive M → Fin (2*M) ≃ Sites M)
  {rs : X × Positive M → QueryKey.Layer (Sites M) d}
  (hl : ∀ i, Level m (rs i)) (hr : ∀ i, Cuts (rs i))
  (hj : ∀ i, ∀ r ∈ rs i, r.1.I.card ∈ sizes d b)
  (hw : w ≤ D) (τ : X × Positive M → ℝ) (ht : ∀ x, |τ x| ≤ 1)
  (tag : X × Positive M → Bits n)
  (u : ∀ i, QueryFlow.Sector (QuerySegmentsTemplate.sector (e i) (rs i) w)) (a : X → ℂ)
include hM hi hg hd hD hb hl hr hj hw ht

theorem pair_cut :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    correct (M*N^t*(extra V N M D+1)) (pair V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryFlow.embed (e i) _ (u i))))
      (collect a fun i => enc (cutFrame (bits N) (clocks (τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (τ i)
          (QueryFlow.embed (e i) _ (u i)))))
      (QueryPhysical.accuracy (bits N) M d D δ) := by sorry

theorem pair_middle (k : Fin 3) :
    let ho := ordered_perm M (widthsAt_perm hd hb)
    let enc := realize (bits N) (cutWidth n M d)
      (orderedNodup M (widthsAt_valid hd hb).1) ho
    let v (i : X × Positive M) := rotation (field (rs i)) (-QuerySegments.sample k)
      (QueryFlow.embed (e i) _ (u i))
    correct (M*N^t*(extra V N M D+1)) (pair V t N D M d b (cutWidth n M d)).2
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (v i)))
      (collect a fun i => enc (cutFrame (bits N) (clocks (-τ i)) (e i) (rs i) m (sizes d b)
        (tag i) (QueryPrecision.evolution (hamiltonian (rs i)) D (-τ i) (v i))))
      (QueryPhysical.accuracy (bits N) M d D δ) := by sorry

end FourierSchur.MainSwap.Wide

end
end

-- Main Horner Binary Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Output-sensitive generation of a word routine from binary lengths.
Clamping the fractional length keeps the auxiliary tape total. The two
clamps disappear on the machine requests actually sent by the caller. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
variable {u r : ℕ → ℕ}

theorem bounded_counter (hu : Fast u) :
    Small (fun i : ℕ => min (u i.unpair.1) (unaryValue i+1)) := by sorry

theorem binary_parameters {w : (i p : ℕ) → 0 < p → ℕ → ℕ}
    (C : ∀ (i p : ℕ) (h : 0 < p) (d : ℕ), Circuit (w i p h d))
    (capacity : ∀ i p h d, p ≤ (C i p h d).length)
    (print : ∀ {f a b : ℕ → ℕ}, Fast f → Small a → Small b → ∀ h : ∀ i, 0 < a i,
      Uniform parameters (fun i => w (f i) (a i) (h i) (b i))
        (fun i => C (f i) (a i) (h i) (b i)))
    (hp : Fast u) (hd : Fast r) (h₁ : ∀ i, 0 < u i) (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => w i (u i) (h₁ i) (r i))
      (fun i => C i (u i) (h₁ i) (r i)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Horner Grid Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation with a second, independent size parameter. The second
counter is the number of precision bits above the mandatory first bit.
Each counter is charged to the same physical output, including when the
two sizes differ exponentially. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.MainHorner

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
variable {e u r : ℕ → ℕ}

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem binary_height {w : (i k : ℕ) → 2 ≤ k → ℕ}
    (C : ∀ (i k : ℕ) (h : 2 ≤ k), Circuit (w i k h))
    (capacity : ∀ i k h, k ≤ (C i k h).length)
    (print : ∀ {f b : ℕ → ℕ}, Fast f → Small b → ∀ h : ∀ i, 2 ≤ b i,
      Uniform parameters (fun i => w (f i) (b i) (h i)) (fun i => C (f i) (b i) (h i)))
    (he : Fast e) (hk : ∀ i, 2 ≤ e i) :
    Uniform parameters (fun i => w i (e i) (hk i)) (fun i => C i (e i) (hk i)) := by sorry

theorem binary_grid {w : (i p k : ℕ) → 0 < p → 2 ≤ k → ℕ → ℕ}
    (C : ∀ (i p k : ℕ) (hp : 0 < p) (hk : 2 ≤ k) (d : ℕ), Circuit (w i p k hp hk d))
    (capacity : ∀ i p k hp hk d, max p k ≤ (C i p k hp hk d).length)
    (print : ∀ {f a b c : ℕ → ℕ}, Fast f → Small a → Small b → Small c →
      ∀ (h : ∀ i, 0 < a i) (k : ∀ i, 2 ≤ b i),
      Uniform parameters (fun i => w (f i) (a i) (b i) (h i) (k i) (c i))
        (fun i => C (f i) (a i) (b i) (h i) (k i) (c i)))
    (hp : Fast u) (he : Fast e) (hd : Fast r)
    (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i) (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => w i (u i) (e i) (h₁ i) (hk i) (r i))
      (fun i => C i (u i) (e i) (h₁ i) (hk i) (r i)) := by sorry

end FourierSchur.MainHorner

end
end

-- Retained Registers Stream
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A shared, classically printed length table for each bit plane. Every
row is addressed by length only. The retained bits select entire indexed
circuits and are never used as row addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model RegisterBus InteractionLayerWindow EffectiveLibraryBits SmallUniform A2TM
open ElementaryFixed (W val)
open NandCompiler (join)
open BitCircuit (code)

def stream (p M i : ℕ → ℕ) (b : ℕ × ℕ → Bool) (u : ℕ × ℕ → ℝ) :=
  Clock.headTable p M b (fun z => ((2:ℝ)^i z.1)⁻¹ * u z)

variable {p M i n : ℕ → ℕ} {b : ℕ × ℕ → Bool} {u : ℕ × ℕ → ℝ}
  {X : ℕ → ℕ → ℕ}

theorem stream_indexed (hp : Small p) (hm : Fast M) (hi : Small i) (hb : Fast b)
    (hu : Exact u) : Clock.Indexed (stream p M i b u) := by sorry

theorem stream_print (hp : Small p) (hm : Fast M) (hi : Small i) (hb : Fast b)
    (hu : Exact u) (hn : Fast n) (hx : TableBits X) :
    TableRows (fun z => Clock.rows (n z) (Nat.clog 2 (M z+1))
      (Clock.header (p z) (M z)) (X z) (stream p M i b u z)) := by sorry

theorem stream_run {z m : ℕ} {v : ℕ → Bool} {k : Fin (M z+1)} {t : W m}
    (hx : Encodes v (Nat.clog 2 (M z+1)) (X z) k.val)
    (hr : Runs (n z) (Clock.count (Nat.clog 2 (M z+1)) (Clock.header (p z) (M z)) (M z))
      (Clock.rows (n z) (Nat.clog 2 (M z+1)) (Clock.header (p z) (M z))
        (X z) (stream p M i b u z)) v)
    (hu : u (z,k.val) = val t) (hi : m+i z ≤ p z) :
    Reads v (Clock.word (n z) (Nat.clog 2 (M z+1)) (Clock.header (p z) (M z)) (M z))
      (join (code k) (join (code (b (z,k.val)))
        (join (code (up (p z) m (i z) t.toInt)) (code (up (p z) m (i z) (-t.toInt)))))) := by sorry

theorem stream_cost (p M : ℕ) :
    Clock.count (Nat.clog 2 (M+1)) (Clock.header p M) (M) =
      2 + (29 + 10 * Nat.clog 2 (M+1) + 12*p)*(M+1) := by sorry

end FourierSchur.RetainedRegisters

end
end

-- Main Xor Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open NandCompiler (join ket)
variable {n m r a b c N u v k : ℕ} {f g h l : ℕ → ℕ}

/-! Reading disjoint subintervals of one input introduces no temporary copy. -/

variable {F : Map n r} {G : Map k m} {x : Bits n} {x' : Bits k} {y : Bits m} {z : Bits r}

theorem shifted (i : ℕ) (hi : i+n ≤ k) (w : Windows N a k b m c u) :
    Windows N (a+i) n b m c u := by sorry

def Map.atInput (F : Map n r) (i : ℕ) (hi : i+n ≤ k) : Map k r where
  scratch := F.scratch
  pos := F.pos
  gates w := F.gates (shifted i hi w)

theorem Computes.atInput (hF : Computes F x z) (i : ℕ) (hi : i+n ≤ k)
    (eq : ∀ j : Fin n, x' ⟨i+j.val,by omega⟩ = x j) :
    Computes (F.atInput i hi) x' z := by sorry

theorem Bound.atInput (hF : Bound F u) (i : ℕ) (hi : i+n ≤ k) :
    Bound (F.atInput i hi) u := by sorry

theorem Printed.atInput {F : ∀ i, Map (f i) (h i)} (hF : Printed F)
    (hl : Fast l) (hg : Fast g) (hi : ∀ i, l i + f i ≤ g i) :
    Printed (fun i => (F i).atInput (l i) (hi i)) := by sorry

def Map.duo (F : Map n r) (G : Map k m) : Map (n+k) (r+m) :=
  (F.atInput 0 (by omega : 0+n ≤ n+k)).pair (G.atInput n le_rfl)

theorem Computes.duo (hF : Computes F x z) (hG : Computes G x' y) :
    Computes (F.duo G) (join x x') (join z y) := by sorry

theorem Bound.duo (hF : Bound F u) (hG : Bound G v) : Bound (F.duo G) (u+v) := by sorry

theorem Printed.duo {F : ∀ i, Map (f i) (h i)} {G : ∀ i, Map (l i) (g i)}
    (hF : Printed F) (hG : Printed G) : Printed (fun i => (F i).duo (G i)) := by sorry

end FourierSchur.MainXor

end
end

-- Ordering Circuit Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A complete printed transition from length-tagged basis data to the
query marks. All taps are arithmetic, and the same gates run backwards
erase the marks and restore both lengths and the clean work bank. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model Control ShuffleLift
open SmallUniform (scratchSize flatWidth nplus nprod rowAddress)
open NandCompiler (ket join zeros)
open BitCircuit (code)
open CutWidthProjection (Inputs)
open Tableaux (Word)
open PrefixCoordinates (Sites)
open RowHalvingPrint (headBits)
open InteractionLayerWindow
open EffectiveLibraryBits
open scoped Classical
variable {M d w l N D : ℕ}

abbrev tailSize (M d l : ℕ) :=
  1 + scratchSize (marksSpan (2*M)) (marksCount (2*M) d l)

def siteGate (M d l a u b : ℕ) : Σ n, Circuit n :=
  ⟨compactSize M d + tailSize M d l,
    install (n:=inputSize (2*M) d) (a:=tailSize M d l) (headBits M)
      (marksCircuit (2*M) d l a u b)⟩

def siteLayer (r : QueryKey.Layer (Sites M) d) (l : ℕ) :=
  siteGate M d l (siteCode (halves M).symm r) (boolCode (halves M).symm (QueryKey.live r))
    (boolCode (halves M).symm (QueryKey.side r))

def siteLayout (M d l : ℕ) :=
  spectator (inputSize (2*M) d) (headBits M) (tailSize M d l)

def tagged (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (k : Fin (M+1)) (x y : Word k.val d) : Bits (compactSize M d + tailSize M d l) :=
  pack (siteLayout M d l) (code k) (markedInput (halves M).symm r (bank hd k x y) l)

theorem site_run (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (k : Fin (M+1)) (x y : Word k.val d) :
    run (siteLayer r l).2
      (ReachPad (Nat.le_add_right (compactSize M d) (tailSize M d l))
        (ket (compact hd k x y))) = ket (tagged hd r l k x y) := by sorry

def siteTap (M d l : ℕ) (i : Fin (2*M)) (j : Fin (markWidth (2*M))) :=
  siteLayout M d l (.inl (marksTarget (2*M) d l (marksIndex i j)))

theorem site_read (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (k : Fin (M+1)) (x y : Word k.val d) (i : Fin (2*M)) (j : Fin (markWidth (2*M))) :
    tagged hd r l k x y (siteTap M d l i j) =
      code (QueryScan.marks (QueryKey.encode (halves M).symm r l (bank hd k x y)) i) j := by sorry

theorem site_length (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (k : Fin (M+1)) (x y : Word k.val d) (i : Fin (headBits M)) :
    tagged hd r l k x y (siteLayout M d l (.inr i)) = k.val.testBit i.val := by sorry

def markAt (M d i j : ℕ) := compactSize M d+1+rowAddress (markWidth (2*M)) i j

theorem site_address (M d l : ℕ) (i : Fin (2*M)) (j : Fin (markWidth (2*M))) :
    (siteTap M d l i j).val = markAt M d i.val j.val := by sorry

def taggedColumn (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (t : ℝ) (q : Inputs M d w) : Space (compactSize M d + tailSize M d l) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val • ket (tagged hd r l q.1 x y)

theorem site_columns (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ) (t : ℝ) :
    PortAction (siteLayer r l).2 (compactColumn (M:=M) (w:=w) hd t) (taggedColumn hd r l t) 0 := by sorry

def window (r : QueryKey.Layer (Sites M) d) (l : ℕ) :=
  chain (gather M d) (siteLayer r l)

theorem window_columns (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ) (t : ℝ) :
    PortAction (window r l).2 (column (M:=M) (w:=w) hd t) (taggedColumn hd r l t) 0 ∧
      PortAction (dagger (window r l).2) (taggedColumn (w:=w) hd r l t) (column hd t) 0 := by sorry

def windowBill (M d l : ℕ) := gatherBill M d +
  (compactSize M d + tailSize M d l + (12*marksCount (2*M) d l + (marksSpan (2*M)+1)))

theorem window_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {H : ℝ}
    (r : QueryKey.Layer (Sites M) d) (l : ℕ) :
    Trace V lib N M d D (windowBill M d l) H (window r l) [] := by sorry

section
variable {m D' L a u b i j : ℕ → ℕ}

theorem compactSize_fast (hm : Fast m) (hd : Fast D') :
    Fast (fun q => compactSize (m q) (D' q)) := by sorry

theorem markAt_fast (hm : Fast m) (hd : Fast D') (hi : Fast i) (hj : Fast j) :
    Fast (fun q => markAt (m q) (D' q) (i q) (j q)) := by sorry

theorem tailSize_fast (hm : Fast m) (hd : Fast D') (hl : Fast L) :
    Fast (fun q => tailSize (m q) (D' q) (L q)) := by sorry

theorem gate_printed (hm : Fast m) (hd : Fast D') (hl : Fast L)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Printed (fun q => siteGate (m q) (D' q) (L q) (a q) (u q) (b q)) := by sorry

end

def windowMachine (q : ℕ) :=
  let M := q.unpair.1
  let d := q.unpair.2.unpair.1
  let l := q.unpair.2.unpair.2.unpair.1
  let a := q.unpair.2.unpair.2.unpair.2.unpair.1
  let u := q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
  let b := q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2
  chain (gather M d) (siteGate M d l a u b)

theorem window_printed : Printed windowMachine := by sorry

def windowCode (r : QueryKey.Layer (Sites M) d) (l : ℕ) :=
  Nat.pair M (requestCode (halves M).symm r l).unpair.2

theorem window_eq (r : QueryKey.Layer (Sites M) d) (l : ℕ) :
    windowMachine (windowCode r l) = window r l := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Ordering Circuit Half Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The alphabet shrink is a relative-error port on all narrow labels.
The proof uses the operator norm of the difference before projection,
so every coherent input, including repeated nonorthogonal contributions,
is handled by the same printed gate list with a clean output tail. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model Matrix
open RowHalving (liftLabel)
open RowHalvingPrint (pairBits enc packed shrink_run)
open CutWidthProjection (Inputs)
open HalfOverlap (image expanded image_iso expanded_sum)
open InitDecay (parameter)
open BitCircuit (code)
open NandCompiler (ket)
open scoped Classical Matrix
variable {M d w r j B : ℕ} {t A C L : ℝ}

def coefficients (x : Inputs M r w → ℂ) : InitCoherent.Inputs M r → ℂ :=
  fun p => InteractionLayerLength.extend x p.1 p.2

theorem coefficients_sq (x : Inputs M r w → ℂ) :
    ‖WithLp.toLp 2 (coefficients x)‖^2 = ∑ q, ‖x q‖^2 := by sorry

def narrow (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (p : Inputs M r w) : Space (pairBits M d) :=
  column (by omega : 1 ≤ d) t (liftLabel hr p)

theorem narrow_collection {n : ℕ} (x : Inputs M r w → ℂ) (k : Fin (M+1))
    (U : Matrix (AlphabetMask.Pair k.val d) (HeckeEncoding.Labels k.val r) ℂ)
    (z : AlphabetMask.Pair k.val d → Space n) :
    ∑ q : CutWidthProjection.Input k.val r w, x ⟨k,q⟩ •
      (∑ i, ∑ j, U (i,j) q.val • z (i,j)) =
      ∑ j, (U *ᵥ InteractionLayerLength.extend x k) j • z j := by sorry

theorem narrow_sum (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Inputs M r w → ℂ) :
    ∑ q, x q • narrow hd hr t q =
      GateBounds.load (enc M hd) (image M hr t *ᵥ coefficients x) := by sorry

theorem narrow_norm (hd : 2 ≤ d) (hr : r ≤ d) (ht : 0 < t) (x : Inputs M r w → ℂ) :
    ‖∑ q, x q • narrow hd hr t q‖^2 = ∑ q, ‖x q‖^2 := by sorry

theorem halfGate_exact (hm : 1 ≤ M) (hj : 2 ≤ j) (hr : r ≤ j) (t : ℝ)
    (x : InitCoherent.Inputs M r → ℂ)
    (hi : pairBits M (2*j) ≤ (halfGate hm j).1) (ho : pairBits M j ≤ (halfGate hm j).1) :
    run (halfGate hm j).2 (ReachPad hi (GateBounds.load (enc M (by omega : 2 ≤ 2*j))
      (expanded M hr (by omega : j ≤ 2*j) t *ᵥ x))) =
      ReachPad ho (GateBounds.load (enc M hj) (image M hr t *ᵥ x)) := by sorry

theorem narrow_error (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (x : RectShift.UnitVec (Inputs M r w))
    (hi : pairBits M (2*j) ≤ (halfGate hm j).1) (ho : pairBits M j ≤ (halfGate hm j).1) :
    ‖run (halfGate hm j).2 (ReachPad hi (∑ q, x.val q •
        narrow (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) q)) -
      ReachPad ho (∑ q, x.val q • narrow hj (by omega) (parameter B j L) q)‖ ≤
      Real.exp (-A*L) := by sorry

theorem halfGate_action (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    PortAction (halfGate hm j).2
      (narrow (M:=M) (w:=w) (by omega : 2 ≤ 2*j) (by omega : r ≤ 2*j) (parameter B j L))
      (narrow hj (by omega) (parameter B j L)) (Real.exp (-A*L)) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Interaction Layer General Board
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A complete issue of the nominal chronological printer from a single
unflagged trajectory and its item operations. Width and price of the
pulse, phase and cleanup stages are derived from their implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open EffectiveLibraryBits (Fast)
open scoped Classical

variable {V A B : Family} {t K : ℕ} {n : ℕ → ℕ}

def Board (V A B : Family) (n : ℕ → ℕ) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ → 0 < a → ∀ hd : 2 ≤ d,
    (∀ i j r c k, short A B n (itemKey (request N M d w D a b) i j r c k) (M*N^t)) ∧
      Firing (CircuitPrinter.unit V A B t n) N M d w D a b δ (by omega)

theorem physical_items (ht : 2 ≤ t) (h : Board V A B n t K) :
    Raw V (CircuitPrinter.unit V A B t n) t K (t+17) := by sorry

theorem from_items (ht : 2 ≤ t) (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (hn : Fast n) (h : Board V A B n t K) :
    let T := printedLayer (CircuitPrinter.unit V A B t n) (t+17)
    let J := max K phaseCeiling
    let e := rank (t+17)
    Printed T ∧ MainPhysical.Ordered V T t J e ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
    Layer61 V (MainPhysical.interpret T) t J e ∧
    Rows52 V (MainPhysical.interpret T) t J e ∧
    ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
      (MainPhysical.interpret T q).2.length = (T q).2.length := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Turn Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual directed and adjoint reversible gates for a turn bucket.
Both directions share a gate list and release all NAND work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RegisterLoading.Turn
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model Model.Generation NandCompiler
open QueryScan (Input len)
open QueryCapacity (buckets)
open ElementaryFixed (quant)
open InteractionLayerNext (Printed Trace)
open SmallEraseTM (parameters)
variable {S : Type} {p w d M K N : ℕ}

def volume (M N K p d : ℕ) := start M p d + finish N K p d + steps M N K p d + 1
theorem start_pos (M p d : ℕ) : 0 < start M p d := by sorry

theorem finish_pos (hn : 0 < N) (K p d : ℕ) : 0 < finish N K p d := by sorry

def gates (M K p d : ℕ) (hn : 0 < N) : Σ n, Circuit n :=
  ⟨volume M N K p d,wireGate (rule M N K p d) (start_pos _ _ _)
    (finish_pos hn _ _ _) (Nat.lt_succ_self _)⟩

theorem gates_transfer (q : Input (2*M) w) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (hk : K ∈ buckets M) (hn : 0 < N) (hn' : N ≤ 4*M/K) (t : ℝ)
    (e : Fin (2*M) ≃ S) (x : S → Fin d) :
    Transfer (gates M K p d hn).2 0 (start M p d) (start M p d + finish N K p d)
      (steps M N K p d) (data q (quant p t) (x ∘ e)) (result N K p hd q t e x) := by sorry

theorem gates_run (q : Input (2*M) w) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (hk : K ∈ buckets M) (hn : 0 < N) (hn' : N ≤ 4*M/K) (t : ℝ)
    (e : Fin (2*M) ≃ S) (x : S → Fin d) (v : Bits (volume M N K p d))
    (hx : AtBits (observe v) 0 (data q (quant p t) (x ∘ e)))
    (hz : Blank (observe v) (start M p d + finish N K p d) (steps M N K p d)) :
    ∃ y, run (gates M K p d hn).2 (ket v) = ket y ∧
      run (dagger (gates M K p d hn).2) (ket y) = ket v ∧
      BitXor (start M p d) (result N K p hd q t e x) (observe v) (observe y) := by sorry

theorem price_gates {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {I D : ℕ} {H : ℝ}
    (hm : 0 < M) (hn : 0 < N) (hn' : N ≤ 4*M/K) (p d : ℕ) :
    Trace V lib I M d D (start M p d + finish N K p d +
      12*(2+26*price M (extent M (2*p+4+Nat.clog 2 d))) + 1) H (gates M K p d hn) [] := by sorry

section
variable {M N K p d : ℕ → ℕ}

theorem rule_printed (hm : Fast M) (hn : Fast N) (hk : Fast K) (hp : Fast p) (hd : Fast d) :
    WireRule.Printed (fun q => rule (M q) (N q) (K q) (p q) (d q)) := by sorry

theorem gates_printed (hm : Fast M) (hn : Fast N) (hk : Fast K) (hp : Fast p) (hd : Fast d)
    (hu : ∀ q, 0 < N q) :
    Printed (fun q => gates (M q) (K q) (p q) (d q) (hu q)) := by sorry

end
end FourierSchur.RegisterLoading.Turn

end
end

-- Main Install Leaf
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original generated Fourier list fits the recursive price for
every child size up to the level coefficient. This includes nonempty
tensor calls, beyond the special case of unit-length segments. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model SmallUniform
open ElementarySize (IsPolynomial const index)
open MainTensor (allowance ratePower)
variable {R i q b c : ℕ} {p : ℝ}

theorem leaf_log (hi : 2 ≤ i) (hq : 10 ≤ q) (ht : i ≤ 2^(2*R)) (hu : q ≤ 2^(3*R+8)) :
    Real.log (2*(i:ℝ)*(q:ℝ)) ≤ ((5*R+9:ℕ):ℝ) := by sorry

theorem leaf_length :
    ∃ P : Polynomial ℕ, ∀ {i q R : ℕ}, 2 ≤ i → 10 ≤ q → i ≤ 2^(2*R) → q ≤ 2^(3*R+8) →
      (rootQFT (i,i,q)).length ≤ i^4 * P.eval R := by sorry

theorem leaf_price (hp : 0 < p) (hi : 2 ≤ i) (hb : i ≤ b) (hc : c ≤ i^4*b) :
    (c:ℝ) ≤ allowance p b i i := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Swap Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary TM for an ordered mixture of ordinary segments and
placed calls. The output is the supplied circuit, including its own
workspace width. The machine does not allocate a second bank of wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainSwap.Direct
open FourierSchur.Uniform (Instance params)
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SmallEraseTM (parameters Stream)
open InteractionLayerNext (Printed)
open SKInput (Slot description)
open RowCircuitGenerator (body body_fast natural cost public_bits)
open Polynomial (X eval_X)
variable {T : ℕ → Σ n, Circuit n} {n : ℕ} {c : Circuit n} {xs : List ℕ}

/-- Each code selects its circuit at exactly the width of the output. -/
inductive Script (T : ℕ → Σ n, Circuit n) : {n : ℕ} → Circuit n → List ℕ → Prop
  | empty {n : ℕ} : Script T ([] : Circuit n) []
  | step {n i : ℕ} {c d : Circuit n} {xs : List ℕ}
      (h : T i = (⟨n,c⟩ : Σ n, Circuit n)) (g : Script T d xs) :
      Script T (c++d) (i::xs)

theorem Script.length (h : Script T c xs) :
    c.length = (xs.map (fun i => (T i).2.length)).sum := by sorry

theorem Script.bound (h : Script T c xs) {i : ℕ} (hi : i ∈ xs) :
    (T i).2.length ≤ c.length := by sorry

theorem Script.stream (h : Script T c xs) (S : ∀ i, List (Slot (T i).1))
    (hS : ∀ i, (S i).map Slot.g = (T i).2) (p : ℕ) :
    Stream p c (body (Rows.mk (xs.map fun i => description (S i) p))) := by sorry

theorem Script.uniform {w : Instance → ℕ} {F : ∀ i, Circuit (w i)}
    {jobs : Instance → List ℕ}
    (program : ∀ i, Script T (F i) (jobs i)) (hT : Printed T)
    (hn : ∀ i, natural i ≤ (F i).length)
    (hw : Writes cost (query params) (fun q => code (w q.1)))
    (hj : Writes cost (query params) (fun q => code (Rows.mk (jobs q.1)))) :
    Generation.Uniform params w F ∧ Generation.Uniform params w (fun i => dagger (F i)) := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Main Tensor Root Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Simultaneous correctness, wire bound and total gate account for
the actual direct Fourier programs, repeated with their schedule multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open RecursionNode (tensorCalls invoice segmentList fourierList)
open ElementarySize (IsPolynomial)
variable {a s : ℕ}

theorem segment_invoice {f : ℕ → ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a → f i i ≤ (i:ℝ)^4 * x) :
    invoice f (tensorCalls (max 1 s) a) ≤
      4 * (a:ℝ)^2 * ((min (max 1 s) (a^2):ℕ):ℝ)^3 * x := by sorry

theorem packet_length {z : FourierSchur.Uniform.Instance} {G : ℝ}
    (hi : 2 ≤ z.1) (ht : 10 ≤ z.2.2) (hg : ((rootQFT z).length:ℝ) ≤ G) :
    PacketBoth (rootFit z) (rootQFT z) G (1/(z.2.2:ℝ)) := by sorry

theorem root_table :
    ∃ G, IsPolynomial G ∧ ∀ {a v R : ℕ} (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      (∀ z ∈ keys a s v, PacketBoth (rootFit z) (rootQFT z)
        ((z.1:ℝ)^4 * (G R:ℝ)) (1/(z.2.2:ℝ)) ∧ baseExtra z ≤ z.1*rootSpaceFee R) ∧
      ((keys a s v).map (fun z => ((rootQFT z).length:ℝ))).sum ≤
        4 * (a:ℝ)^2 * ((min (max 1 s) (a^2):ℕ):ℝ)^3 * (G R:ℝ) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Install Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A generated inverse direct transform at the actual terminal
precision, with the coherent packed output in the extension layout. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainInstall.Leaves
open Model InteractionLayerNext
open FourierSchur.Uniform (Instance)
open SmallUniform (rawCapacity rawWidth rawCapacity_print rawWidth_fast rootQFT rootFit rootKey
  rootWidth uniform_root_bounds PacketBoth)
open RowCircuitGenerator (den den_fast)
open RecursionNodeTrans (input_norm output_norm fourier fourier_eq realize realize_eq permutation_eq)
open RecursionNode (program Site)
open NandCompiler (ket)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open PulseRoutePlace (transport)
open EffectiveLibraryBits
open scoped Classical
variable {L M W m d v : ℕ} {ε δ : ℝ} {D : Σ n, Circuit n}

def reverseAt {w : ℕ → ℕ} (C : ∀ z, Circuit (w z)) (k : ℕ) : Σ n, Circuit n :=
  ⟨w k,dagger (C k)⟩

theorem reverseAt_print {w k : ℕ → ℕ} {C : ∀ z, Circuit (w z)}
    (hw : Fast w) (hc : Generation.Uniform SmallEraseTM.parameters w C)
    (hk : Fast k) : Printed (fun z => reverseAt C (k z)) := by sorry

def undress (L M : ℕ) := reverseAt rawCapacity (rootKey (M,M,den L))

theorem print {l n : ℕ → ℕ} (hl : A2TM.Small l) (hn : Fast n) :
    Printed (fun z => undress (l z) (n z)) := by sorry

theorem local_cost :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {L M : ℕ}, 100 ≤ L → 2 ≤ M → M ≤ 4^L →
      M ≤ (L^5)^4 →
      PacketBoth (rootFit (M,M,den L)) (rootQFT (M,M,den L))
        ((M:ℝ)*J*(L:ℝ)^e) (Real.exp (-(L:ℝ)*L)) := by sorry

theorem pullback {N : ℕ} {hN : SchurSlice.W M ≤ N} {C : Circuit N}
    (hc : PacketBoth hN C δ ε) (x : Domain M d v) :
    Maps ⟨N,dagger C⟩ (fourier x) (InitWires.src x.val) ε := by sorry

theorem back (hL : 100 ≤ L) (hM : 2 ≤ M) (hm : M ≤ 4^L) (hh : M ≤ (L^5)^4)
    (x : Domain M d v) :
    Maps (undress L M) (fourier x) (InitWires.src x.val) (Real.exp (-(L:ℝ)*L)) := by sorry

def permuted (hd : 2 ≤ d) (x : Domain M d v) :=
  transport (Order.order M d).symm (RowHalving.permutation hd x)

theorem ordered_norm (hd : 2 ≤ d) (a : RectEncoder.Label M d v → ℂ) :
    ‖∑ i, a i • Order.output (by omega) i‖^2 = ∑ i, ‖a i‖^2 := by sorry

theorem ordered_sum (hd : 2 ≤ d) (x : Domain M d v) :
    permuted hd x = ∑ i, RecursionNodeTrans.coeff x i • Order.output (by omega) i := by sorry

theorem combine {E : Σ n, Circuit n} (hE : SchurSlice.W M ≤ E.1)
    (hF : ∀ x : Domain M d v, Maps E (fourier x) (InitWires.src x.val) δ)
    (hd : 2 ≤ d) (hwidth : Order.pairSize M d ≤ D.1)
    (h : ∀ x : Domain M d v, Maps D (InitWires.src x.val) (permuted hd x) ε) :
    PortAction (chain E D).2
      (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q)) (Order.output (by omega))
      (δ+ε) := by sorry

theorem assembled (hL : 100 ≤ L) (hM : 2 ≤ M) (hm : M ≤ 4^L) (hh : M ≤ (L^5)^4)
    (hd : 2 ≤ d) (hwidth : Order.pairSize M d ≤ D.1)
    (h : ∀ x : Domain M d v, Maps D (InitWires.src x.val) (permuted hd x) ε) :
    PortAction (chain (undress L M) D).2
      (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q)) (Order.output (by omega))
      (Real.exp (-(L:ℝ)*L)+ε) := by sorry

theorem leaf_price :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {L m W d v : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
      Site.leaf d v ∈ program L m W →
      ((undress L (d*v)).2.length:ℝ) ≤ (min m (d*v):ℕ)*J*(L:ℝ)^e := by sorry

end FourierSchur.MainInstall.Leaves

end
end

-- Main Space Print Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary lowering of the complete instruction list, including the
offset carried by an enclosing program and each optional inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model EffectiveLibraryBits EffectiveLibraryTime SmallUniform TMList
open RowCircuitGenerator (Address cost)
open FourierSchur.Uniform (Instance params)

section
variable {α : Type} [Data α] {l : α → List Address} {q : α → ℕ}

theorem shifted_fast (hq : Fast q) (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk ((l i).map (shift (q i)))) := by sorry

theorem oriented_fast {b : α → Bool} (hl : Fast (fun i => Rows.mk (l i))) (hb : Fast b) :
    Fast (fun i => Rows.mk (oriented (l i) (b i))) := by sorry

theorem issue_fast {a : α → Address} (hq : Fast q) (ha : Fast a) :
    Fast (fun i => issue (q i) (a i)) := by sorry

theorem lower_fast (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk ((l i).map (issue 0))) := by sorry

end

theorem lower_writes {s : Instance → List Address}
    (h : Writes cost (query params) (fun q => code (Rows.mk (s q.1)))) :
    Writes cost (query params) (fun q => code (Rows.mk ((s q.1).map (issue 0)))) := by sorry

end FourierSchur.MainSpacePrint

end
end
