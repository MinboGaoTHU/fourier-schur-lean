import FourierSchur.CollectiveSwaps.WideStamp
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.PulseCircuits.CircuitPrinterAssemble
import FourierSchur.Workspace.Core
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.PulseCircuits.RegisterBusProgram
import FourierSchur.Interactions.WindowMarks
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.PulseCircuits.RegisterLoadingPatch
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.MatrixMultiplication.Tables
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Workspace.PrintDraw

-- Main Swap Wide Branches
section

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
      (QueryPhysical.accuracy (bits N) M d D δ) := by
  intro ho enc
  refine coherent hi (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hg)) hM hd hD
    (InteractionLayerShare.sizes_card d b) (InteractionLayerShare.sizes_bound d b)
    (orderedNodup M (widthsAt_valid hd hb).1) ho ?_ (shift_room M _ _) a
  apply Runs.pointwise
  intro i
  exact cuts (bits N) (e i) (hl i) (hr i) (fun j h => (InteractionLayerShare.sizes_bound d b j h).1)
    (hj i) hw (fun _ : Unit => τ i) (fun _ => ht i) (fun _ => tag i) (fun _ => u i) ho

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
      (QueryPhysical.accuracy (bits N) M d D δ) := by
  intro ho enc v
  refine coherent hi (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hg)) hM hd hD
    (InteractionLayerShare.sizes_card d b) (InteractionLayerShare.sizes_bound d b)
    (orderedNodup M (widthsAt_valid hd hb).1) ho ?_ (shift_room M _ _) a
  apply Runs.pointwise
  intro i
  exact middle (bits N) (e i) (hl i) (hr i) (fun j h => (InteractionLayerShare.sizes_bound d b j h).1)
    (hj i) hw (fun _ : Unit => τ i) (fun _ => ht i) (fun _ => tag i) (fun _ => u i) ho k

end FourierSchur.MainSwap.Wide

end
end

-- Main Horner Binary Core
section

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
    Small (fun i : ℕ => min (u i.unpair.1) (unaryValue i+1)) := by
  have hb := unaryValue_small.add (Small.const 1)
  have ha := hu.comp TMPair.unpair.fst
  have hmin : Fast (fun i : ℕ => min (u i.unpair.1) (unaryValue i+1)) := by
    simp only [min_def]
    exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (ha.pair hb.binary)) ha hb.binary
  obtain ⟨P,hP⟩ := hb.bound
  exact EffectiveLibraryArithmetic.decode (EffectiveLibraryInteger.unsigned_iff.mpr hmin) P
    (fun i => (min_le_right _ _).trans (hP i))

theorem binary_parameters {w : (i p : ℕ) → 0 < p → ℕ → ℕ}
    (C : ∀ (i p : ℕ) (h : 0 < p) (d : ℕ), Circuit (w i p h d))
    (capacity : ∀ i p h d, p ≤ (C i p h d).length)
    (print : ∀ {f a b : ℕ → ℕ}, Fast f → Small a → Small b → ∀ h : ∀ i, 0 < a i,
      Uniform parameters (fun i => w (f i) (a i) (h i) (b i))
        (fun i => C (f i) (a i) (h i) (b i)))
    (hp : Fast u) (hd : Fast r) (h₁ : ∀ i, 0 < u i) (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => w i (u i) (h₁ i) (r i))
      (fun i => C i (u i) (h₁ i) (r i)) := by
  let P (i x : ℕ) := min (u i) (x+1)
  let Q (i x : ℕ) := min (r i) (x+1)
  have pos (i x : ℕ) : 0 < P i x := lt_min (h₁ i) (Nat.succ_pos x)
  have hP : (fun i => P i (u i)) = u := funext fun i => min_eq_left (Nat.le_succ _)
  have hQ : (fun i => Q i (u i)) = r :=
    funext fun i => min_eq_left ((hr i).trans (Nat.le_succ _))
  let property (s t : ℕ → ℕ) : Prop :=
    ∀ h : ∀ i, 0 < s i, Uniform parameters
      (fun i => w i (s i) (h i) (t i))
      (fun i => C i (s i) (h i) (t i))
  suffices H : property (fun i => P i (u i)) (fun i => Q i (u i)) by
    rw [hP,hQ] at H
    exact H h₁
  intro _
  refine uniform_unary
    (w:=fun i x => w i (P i x) (pos i x) (Q i x))
    (B:=fun i x => C i (P i x) (pos i x) (Q i x)) hp ?_ ?_
  · intro i
    have h : u i ≤ P i (u i) := le_min le_rfl (Nat.le_succ _)
    exact h.trans (capacity i (P i (u i)) (pos i (u i)) (Q i (u i)))
  · exact print TMPair.unpair.fst (bounded_counter hp) (bounded_counter hd)
      (fun i => pos i.unpair.1 (unaryValue i))

end FourierSchur.MainHorner

end
end

-- Main Horner Grid Binary
section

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
    Uniform parameters (fun i => w i (e i) (hk i)) (fun i => C i (e i) (hk i)) := by
  have hs : Fast (fun i => e i - 1) :=
    EffectiveLibraryBinary.nat_sub.comp (he.pair (fast_const 1))
  have ht : ∀ i, 0 < e i - 1 := fun i => by have := hk i; omega
  have hh : (fun i => e i - 1 + 1) = e := funext fun i => Nat.sub_add_cancel (by have := hk i; omega)
  let property (b : ℕ → ℕ) : Prop :=
    ∀ h : ∀ i, 2 ≤ b i,
      Uniform parameters (fun i => w i (b i) (h i)) (fun i => C i (b i) (h i))
  suffices H : property (fun i => e i - 1 + 1) by
    rw [hh] at H
    exact H hk
  intro _
  exact binary_parameters
    (w:=fun i k h _ => w i (k+1) (by omega))
    (fun i k h _ => C i (k+1) (by omega))
    (fun i k h _ => (Nat.le_succ k).trans (capacity i (k+1) (by omega)))
    (fun hf hb _ h => print hf (hb.add (Small.const 1)) (fun i => Nat.succ_le_succ (h i)))
    hs (fast_const 0) ht (fun i => Nat.zero_le _)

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
      (fun i => C i (u i) (e i) (h₁ i) (hk i) (r i)) := by
  refine binary_height
    (w:=fun i k h => w i (u i) k (h₁ i) h (r i))
    (fun i k h => C i (u i) k (h₁ i) h (r i))
    (fun i k h => (le_max_right _ _).trans (capacity i (u i) k (h₁ i) h (r i))) ?_ he hk
  intro f b hf hb h
  refine binary_parameters
    (w:=fun i p hp d => w (f i) p (b i) hp (h i) d)
    (fun i p hp d => C (f i) p (b i) hp (h i) d)
    (fun i p hp d => (le_max_left _ _).trans (capacity (f i) p (b i) hp (h i) d)) ?_
    (hp.comp hf) (hd.comp hf) (fun i => h₁ (f i)) (fun i => hr (f i))
  intro g a c hg ha hc h'
  exact print (hf.comp hg) ha (hb.comp hg) hc h' (fun i => h (g i))

end FourierSchur.MainHorner

end
end

-- Retained Registers Stream
section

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
    (hu : Exact u) : Clock.Indexed (stream p M i b u) :=
  Clock.header_indexed hp hm hb (((Exact.two.pow (hi.comp (fast_id (α:=ℕ × ℕ)).fst)).inv).mul hu)

theorem stream_print (hp : Small p) (hm : Fast M) (hi : Small i) (hb : Fast b)
    (hu : Exact u) (hn : Fast n) (hx : TableBits X) :
    TableRows (fun z => Clock.rows (n z) (Nat.clog 2 (M z+1))
      (Clock.header (p z) (M z)) (X z) (stream p M i b u z)) :=
  Clock.rows_fast hn (clog_fast.comp (nplus hm (fast_const 1)))
    (Clock.header_fast hp.binary hm) hx (stream_indexed hp hm hi hb hu)

theorem stream_run {z m : ℕ} {v : ℕ → Bool} {k : Fin (M z+1)} {t : W m}
    (hx : Encodes v (Nat.clog 2 (M z+1)) (X z) k.val)
    (hr : Runs (n z) (Clock.count (Nat.clog 2 (M z+1)) (Clock.header (p z) (M z)) (M z))
      (Clock.rows (n z) (Nat.clog 2 (M z+1)) (Clock.header (p z) (M z))
        (X z) (stream p M i b u z)) v)
    (hu : u (z,k.val) = val t) (hi : m+i z ≤ p z) :
    Reads v (Clock.word (n z) (Nat.clog 2 (M z+1)) (Clock.header (p z) (M z)) (M z))
      (join (code k) (join (code (b (z,k.val)))
        (join (code (up (p z) m (i z) t.toInt)) (code (up (p z) m (i z) (-t.toInt)))))) := by
  have ht := Clock.run_to hx (Nat.le_of_lt_succ k.isLt)
    (Nat.le_pow_clog (by decide : 1 < 2) (M z+1)) hr
  have he := Clock.headTable_read p M b (fun a => ((2:ℝ)^i a.1)⁻¹ * u a) z k
  rw [hu,signed_up _ _ _ hi] at he
  unfold stream at ht
  rw [he] at ht
  exact ht

theorem stream_cost (p M : ℕ) :
    Clock.count (Nat.clog 2 (M+1)) (Clock.header p M) (M) =
      2 + (29 + 10 * Nat.clog 2 (M+1) + 12*p)*(M+1) := by
  unfold Clock.count Clock.fee Clock.header Clock.span
  ring

end FourierSchur.RetainedRegisters

end
end

-- Main Xor Ports
section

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
    Windows N (a+i) n b m c u := by
  obtain ⟨_,_,_,_,_,_⟩ := w
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

def Map.atInput (F : Map n r) (i : ℕ) (hi : i+n ≤ k) : Map k r where
  scratch := F.scratch
  pos := F.pos
  gates w := F.gates (shifted i hi w)

theorem Computes.atInput (hF : Computes F x z) (i : ℕ) (hi : i+n ≤ k)
    (eq : ∀ j : Fin n, x' ⟨i+j.val,by omega⟩ = x j) :
    Computes (F.atInput i hi) x' z := by
  intro N a b c w s hx hz
  refine hF (shifted i hi w) s ?_ hz
  intro j
  rw [Nat.add_assoc]
  exact (hx ⟨i+j.val,by omega⟩).trans (eq j)

theorem Bound.atInput (hF : Bound F u) (i : ℕ) (hi : i+n ≤ k) :
    Bound (F.atInput i hi) u := fun w => hF (shifted i hi w)

theorem Printed.atInput {F : ∀ i, Map (f i) (h i)} (hF : Printed F)
    (hl : Fast l) (hg : Fast g) (hi : ∀ i, l i + f i ≤ g i) :
    Printed (fun i => (F i).atInput (l i) (hi i)) :=
  ⟨hg,hF.output,hF.scratch,fun hw ha hb hc w =>
    hF.emit hw (nplus ha hl) hb hc (fun i => shifted (l i) (hi i) (w i))⟩

def Map.duo (F : Map n r) (G : Map k m) : Map (n+k) (r+m) :=
  (F.atInput 0 (by omega : 0+n ≤ n+k)).pair (G.atInput n le_rfl)

theorem Computes.duo (hF : Computes F x z) (hG : Computes G x' y) :
    Computes (F.duo G) (join x x') (join z y) := by
  apply Computes.pair
  · apply hF.atInput
    intro i
    refine Eq.trans (congrArg (join x x') ?_) (NandCompiler.join_left x x' i)
    exact Fin.ext (Nat.zero_add i.val)
  · apply hG.atInput
    intro i
    exact NandCompiler.join_right x x' i

theorem Bound.duo (hF : Bound F u) (hG : Bound G v) : Bound (F.duo G) (u+v) :=
  Bound.pair (hF.atInput 0 (by omega : 0+n ≤ n+k)) (hG.atInput n le_rfl)

theorem Printed.duo {F : ∀ i, Map (f i) (h i)} {G : ∀ i, Map (l i) (g i)}
    (hF : Printed F) (hG : Printed G) : Printed (fun i => (F i).duo (G i)) :=
  (hF.atInput (fast_const 0) (nplus hF.input hG.input) (fun i => by omega)).pair
    (hG.atInput hF.input (nplus hF.input hG.input) (fun _ => le_rfl))

end FourierSchur.MainXor

end
end

-- Ordering Circuit Window
section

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
        (ket (compact hd k x y))) = ket (tagged hd r l k x y) := by
  have h := install_run (a:=tailSize M d l)
    (code (LabelConversion.Packed.mk (bank hd k x y))) (code k)
      (layerMarks (halves M).symm r l)
  have g := (marksCircuit_exact (halves M).symm r (bank hd k x y) l).1
  refine h.trans ?_
  exact (congrArg (slot (siteLayout M d l) (code k)) g).trans (slot_ket _ _ _)

def siteTap (M d l : ℕ) (i : Fin (2*M)) (j : Fin (markWidth (2*M))) :=
  siteLayout M d l (.inl (marksTarget (2*M) d l (marksIndex i j)))

theorem site_read (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (k : Fin (M+1)) (x y : Word k.val d) (i : Fin (2*M)) (j : Fin (markWidth (2*M))) :
    tagged hd r l k x y (siteTap M d l i j) =
      code (QueryScan.marks (QueryKey.encode (halves M).symm r l (bank hd k x y)) i) j := by
  refine (pack_left (siteLayout M d l) (code k)
    (markedInput (halves M).symm r (bank hd k x y) l)
    (marksTarget (2*M) d l (marksIndex i j))).trans ?_
  exact marksPacket_read (n:=inputSize (2*M) d) (t:=marksCount (2*M) d l)
    (marksBlank (bank hd k x y) l)
    (QueryScan.marks (QueryKey.encode (halves M).symm r l (bank hd k x y))) i j

theorem site_length (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (k : Fin (M+1)) (x y : Word k.val d) (i : Fin (headBits M)) :
    tagged hd r l k x y (siteLayout M d l (.inr i)) = k.val.testBit i.val := by
  exact (pack_right (siteLayout M d l) (code k)
    (markedInput (halves M).symm r (bank hd k x y) l) i).trans (LabelRankBits.code_fin k i)

def markAt (M d i j : ℕ) := compactSize M d+1+rowAddress (markWidth (2*M)) i j

theorem site_address (M d l : ℕ) (i : Fin (2*M)) (j : Fin (markWidth (2*M))) :
    (siteTap M d l i j).val = markAt M d i.val j.val := by
  rw [siteTap,siteLayout,spectator_at]
  change spectatorAt (inputSize (2*M) d) (headBits M)
    (inputSize (2*M) d+1+rowAddress (markWidth (2*M)) i.val j.val) = _
  unfold spectatorAt markAt inputSize compactSize
  split <;> omega

def taggedColumn (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ)
    (t : ℝ) (q : Inputs M d w) : Space (compactSize M d + tailSize M d l) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val • ket (tagged hd r l q.1 x y)

theorem site_columns (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ) (t : ℝ) :
    PortAction (siteLayer r l).2 (compactColumn (M:=M) (w:=w) hd t) (taggedColumn hd r l t) 0 := by
  apply PortAction.of_exact (Nat.le_add_right (compactSize M d) (tailSize M d l)) le_rfl
  intro q
  rw [ReachPad_self]
  simp only [compactColumn,taggedColumn,map_sum,map_smul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact congrArg (fun v => HeckeFactor.encode q.1.val d t (x,y) q.2.val • v)
    (site_run hd r l q.1 x y)

def window (r : QueryKey.Layer (Sites M) d) (l : ℕ) :=
  chain (gather M d) (siteLayer r l)

theorem window_columns (hd : 1 ≤ d) (r : QueryKey.Layer (Sites M) d) (l : ℕ) (t : ℝ) :
    PortAction (window r l).2 (column (M:=M) (w:=w) hd t) (taggedColumn hd r l t) 0 ∧
      PortAction (dagger (window r l).2) (taggedColumn (w:=w) hd r l t) (column hd t) 0 := by
  have h := chain_action (c:=gather M d) (c':=siteLayer r l)
    (gather_columns (w:=w) hd t) (site_columns hd r l t)
  rw [zero_add] at h
  exact ⟨h,h.symm⟩

def windowBill (M d l : ℕ) := gatherBill M d +
  (compactSize M d + tailSize M d l + (12*marksCount (2*M) d l + (marksSpan (2*M)+1)))

theorem window_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {H : ℝ}
    (r : QueryKey.Layer (Sites M) d) (l : ℕ) :
    Trace V lib N M d D (windowBill M d l) H (window r l) [] := by
  refine chain_trace (c:=gather M d) (c':=siteLayer r l) (l:=[]) (l':=[])
    (gather_trace M d) ?_
  refine Trace.gates _ (Nat.le_add_right _ _) ?_
  refine (place_length (siteLayout M d l) (layerMarks (halves M).symm r l)).trans_le ?_
  exact (marksCircuit_length (2*M) d l (siteCode (halves M).symm r)
    (boolCode (halves M).symm (QueryKey.live r))
    (boolCode (halves M).symm (QueryKey.side r))).2.trans (Nat.le_add_left _ _)

section
variable {m D' L a u b i j : ℕ → ℕ}

theorem compactSize_fast (hm : Fast m) (hd : Fast D') :
    Fast (fun q => compactSize (m q) (D' q)) :=
  nplus (inputSize_fast (nprod (fast_const 2) hm) hd) (RowHalvingPrint.headBits_fast hm)

theorem markAt_fast (hm : Fast m) (hd : Fast D') (hi : Fast i) (hj : Fast j) :
    Fast (fun q => markAt (m q) (D' q) (i q) (j q)) :=
  nplus (nplus (compactSize_fast hm hd) (fast_const 1))
    (nplus (nprod (markWidth_fast (nprod (fast_const 2) hm)) hi) hj)

theorem tailSize_fast (hm : Fast m) (hd : Fast D') (hl : Fast L) :
    Fast (fun q => tailSize (m q) (D' q) (L q)) := by
  have h := nprod (fast_const 2) hm
  exact nplus (fast_const 1) (nplus (nplus (nplus (marksSpan_fast h) (fast_const 1))
    (marksCount_fast h hd hl)) (fast_const 1))

theorem gate_printed (hm : Fast m) (hd : Fast D') (hl : Fast L)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Printed (fun q => siteGate (m q) (D' q) (L q) (a q) (u q) (b q)) := by
  have h := nprod (fast_const 2) hm
  exact install_printed (C:=fun q => marksCircuit (2*m q) (D' q) (L q) (a q) (u q) (b q))
    (inputSize_fast h hd) (RowHalvingPrint.headBits_fast hm)
    (tailSize_fast hm hd hl) (marksCircuit_print h hd hl ha hu hb)

end

def windowMachine (q : ℕ) :=
  let M := q.unpair.1
  let d := q.unpair.2.unpair.1
  let l := q.unpair.2.unpair.2.unpair.1
  let a := q.unpair.2.unpair.2.unpair.2.unpair.1
  let u := q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
  let b := q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2
  chain (gather M d) (siteGate M d l a u b)

theorem window_printed : Printed windowMachine := by
  have h₁ := TMPair.unpair.snd
  have h₂ := TMPair.unpair.snd.comp h₁
  have h₃ := TMPair.unpair.snd.comp h₂
  have h₄ := TMPair.unpair.snd.comp h₃
  have hm := TMPair.unpair.fst
  have hd := TMPair.unpair.fst.comp h₁
  exact chain_printed (gather_printed hm hd) (gate_printed hm hd (TMPair.unpair.fst.comp h₂)
    (TMPair.unpair.fst.comp h₃) (TMPair.unpair.fst.comp h₄) (TMPair.unpair.snd.comp h₄))

def windowCode (r : QueryKey.Layer (Sites M) d) (l : ℕ) :=
  Nat.pair M (requestCode (halves M).symm r l).unpair.2

theorem window_eq (r : QueryKey.Layer (Sites M) d) (l : ℕ) :
    windowMachine (windowCode r l) = window r l := by
  simp only [windowMachine,windowCode,requestCode,Nat.unpair_pair]
  rfl

end FourierSchur.InteractionLayerNext.Order

end
end

-- Ordering Circuit Half Port
section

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
    ‖WithLp.toLp 2 (coefficients x)‖^2 = ∑ q, ‖x q‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
  exact InteractionLayerLength.extend_sq x

def narrow (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (p : Inputs M r w) : Space (pairBits M d) :=
  column (by omega : 1 ≤ d) t (liftLabel hr p)

theorem narrow_collection {n : ℕ} (x : Inputs M r w → ℂ) (k : Fin (M+1))
    (U : Matrix (AlphabetMask.Pair k.val d) (HeckeEncoding.Labels k.val r) ℂ)
    (z : AlphabetMask.Pair k.val d → Space n) :
    ∑ q : CutWidthProjection.Input k.val r w, x ⟨k,q⟩ •
      (∑ i, ∑ j, U (i,j) q.val • z (i,j)) =
      ∑ j, (U *ᵥ InteractionLayerLength.extend x k) j • z j := by
  simp only [Fintype.sum_prod_type,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec,dotProduct,Finset.sum_smul]
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro p hp
    have hw : ¬ Tableaux.width p.1.val ≤ w := fun h => hp ⟨⟨p,h⟩,rfl⟩
    simp only [InteractionLayerLength.extend,dif_neg hw,mul_zero,zero_smul]
  · intro p
    simp only [InteractionLayerLength.extend,dif_pos p.property,mul_comm (x ⟨k,p⟩)]

theorem narrow_sum (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Inputs M r w → ℂ) :
    ∑ q, x q • narrow hd hr t q =
      GateBounds.load (enc M hd) (image M hr t *ᵥ coefficients x) := by
  rw [SignPost.load_eq,Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [image,Coherent.block_action,enc_eq]
  exact narrow_collection (d:=d) (n:=pairBits M d) x k (InitHalving.block hr t)
    (fun p => ket (pair (by omega : 1 ≤ d) k p.1 p.2))

theorem narrow_norm (hd : 2 ≤ d) (hr : r ≤ d) (ht : 0 < t) (x : Inputs M r w → ℂ) :
    ‖∑ q, x q • narrow hd hr t q‖^2 = ∑ q, ‖x q‖^2 := by
  rw [narrow_sum,Coherent.load_norm,Orthogonality.norm_mulVec _ (image_iso M hr ht),
    coefficients_sq]

theorem halfGate_exact (hm : 1 ≤ M) (hj : 2 ≤ j) (hr : r ≤ j) (t : ℝ)
    (x : InitCoherent.Inputs M r → ℂ)
    (hi : pairBits M (2*j) ≤ (halfGate hm j).1) (ho : pairBits M j ≤ (halfGate hm j).1) :
    run (halfGate hm j).2 (ReachPad hi (GateBounds.load (enc M (by omega : 2 ≤ 2*j))
      (expanded M hr (by omega : j ≤ 2*j) t *ᵥ x))) =
      ReachPad ho (GateBounds.load (enc M hj) (image M hr t *ᵥ x)) := by
  have h : j ≤ 2*j := by omega
  simp only [SignPost.load_eq,expanded_sum,map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : enc M (hj.trans h) (HalfRoute.extend h z) =
      code (packed (HalfRoute.widen h (HalfRoute.data hj z))) :=
    congrArg (fun y => code (packed y)) (HalfRoute.widened hj h z)
  rw [he]
  exact congrArg (fun y => (image M hr t *ᵥ x) z • y)
    (shrink_run hm h (HalfRoute.data hj z) hi ho)

theorem narrow_error (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (x : RectShift.UnitVec (Inputs M r w))
    (hi : pairBits M (2*j) ≤ (halfGate hm j).1) (ho : pairBits M j ≤ (halfGate hm j).1) :
    ‖run (halfGate hm j).2 (ReachPad hi (∑ q, x.val q •
        narrow (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) q)) -
      ReachPad ho (∑ q, x.val q • narrow hj (by omega) (parameter B j L) q)‖ ≤
      Real.exp (-A*L) := by
  have hL : 0 < L := by linarith
  have hx : ‖WithLp.toLp 2 (coefficients x.val)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [coefficients_sq,x.property,one_pow]
  let E := image M (by omega : r ≤ 2*j) (parameter B j L) -
    expanded M (by omega : r ≤ j) (by omega : j ≤ 2*j) (parameter B j L)
  have he := E.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 (coefficients x.val))
  rw [hx,mul_one] at he
  have h₁ : ‖E.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      2 * (M * Real.exp (-2*Real.pi*L^2)) := HalfOverlap.loss M hb (by omega) hr hL
  rw [narrow_sum,narrow_sum,← halfGate_exact hm hj (by omega : r ≤ j) (parameter B j L)
    (coefficients x.val) hi ho,← map_sub,← map_sub,(run _).norm_map,LinearIsometry.norm_map,
    HalfPhysical.difference,Coherent.load_norm,← Matrix.sub_mulVec]
  exact (he.trans (Real.le_sqrt_of_sq_le h₁)).trans (HalfParams.loss ha hc hl hM)

theorem halfGate_action (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    PortAction (halfGate hm j).2
      (narrow (M:=M) (w:=w) (by omega : 2 ≤ 2*j) (by omega : r ≤ 2*j) (parameter B j L))
      (narrow hj (by omega) (parameter B j L)) (Real.exp (-A*L)) := by
  have hi : pairBits M (2*j) ≤ (halfGate hm j).1 := by
    change pairBits M (2*j) ≤ RowHalvingPrint.room M (2*j) j
    unfold RowHalvingPrint.room
    omega
  have ho : pairBits M j ≤ (halfGate hm j).1 := by
    change pairBits M j ≤ RowHalvingPrint.room M (2*j) j
    unfold RowHalvingPrint.room
    omega
  have ht : 0 < parameter B j L := Real.exp_pos _
  exact PortAction.normalized hi ho (narrow_norm _ _ ht) (narrow_norm _ _ ht)
    (fun x => narrow_error hm hj hb hr ha hc hl hM x hi ho)

end FourierSchur.InteractionLayerNext.Order

end
end

-- Interaction Layer General Board
section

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
    Raw V (CircuitPrinter.unit V A B t n) t K (t+17) := by
  intro N hN M d w D a b inst lib G R δ θ c hv hb hb' hg hi ha hd
  obtain ⟨hsize,hf⟩ := h N hN M d w D a b lib G R δ hv hb hb' hg hi ha hd
  obtain ⟨_,hM,hm,_,_,_,_,_,hj,hD,_⟩ := hv
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  exact ⟨unit_trace hi ht hM hm (by omega) hj ((Nat.cast_le.mpr hj).trans hD) hg hsize,hf⟩

theorem from_items (ht : 2 ≤ t) (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (hn : Fast n) (h : Board V A B n t K) :
    let T := printedLayer (CircuitPrinter.unit V A B t n) (t+17)
    let J := max K phaseCeiling
    let e := rank (t+17)
    Printed T ∧ MainPhysical.Ordered V T t J e ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
    Layer61 V (MainPhysical.interpret T) t J e ∧
    Rows52 V (MainPhysical.interpret T) t J e ∧
    ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
      (MainPhysical.interpret T q).2.length = (T q).2.length :=
  issued (unit_printed hv ha hb t hn) (by omega : 4 ≤ t+17) (physical_items ht h)

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Turn Gate
section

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
theorem start_pos (M p d : ℕ) : 0 < start M p d := by unfold start header; omega
theorem finish_pos (hn : 0 < N) (K p d : ℕ) : 0 < finish N K p d := by
  unfold finish InteractionLayerNext.Slot.width
  exact Nat.mul_pos hn (by omega)

def gates (M K p d : ℕ) (hn : 0 < N) : Σ n, Circuit n :=
  ⟨volume M N K p d,wireGate (rule M N K p d) (start_pos _ _ _)
    (finish_pos hn _ _ _) (Nat.lt_succ_self _)⟩

theorem gates_transfer (q : Input (2*M) w) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (hk : K ∈ buckets M) (hn : 0 < N) (hn' : N ≤ 4*M/K) (t : ℝ)
    (e : Fin (2*M) ≃ S) (x : S → Fin d) :
    Transfer (gates M K p d hn).2 0 (start M p d) (start M p d + finish N K p d)
      (steps M N K p d) (data q (quant p t) (x ∘ e)) (result N K p hd q t e x) :=
  window_transfer (ruleWin (start_pos _ _ _) (finish_pos hn _ _ _) (Nat.lt_succ_self _))
    (rule M N K p d).live (rule M N K p d).before (rule_maps q hd hq hk hn' t e x)

theorem gates_run (q : Input (2*M) w) (hd : 1 ≤ d) (hq : ∀ i, len q i ≤ M)
    (hk : K ∈ buckets M) (hn : 0 < N) (hn' : N ≤ 4*M/K) (t : ℝ)
    (e : Fin (2*M) ≃ S) (x : S → Fin d) (v : Bits (volume M N K p d))
    (hx : AtBits (observe v) 0 (data q (quant p t) (x ∘ e)))
    (hz : Blank (observe v) (start M p d + finish N K p d) (steps M N K p d)) :
    ∃ y, run (gates M K p d hn).2 (ket v) = ket y ∧
      run (dagger (gates M K p d hn).2) (ket y) = ket v ∧
      BitXor (start M p d) (result N K p hd q t e x) (observe v) (observe y) := by
  obtain ⟨y,hy,he⟩ := gates_transfer q hd hq hk hn hn' t e x v hx hz
  exact ⟨y,hy,undo_action hy,he⟩

theorem price_gates {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {I D : ℕ} {H : ℝ}
    (hm : 0 < M) (hn : 0 < N) (hn' : N ≤ 4*M/K) (p d : ℕ) :
    Trace V lib I M d D (start M p d + finish N K p d +
      12*(2+26*price M (extent M (2*p+4+Nat.clog 2 d))) + 1) H (gates M K p d hn) [] := by
  have h := steps_bound hm hn' p d
  apply InteractionLayerNext.Trace.gates
  · unfold volume
    omega
  · refine (window_cost (ruleWin (start_pos M p d) (finish_pos hn K p d)
      (Nat.lt_succ_self _)) (rule M N K p d).live (rule M N K p d).before).2.trans ?_
    omega

section
variable {M N K p d : ℕ → ℕ}

theorem rule_printed (hm : Fast M) (hn : Fast N) (hk : Fast K) (hp : Fast p) (hd : Fast d) :
    WireRule.Printed (fun q => rule (M q) (N q) (K q) (p q) (d q)) := by
  have h₁ := hm.comp TMPair.unpair.fst
  have h₂ := hn.comp TMPair.unpair.fst
  have h₃ := hk.comp TMPair.unpair.fst
  have h₄ := hp.comp TMPair.unpair.fst
  have h₅ := hd.comp TMPair.unpair.fst
  have h₆ := nprod (fast_const 2) h₁
  have ht := precision_fast h₄
  have hw := markWidth_fast h₆
  have hb := nplus ht (nprod h₆ hw)
  have hx := clog_fast.comp h₅
  have hz := nplus hb (nprod h₆ hx)
  have hu := nplus hz (fast_const 2)
  have hi : TableBits (fun _ : ℕ => id) := fun {_} h => h
  constructor
  · intro i hi'
    exact concat_fast (fast_const 2) firstPair_fast
      (turnRows_fast hu hz h₁ h₂ h₃ h₄ h₅ (wordAt_fast ht hw) hi (wordAt_fast hb hx)) hi'
  · intro i hi'
    exact interleave_fast (turnWidth_fast h₄ h₃ h₅)
      (turnCell_fast hu hz h₁ h₂ h₃ h₄ h₅) hi'

theorem gates_printed (hm : Fast M) (hn : Fast N) (hk : Fast K) (hp : Fast p) (hd : Fast d)
    (hu : ∀ q, 0 < N q) :
    Printed (fun q => gates (M q) (K q) (p q) (d q) (hu q)) := by
  have h := nprod (fast_const 2) hm
  have hl : Fast (fun q => start (M q) (p q) (d q)) :=
    nplus (nplus (precision_fast hp) (nprod h (markWidth_fast h))) (nprod h (clog_fast.comp hd))
  have he : Fast (fun q => finish (N q) (K q) (p q) (d q)) :=
    nprod hn (turnWidth_fast hp hk hd)
  have hf : Fast (fun q => steps (M q) (N q) (K q) (p q) (d q)) :=
    nplus (fast_const 2) (turnCount_fast hm hn hk hp hd)
  have hg := nplus (nplus (nplus hl he) hf) (fast_const 1)
  have hs := wireGate_print hl he hf hg (rule_printed hm hn hk hp hd)
    (fun _ => start_pos _ _ _) (fun q => finish_pos (hu q) _ _ _) (fun _ => Nat.lt_succ_self _)
  exact ⟨hg,hs,TMAdjoint.uniform_dagger hs⟩

end
end FourierSchur.RegisterLoading.Turn

end
end

-- Main Install Leaf
section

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
    Real.log (2*(i:ℝ)*(q:ℝ)) ≤ ((5*R+9:ℕ):ℝ) := by
  have hd : 2*i*q ≤ 2^(5*R+9) := by
    rw [show 5*R+9 = 1+2*R+(3*R+8) by omega,pow_add,pow_add 2 1,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hu
  have hi' : 0 < i := by omega
  have hq' : 0 < q := by omega
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine le_trans (b:=(2:ℝ)^(5*R+9)) (by exact_mod_cast hd) ?_
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul,mul_one] using
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ (5*R+9))

theorem leaf_length :
    ∃ P : Polynomial ℕ, ∀ {i q R : ℕ}, 2 ≤ i → 10 ≤ q → i ≤ 2^(2*R) → q ≤ 2^(3*R+8) →
      (rootQFT (i,i,q)).length ≤ i^4 * P.eval R := by
  obtain ⟨_,_,_,K,c,hK,hc,h⟩ := uniform_root_bounds
  have hpoly : IsPolynomial (fun r => ⌈K⌉₊ * (5*r+9)^⌈c⌉₊) :=
    (const _).mul ((((const 5).mul index).add (const 9)).pow _)
  obtain ⟨P,hP⟩ := hpoly
  refine ⟨P,?_⟩
  intro i q R hi hq ht hu
  have hj := (h (i,i,q) hi hq).1
  change ((rootQFT (i,i,q)).length:ℝ) ≤
    (i:ℝ)^4 * (K * Real.log (2*(i:ℝ)*(q:ℝ)) ^ c) at hj
  have hi' : 0 < i := by omega
  have hq' : 0 < q := by omega
  have h₀ : 0 ≤ Real.log (2 * (i:ℝ) * (q:ℝ)) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ 2*i*q from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h₁ : (1:ℝ) ≤ ((5*R+9:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 5*R+9)
  have h₂ : Real.log (2*(i:ℝ)*(q:ℝ)) ^ c ≤ (((5*R+9:ℕ):ℝ))^⌈c⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow h₀ (leaf_log hi hq ht hu) hc.le).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil _))
  rw [hP]
  apply (Nat.cast_le (α:=ℝ)).mp
  refine hj.trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.le_ceil _) h₂ (by positivity) (by positivity)) (by positivity)

theorem leaf_price (hp : 0 < p) (hi : 2 ≤ i) (hb : i ≤ b) (hc : c ≤ i^4*b) :
    (c:ℝ) ≤ allowance p b i i := by
  have ht : c ≤ i*b^4 :=
    hc.trans (calc
      i^4*b = i*i^3*b := by ring
      _ ≤ i*b^3*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
      _ = _ := by ring)
  have hm : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hh : (b:ℝ)^4 ≤ 16*(b:ℝ)^ratePower p :=
    (pow_le_pow_right₀ hm (by unfold ratePower; omega : 4 ≤ ratePower p)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hw := Recursion.weight_lower hp (m:=i) (w:=i) (by omega) (by omega)
  refine (Nat.cast_le (α:=ℝ)).mpr ht |>.trans ?_
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul hw hh (by positivity) ((Nat.cast_nonneg _).trans hw)

end FourierSchur.MainInstall.Ticket

end
end

-- Main Swap Script
section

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
    c.length = (xs.map (fun i => (T i).2.length)).sum := by
  induction h with
  | empty => rfl
  | step h _ ih =>
    rw [List.length_append,List.map_cons,List.sum_cons,h,ih]

theorem Script.bound (h : Script T c xs) {i : ℕ} (hi : i ∈ xs) :
    (T i).2.length ≤ c.length := by
  induction h with
  | empty => cases hi
  | @step j u v xs h g ih =>
    rw [List.length_append]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [h]
      exact Nat.le_add_right _ _
    exact (ih hi).trans (Nat.le_add_left _ _)

theorem Script.stream (h : Script T c xs) (S : ∀ i, List (Slot (T i).1))
    (hS : ∀ i, (S i).map Slot.g = (T i).2) (p : ℕ) :
    Stream p c (body (Rows.mk (xs.map fun i => description (S i) p))) := by
  induction h with
  | empty => exact Stream.empty p _
  | @step i u v xs h g ih =>
    change Stream p (u++v) (TMParse.rest (description (S i) p) ++
      body (Rows.mk (xs.map fun j => description (S j) p)))
    have hs : Stream p (T i).2 (TMParse.rest (description (S i) p)) := by
      rw [← hS,description,TMParse.rest_unsigned]
      exact SmallUniform.slot_stream _ _
    have h₁ : Stream p u (TMParse.rest (description (S i) p)) := by
      let b := TMParse.rest (description (S i) p)
      have hs' : Stream p (T i).2 b := hs
      have e : ∀ (a : Σ n, Circuit n), T i = a → Stream p a.2 b := by
        rintro _ rfl
        exact hs'
      exact e _ h
    exact h₁.append ih

theorem Script.uniform {w : Instance → ℕ} {F : ∀ i, Circuit (w i)}
    {jobs : Instance → List ℕ}
    (program : ∀ i, Script T (F i) (jobs i)) (hT : Printed T)
    (hn : ∀ i, natural i ≤ (F i).length)
    (hw : Writes cost (query params) (fun q => code (w q.1)))
    (hj : Writes cost (query params) (fun q => code (Rows.mk (jobs q.1)))) :
    Generation.Uniform params w F ∧ Generation.Uniform params w (fun i => dagger (F i)) := by
  suffices h : Generation.Uniform params w F from ⟨h,TMAdjoint.uniform_dagger h⟩
  have hv (q : Instance × ℕ) : cost q ≤ X.eval (charge params F q) := by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (hn q.1) _) _
  have hp := public_bits.reindex id X hv
  obtain ⟨S,hS,he⟩ := RowCircuitGenerator.describe_list
    (p:=Prod.snd) (jobs:=fun q : Instance × ℕ => jobs q.1)
    hT.2.1 (fast_id (α:=ℕ)) (fast_const false) hp (hj.reindex id X hv)
    (fun q i hi => ((program q.1).bound hi).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  let d := fun q : Instance × ℕ => Rows.mk ((jobs q.1).map fun i => description (S i) q.2)
  have hd := body_fast.apply (u:=d) he
  have hh := TMPlaceCore.fast_unsigned.apply (u:=fun q : Instance × ℕ => w q.1)
    (hw.reindex id X hv)
  apply (uniform_iff _ _).mpr
  refine ⟨_,hh.append hd,?_⟩
  intro q
  obtain ⟨ts,ht,hs⟩ := (program q.1).stream S hS q.2
  exact ⟨ts,ht,congrArg (Model.Generation.unsigned (w q.1) ++ ·) hs⟩

end FourierSchur.MainSwap.Direct

end
end

-- Main Tensor Root Table
section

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
      4 * (a:ℝ)^2 * ((min (max 1 s) (a^2):ℕ):ℝ)^3 * x := by
  rw [tensorCalls,RecursionNode.invoice_flat]
  have hh : ∀ i ∈ segmentList (max 1 s) (a^2),
      invoice f (fourierList i) ≤ (i:ℝ) * (4 * ((min (max 1 s) (a^2):ℕ):ℝ)^3 * x) := by
    intro i hi
    rw [RecursionNode.invoice_four]
    split
    · rw [mul_zero]
      positivity
    · rename_i h
      have he := hf i (Segment.child_mem (by omega) hi)
      have hw := RecursionNode.segment_fit (le_max_left 1 s) hi
      have hm : (i:ℝ) ≤ ((min (max 1 s) (a^2):ℕ):ℝ) := Nat.cast_le.mpr (le_min hw.1 hw.2)
      refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
      rw [show 4*((i:ℝ)^4*x) = (i:ℝ) * (4 * (i:ℝ)^3 * x) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 3)
          (by norm_num)) hx) (by positivity)
  apply (sum_bound (f:=fun i => invoice f (fourierList i)) _ hh).trans_eq
  rw [(RecursionNode.segment_cover (max 1 s) (a^2)).2,Nat.cast_pow]
  ring

theorem packet_length {z : FourierSchur.Uniform.Instance} {G : ℝ}
    (hi : 2 ≤ z.1) (ht : 10 ≤ z.2.2) (hg : ((rootQFT z).length:ℝ) ≤ G) :
    PacketBoth (rootFit z) (rootQFT z) G (1/(z.2.2:ℝ)) := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := uniform_root_bounds
  exact ⟨hg,(h z hi ht).2⟩

theorem root_table :
    ∃ G, IsPolynomial G ∧ ∀ {a v R : ℕ} (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      (∀ z ∈ keys a s v, PacketBoth (rootFit z) (rootQFT z)
        ((z.1:ℝ)^4 * (G R:ℝ)) (1/(z.2.2:ℝ)) ∧ baseExtra z ≤ z.1*rootSpaceFee R) ∧
      ((keys a s v).map (fun z => ((rootQFT z).length:ℝ))).sum ≤
        4 * (a:ℝ)^2 * ((min (max 1 s) (a^2):ℕ):ℝ)^3 * (G R:ℝ) := by
  obtain ⟨G,hG,hg⟩ := raw_gate
  refine ⟨G,hG,?_⟩
  intro a v R s hm hr
  have hg' : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
      ((rootQFT (i,i,3*target a s v)).length:ℝ) ≤ (i:ℝ)^4 * (G R:ℝ) := by
    intro i hi
    have ht : (rootQFT (i,i,3*target a s v)).length ≤ i^4 * G R :=
      hg s (child_range hi).1 (child_range hi).2.2 hm hr
    exact_mod_cast ht
  constructor
  · intro z hz
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := List.mem_map.mp hz
    have he : i=j := square_mem hi
    subst j
    obtain ⟨hl,_,ht⟩ := child_range hi
    have hq : 10 ≤ 3*target a s v := by have := target_large a s v; omega
    dsimp only
    exact ⟨packet_length (z:=(i,i,3*target a s v)) hl hq (hg' i hi),base_space hl ht s hm hr⟩
  · rw [keys,List.map_map]
    exact segment_invoice (f:=fun i j => ((rootQFT (i,j,3*target a s v)).length:ℝ))
      (Nat.cast_nonneg (G R)) hg'

end FourierSchur.MainTensor

end
end

-- Main Install Direct
section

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
    (hk : Fast k) : Printed (fun z => reverseAt C (k z)) := by
  have hd := TMAdjoint.uniform_dagger (SmallUniform.uniform_reindex hc hk)
  exact ⟨hw.comp hk,hd,TMAdjoint.uniform_dagger hd⟩

def undress (L M : ℕ) := reverseAt rawCapacity (rootKey (M,M,den L))

theorem print {l n : ℕ → ℕ} (hl : A2TM.Small l) (hn : Fast n) :
    Printed (fun z => undress (l z) (n z)) :=
  reverseAt_print (k:=fun z => rootKey (n z,n z,den (l z))) rawWidth_fast rawCapacity_print
    (SmallUniform.coherentRequest_fast.comp
      (RowHalvingPrint.binaryPair_fast hn (den_fast hl)))

theorem local_cost :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {L M : ℕ}, 100 ≤ L → 2 ≤ M → M ≤ 4^L →
      M ≤ (L^5)^4 →
      PacketBoth (rootFit (M,M,den L)) (rootQFT (M,M,den L))
        ((M:ℝ)*J*(L:ℝ)^e) (Real.exp (-(L:ℝ)*L)) := by
  obtain ⟨_,_,_,J,c,hJ,_,h⟩ := uniform_root_bounds
  refine ⟨J*5^⌈c⌉₊,60+2*⌈c⌉₊,by positivity,?_⟩
  intro L M hL hM hm hh
  have hu := (RecursionNodePrint.usable_iff L M M).mpr ⟨hL,by omega,le_rfl,hm⟩
  obtain ⟨hv,hl,he⟩ := RowCircuitGenerator.terminal_size
    (r:=RecursionNodePrint.record L M M L) hu hM le_rfl
  exact (h (M,M,den L) hM (RowCircuitGenerator.den_bounds hL).1).mono
    (RowCircuitGenerator.direct_price hJ hv hh hl) he

theorem pullback {N : ℕ} {hN : SchurSlice.W M ≤ N} {C : Circuit N}
    (hc : PacketBoth hN C δ ε) (x : Domain M d v) :
    Maps ⟨N,dagger C⟩ (fourier x) (InitWires.src x.val) ε := by
  have hn : ‖InitWires.src x.val‖ = 1 := by
    rw [InitWires.src,Coherent.load_norm,x.val.property]
  have hv : (GateBounds.fourierTask YoungForm.young (FourierCode.code M)
      (fun _ => True)).valid (InitWires.src x.val) (fourier x) :=
    ⟨x.val.val,fun _ hf => (hf trivial).elim,rfl,rfl⟩
  exact ⟨hN,hN,(hc.2 _ _ _ hv hn).2⟩

theorem back (hL : 100 ≤ L) (hM : 2 ≤ M) (hm : M ≤ 4^L) (hh : M ≤ (L^5)^4)
    (x : Domain M d v) :
    Maps (undress L M) (fourier x) (InitWires.src x.val) (Real.exp (-(L:ℝ)*L)) := by
  obtain ⟨_,_,_,h⟩ := local_cost
  exact pullback (M:=M) (h hL hM hm hh) x

def permuted (hd : 2 ≤ d) (x : Domain M d v) :=
  transport (Order.order M d).symm (RowHalving.permutation hd x)

theorem ordered_norm (hd : 2 ≤ d) (a : RectEncoder.Label M d v → ℂ) :
    ‖∑ i, a i • Order.output (by omega) i‖^2 = ∑ i, ‖a i‖^2 := by
  have h := (transport (Order.order M d).symm).norm_map
    (∑ i, a i • RectEncoder.output (by omega) i)
  simp only [map_sum,map_smul,Order.output_eq] at h
  rw [h,output_norm hd a]

theorem ordered_sum (hd : 2 ≤ d) (x : Domain M d v) :
    permuted hd x = ∑ i, RecursionNodeTrans.coeff x i • Order.output (by omega) i := by
  rw [permuted,permutation_eq]
  simp only [map_sum,map_smul,Order.output_eq]

theorem combine {E : Σ n, Circuit n} (hE : SchurSlice.W M ≤ E.1)
    (hF : ∀ x : Domain M d v, Maps E (fourier x) (InitWires.src x.val) δ)
    (hd : 2 ≤ d) (hwidth : Order.pairSize M d ≤ D.1)
    (h : ∀ x : Domain M d v, Maps D (InitWires.src x.val) (permuted hd x) ε) :
    PortAction (chain E D).2
      (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q)) (Order.output (by omega))
      (δ+ε) := by
  have ha : SchurSlice.W M ≤ (chain E D).1 :=
    hE.trans (le_max_left _ _)
  have hb : Order.pairSize M d ≤ (chain E D).1 :=
    hwidth.trans (le_max_right _ _)
  refine PortAction.normalized ha hb input_norm (ordered_norm hd) ?_
  intro a
  obtain ⟨_,_,e⟩ := (hF (realize a)).seq (h (realize a))
  rw [fourier_eq,ordered_sum,realize_eq] at e
  exact e

theorem assembled (hL : 100 ≤ L) (hM : 2 ≤ M) (hm : M ≤ 4^L) (hh : M ≤ (L^5)^4)
    (hd : 2 ≤ d) (hwidth : Order.pairSize M d ≤ D.1)
    (h : ∀ x : Domain M d v, Maps D (InitWires.src x.val) (permuted hd x) ε) :
    PortAction (chain (undress L M) D).2
      (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q)) (Order.output (by omega))
      (Real.exp (-(L:ℝ)*L)+ε) :=
  combine (E:=undress L M) (M:=M) (δ:=Real.exp (-(L:ℝ)*L))
    (rootFit (M,M,den L)) (back hL hM hm hh) hd hwidth h

theorem leaf_price :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {L m W d v : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
      Site.leaf d v ∈ program L m W →
      ((undress L (d*v)).2.length:ℝ) ≤ (min m (d*v):ℕ)*J*(L:ℝ)^e := by
  obtain ⟨J,e,hJ,h⟩ := local_cost
  refine ⟨J,e,hJ,?_⟩
  intro L m W d v hL hw hw' hm ha
  obtain ⟨hd,hv,_,he,hb,_⟩ := ranges (by omega) hw hw' hm ha
  have hh : d*v ≤ m := he.symm.trans_le (min_le_left _ _)
  have hi : 2 ≤ d*v := hd.trans (Nat.le_mul_of_pos_right _ hv)
  simp only [he,undress,reverseAt,dagger_cost]
  exact (h hL hi (hh.trans hm) hb).1

end FourierSchur.MainInstall.Leaves

end
end

-- Main Space Print Fast
section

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
    Fast (fun i => Rows.mk ((l i).map (shift (q i)))) := by
  have h := fast_id (α:=α × Address)
  have u : Fast (fun z : α × Address => shift (q z.1) z.2) :=
    h.snd.fst.pair (h.snd.snd.fst.pair (nplus (hq.comp h.fst) h.snd.snd.snd))
  exact (fast_map u).comp (fast_id.pair hl)

theorem oriented_fast {b : α → Bool} (hl : Fast (fun i => Rows.mk (l i))) (hb : Fast b) :
    Fast (fun i => Rows.mk (oriented (l i) (b i))) := by
  have h := fast_id (α:=α × Address)
  have u : Fast (fun z : α × Address => invert z.2) :=
    h.snd.fst.pair (h.snd.snd.fst.not.pair h.snd.snd.snd)
  have k := (fast_map u).comp (fast_id.pair (TMWord.fast_reverse.comp hl))
  simp only [oriented,apply_ite Rows.mk]
  exact hb.branch k hl

theorem issue_fast {a : α → Address} (hq : Fast q) (ha : Fast a) :
    Fast (fun i => issue (q i) (a i)) :=
  (TMPair.pair.comp (ha.fst.pair (nplus hq ha.snd.snd))).pair
    (ha.snd.fst.pair (fast_const _))

theorem lower_fast (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk ((l i).map (issue 0))) := by
  have h := fast_id (α:=α × Address)
  exact (fast_map (issue_fast (fast_const 0) h.snd)).comp (fast_id.pair hl)

end

theorem lower_writes {s : Instance → List Address}
    (h : Writes cost (query params) (fun q => code (Rows.mk (s q.1)))) :
    Writes cost (query params) (fun q => code (Rows.mk ((s q.1).map (issue 0)))) :=
  (lower_fast (l:=fun z : Rows Address => z.vals) fast_id).apply
    (u:=fun q : Instance × ℕ => Rows.mk (s q.1)) h

end FourierSchur.MainSpacePrint

end
end
