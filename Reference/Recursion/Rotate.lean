import Reference.Interactions.LayoutReady
import Reference.RowOperations.RowExtensionStop
import Reference.CollectiveSwaps.Paths
import Reference.Recursion.Twin
import Reference.RowOperations.RowRecursionPrintJoin
import Reference.Recursion.Matching

-- Recursive Compiler Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cyclically permute the two disjoint parts of the one-based
alphabet. Inactive cells and the clock are fixed in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Rotation
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint.Split (digitWidth)
open CutWidthProjection (Outputs)
open RowRecursionMerge (raw)
open NandCompiler (ket)
open scoped Classical
variable {M r d : ℕ}

def step (M r d : ℕ) :=
  rule M (2*M+1) (2*M+1) le_rfl true r
    (shift (digitWidth M) 0 r) (shift (digitWidth M) d 0)

theorem up (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) :
    (step M r d).Maps (packet y.1 (raw b y)) (packet y.1 (RowRecursionMerge.shifted b y)) := by sorry

theorem down (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) :
    (step M d r).Maps (packet y.1 (RowRecursionMerge.shifted b y)) (packet y.1 (raw b y)) := by sorry

def gates (hm : 1 ≤ M) (r d : ℕ) : Circuit (Mark.bank M) :=
  wireBridge (step M r d) (step M d r) (positive hm _) (positive hm _) (Nat.lt_succ_self _)
theorem charge (hm : 1 ≤ M) (r d : ℕ) :
    (gates hm r d).length ≤ RowExtensionPrinter.cost M (2*M+1) := by sorry

theorem action (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) :
    run (gates hm r d) (ReachPad (Mark.fits M) (ket (packet y.1 (raw b y)))) =
      ReachPad (Mark.fits M) (ket (packet y.1 (RowRecursionMerge.shifted b y))) := by sorry

variable {L R D : ℕ → ℕ}
theorem print (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => Mark.bank (L q)) (fun q => gates (hm q) (R q) (D q)) := by sorry

end FourierSchur.RecursiveCompiler.Rotation

end
end

-- Recursive Compiler Rotate Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock is fanned out by the layout and erased by its inverse.
Rotate the alphabets in the two residual streams, then stably separate
them into the retained masks and the two unpadded paths. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RecursiveCompiler.Rotation
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint
open CutWidthProjection (Outputs)
open NandCompiler (ket join zeros)
open BitCircuit (code)
open RowRecursionMerge (raw short mask)
open Mark (bank blocks room small nonempty pairFits shuffle large prefixSize source stage)
open InteractionLayerNext (chain Printed)
variable {M r d : ℕ}

def twin (hm : 1 ≤ M) (r d : ℕ) : Circuit (blocks M) :=
  together [] (together (gates hm r d) (gates hm r d))
def joint (hm : 1 ≤ M) (r d : ℕ) : Circuit (Mark.room M) :=
  dagger (shuffle hm) ++ widen (large M) (twin hm r d) ++ shuffle hm

theorem wire (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) :
    run (gates hm r d) (ket (padBits (pairFits M)
      (join (join (code y.1) (Split.word (raw b y))) (zeros 0)))) =
    ket (padBits (pairFits M)
      (join (join (code y.1) (Split.word (RowRecursionMerge.shifted b y))) (zeros 0))) := by sorry

def packed (l : Bits (Stage.size M)) (y : Outputs M r d) :=
  source l y.1 (raw false y) (raw true y)
def rotated (l : Bits (Stage.size M)) (y : Outputs M r d) :=
  source l y.1 (RowRecursionMerge.shifted false y) (RowRecursionMerge.shifted true y)
def decoded (l : Bits (Stage.size M)) (y : Outputs M r d) :=
  Stream.toPair l (code y.1) (mask false y) (mask true y) (short false y) (short true y)

theorem turn (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (joint hm r d) (ReachPad (small M) (ket (packed l y))) =
      ReachPad (small M) (ket (rotated l y)) := by sorry

def read (hm : 1 ≤ M) (r d : ℕ) :=
  chain ⟨_,joint hm r d⟩ ⟨_,Stream.split hm (nonempty hm) (Stage.size M) d⟩

theorem fits (M : ℕ) : Stage.header M ≤ Stream.full M (Stage.size M) (bits M) := by sorry

theorem separate (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (Stream.split hm (nonempty hm) (Stage.size M) d)
      (ReachPad (fits M) (ket (rotated l y))) =
      ReachPad (Stream.right M (Stage.size M) (bits M)) (ket (decoded l y)) := by sorry

theorem action_pair (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (read hm r d).2
      (ReachPad ((small M).trans (le_max_left _ (Stream.full M (Stage.size M) (bits M))))
        (ket (packed l y))) =
      ReachPad ((Stream.right M (Stage.size M) (bits M)).trans (le_max_right (Mark.room M) _))
        (ket (decoded l y)) := by sorry

theorem charge_pair (hm : 1 ≤ M) (r d : ℕ) :
    (read hm r d).2.length ≤
      2*(48+blocks M+2*Stage.header M)+2*RowExtensionPrinter.cost M (2*M+1)+Stream.budget M (Stage.size M) (bits M) := by sorry

variable {L R D : ℕ → ℕ}
theorem joint_print (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => Mark.room (L q)) (fun q => joint (hm q) (R q) (D q)) := by sorry

theorem printed (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => read (hm q) (R q) (D q)) := by sorry

end FourierSchur.RecursiveCompiler.Rotation

end
end

-- Recursive Compiler Recount
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The old upper clock is recovered by scanning one residual stream.
The lower-row marks and the total length stay in place. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Clock
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint
open InteractionLayerNext (Printed)
open RowRecursionMerge (raw)
open CutWidthProjection (Outputs)
open NandCompiler (ket join zeros)
open BitCircuit (code)
variable {M r d : ℕ}

def payload (y : Outputs M r d) :=
  join (Split.word (raw false y)) (Split.word (raw true y))
theorem count (hs : r+d ≤ 2*M) (y : Outputs M r d) :
    Scan.tallied (raw false y) M = y.1.val := by sorry

theorem run_count (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (y : Outputs M r d) :
    run (Scan.gates hm 0) (basisPad (Scan.space M 0) (payload y)) =
      basisPad (Scan.space M 0) (join (code y.1) (payload y)) := by sorry

def room (M : ℕ) := Stage.size M + Scan.space M 0
def size (M : ℕ) := Stage.size M + (Split.span M+Split.span M)
def gates (hm : 1 ≤ M) : Circuit (room M) :=
  widen (le_refl (room M)) (SchurControl.carry (Stage.size M) (Scan.gates hm 0))
theorem short (M : ℕ) : Split.span M+Split.span M ≤ Scan.space M 0 := by sorry

theorem long (M : ℕ) : bits M+(Split.span M+Split.span M) ≤ Scan.space M 0 := by sorry

theorem left (M : ℕ) : size M ≤ room M := by sorry

theorem right (M : ℕ) : Stage.header M ≤ room M := by sorry

theorem restore (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (gates hm) (ReachPad (left M) (ket (join l (payload y)))) =
      ReachPad (right M) (ket (Rotation.packed l y)) := by sorry

theorem clean (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (dagger (gates hm)) (ReachPad (right M) (ket (Rotation.packed l y))) =
      ReachPad (left M) (ket (join l (payload y))) := by sorry

theorem printed {L : ℕ → ℕ} (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => ⟨room (L q),gates (hm q)⟩) := by sorry

end FourierSchur.RecursiveCompiler.Clock

end
end

-- Recursive Compiler Join Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Move the saved length to a fresh lower record after the old upper
length has been erased. This is a copy on the computational basis,
uncomputed in the adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.Clock
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint
open InteractionLayerNext (Printed)
open NandCompiler (join ket zeros)
open AppendRoute (Reg)
open BitCircuit (code)
variable {M : ℕ}

def lower (k : Fin (M+1)) (x y : Reg M) : Bits (Stage.size M) :=
  join (join (code k) (Split.word x)) (Split.word y)
def spare (k : Fin (M+1)) : Bits (Stage.size M) :=
  join (join (code k) (zeros (Split.span M))) (zeros (Split.span M))
def before (k : Fin (M+1)) (x y z t : Reg M) : Bits (size M) :=
  join (lower k x y) (join (Split.word z) (Split.word t))
def extra (M : ℕ) := Stage.size M+size M
def after (k : Fin (M+1)) (x y z t : Reg M) : Bits (extra M) :=
  join (spare k) (before k x y z t)
def taps (M : ℕ) := joinAt (Stage.size M)
  (joinAt (bits M+Split.span M) (joinAt (bits M) id (fun _ => size M)) (fun _ => size M)) id

theorem taps_safe (M : ℕ) : Accepts (size M+2) (extra M) (taps M) := by sorry

def copy (M : ℕ) := tapRule (taps_safe M)
def forget (M : ℕ) :=
  tapRule ((seq_at (Stage.size M) (size M)).weaken (Nat.le_add_right (extra M) 2))

theorem copy_run (k : Fin (M+1)) (x y z t : Reg M) :
    (copy M).Maps (before k x y z t) (after k x y z t) := by sorry

theorem forget_run (k : Fin (M+1)) (x y z t : Reg M) :
    (forget M).Maps (after k x y z t) (before k x y z t) := by sorry

def bank (M : ℕ) := size M+extra M+2+1
theorem small (M : ℕ) : size M ≤ bank M := by sorry

theorem large (M : ℕ) : extra M ≤ bank M := by sorry

theorem nonempty (hm : 1≤M) : 0 < size M := by sorry

theorem memory (hm : 1≤M) : 0 < extra M := by sorry

def fill (hm : 1≤M) : Circuit (bank M) :=
  wireBridge (copy M) (forget M) (nonempty hm) (memory hm) (Nat.lt_succ_self _)

theorem charge (hm : 1≤M) : (fill hm).length ≤ 48+size M+2*extra M := by sorry

theorem fill_run (hm : 1≤M) (k : Fin (M+1)) (x y z t : Reg M) :
    run (fill hm) (ReachPad (small M) (ket (before k x y z t))) =
      ReachPad (large M) (ket (after k x y z t)) := by sorry

theorem room_eq (M : ℕ) : extra M = Stream.space M (Stage.size M) (bits M) (Split.span M) := by sorry

theorem copy_pair (hm : 1≤M) (k : Fin (M+1)) (x y z t : Reg M) :
    run (fill hm) (ReachPad (small M) (ket (before k x y z t))) =
      ReachPad ((room_eq M).symm.trans_le (large M))
        (ket (Stream.toPair (spare k) (code k) x y z t)) := by sorry

end FourierSchur.RecursiveCompiler.Clock

end
end

-- Recursive Compiler Repack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Insert on the matched residual pairs. The guard clock is recovered
from the upper stream. The old lower record is consumed by the inverse
stable split and replaced with the empty record of the correct length. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform RowExtensionPrinter RowRecursionPrint
open NandCompiler (join ket zeros)
open BitCircuit (code)
open AppendInsert (Key record lowerReg lowerReg_eq)
open RowRecursionMerge (raw)
open InteractionLayerNext (PortAction chain chain_action)
variable {M r d h v : ℕ}

def head (k : Key M) := Clock.lower k.1 (record k false) (record k true)

theorem blank (k : Fin (M+1)) : head (Tail.blank k) = Clock.spare k := by sorry

def first (a : Pair M r d h v) :=
  Rotation.packed (head (left a).val.1) (left a).val.2
def middle (a : Pair M r d h v) :=
  join (head (left a).val.1) (Clock.payload (left a).val.2)
def ready (a : Pair M r d h v) :=
  let s := (left a).val.1
  let z := (left a).val.2
  Stream.toPair (Clock.spare s.1) (code s.1) (record s false) (record s true)
    (raw false z) (raw true z)
def last (a : Pair M r d h v) :=
  Rotation.packed (head (Tail.blank (right a).val.1)) (right a).val

theorem prep (hm : 1≤M) (a : Pair M r d h v) :
    run (Clock.fill hm) (ReachPad (Clock.small M) (ket (middle a))) =
      ReachPad ((Clock.room_eq M).symm.trans_le (Clock.large M)) (ket (ready a)) := by sorry

theorem place (hm : 1≤M) (hs : r+(d+h)≤2*M) (a : Pair M r d h v) :
    run (dagger (Stream.split hm (Mark.nonempty hm) (Stage.size M) (r+d)))
      (ReachPad (Stream.right M (Stage.size M) (bits M)) (ket (ready a))) =
    ReachPad (Rotation.fits M) (ket (last a)) := by sorry

def gates (hm : 1≤M) (r d : ℕ) :=
  chain ⟨_,dagger (Clock.gates hm)⟩ (chain ⟨_,Clock.fill hm⟩
    ⟨_,dagger (Stream.split hm (Mark.nonempty hm) (Stage.size M) (r+d))⟩)

theorem action (hm : 1≤M) (hs : r+(d+h)≤2*M) (v : ℕ) :
    PortAction (gates hm r d).2
      (fun a : Pair M r d h v => ket (first a)) (fun a => ket (last a)) 0 := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Clean Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary generator for every gate in the residual insertion,
including erasure of the redundant clock and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RecursiveCompiler
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext (PortAction chain chain_action Printed chain_printed)
open RowExtensionPrinter
open RowRecursionPrint (bits bits_fast)

open NandCompiler (ket)
variable {L R D H : ℕ → ℕ}

namespace Clock
theorem size_fast (m : Fast L) : Fast (fun q => size (L q)) := by sorry

theorem extra_fast (m : Fast L) : Fast (fun q => extra (L q)) := by sorry

theorem bank_fast (m : Fast L) : Fast (fun q => bank (L q)) := by sorry

theorem copy_fields {A B C D : ℕ → ℕ} (ha : Fast A) (hb : Fast B) (hc : Fast C) (hd : Fast D) :
    TableBits (fun q => joinAt (A q)
      (joinAt (B q) (joinAt (C q) id (fun _ => D q)) (fun _ => D q)) id) := by sorry

theorem copy_fast (m : Fast L) : TableBits (fun q => Clock.taps (L q)) := by sorry

theorem binary (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => ⟨bank (L q),fill (hm q)⟩) := by sorry

end Clock

namespace Insertion
def undo (f : Tail.Body) : Tail.Body := ⟨f.1,dagger f.2⟩
theorem inverse_print {F : ℕ → Tail.Body} (h : Printed F) : Printed (fun z => undo (F z)) := by sorry

theorem printed (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => gates (hm q) (R q) (D q)) := by sorry

variable {M r d h v : ℕ}
def merge (hm : 1≤M) (r d h : ℕ) :=
  chain (undo (Rotation.read hm r d)) (chain (gates hm r d) (Rotation.read hm r (d+h)))
def startBits (a : Pair M r d h v) := Rotation.decoded (head (left a).val.1) (left a).val.2
def endBits (a : Pair M r d h v) := Rotation.decoded (head (Tail.blank (right a).val.1)) (right a).val

theorem merge_run (hm : 1≤M) (hs : r+(d+h)≤2*M) (v : ℕ) :
    PortAction (merge hm r d h).2
      (fun a : Pair M r d h v => ket (startBits a)) (fun a => ket (endBits a)) 0 := by sorry

theorem merge_printed (m : Fast L) (r : Fast R) (d : Fast D) (h : Fast H) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => merge (hm q) (R q) (D q) (H q)) := by sorry

end Insertion
end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Pair Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert both row streams to one-based digits and erase the common
length. The inverse recomputes the length from the nonzero positions. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform RowExtensionPrinter RowRecursionPrint
open NandCompiler (ket join zeros)
open BitCircuit (code)
open LabelConversion (Packed)
open AppendRoute (path)
open RowRecursionPath (path_pos)
variable {M k d : ℕ}

def rows (M : ℕ) (p : HeckeEncoding.Labels k d) :=
  join (Split.word (path M p false)) (Split.word (path M p true))

theorem restore_length (hm : 1 ≤ M) (hd : d≤2*M) (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    run (Scan.gates hm 0) (ReachPad (Clock.short M) (ket (rows M p))) =
      ReachPad (Clock.long M) (ket (join (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) (rows M p))) := by sorry

def clockSpace (M : ℕ) := 0+bits M
def lane (M : ℕ) := RowExtensionPrinter.space M (M+1)
def stageWidth (M : ℕ) := Layout.work (clockSpace M) (lane M)
def inputRoom (M : ℕ) := Load.room 0 (bits M) (M*bits M) (clockSpace M) (lane M)
def outputRoom (M : ℕ) := Layout.room 0 (bits M) 0 (Split.span M) (clockSpace M) (lane M)
theorem start (M : ℕ) : bits M+M*bits M ≤ lane M := by sorry

theorem final (M : ℕ) : bits M+0+Split.span M ≤ lane M := by sorry

def enter (hm : 1≤M) : Circuit (inputRoom M) :=
  Load.circuit (Mark.nonempty hm) (show 0+bits M ≤ clockSpace M from le_rfl) (start M)
def leave (hm : 1≤M) : Circuit (outputRoom M) :=
  Layout.circuit (Mark.nonempty hm) (show 0+bits M ≤ clockSpace M from le_rfl) (final M)
def laneGate (hm : 1 ≤ M) : Circuit (lane M) :=
  converter hm (show M+1 ≤ 2*M+1 by omega) 0 (M+1)
def changeBoth (hm : 1 ≤ M) : Circuit (stageWidth M) :=
  together [] (together (laneGate hm) (laneGate hm))

def packedRows (hk : k≤M) (p : HeckeEncoding.Labels k d) (b : Bool) :=
  code (⟨letters hk p b⟩ : Packed M (Fin (M+1)))
def input (hk : k≤M) (p : HeckeEncoding.Labels k d) :=
  Load.banks (show 0+bits M ≤ clockSpace M from le_rfl) (start M) (zeros 0)
    (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) (packedRows hk p false) (packedRows hk p true)
def output (hk : k≤M) (p : HeckeEncoding.Labels k d) :=
  Layout.banks (show 0+bits M ≤ clockSpace M from le_rfl) (final M) (zeros 0)
    (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) (zeros 0) (zeros 0)
    (Split.word (path M p false)) (Split.word (path M p true))

theorem singleLine (hm : 1≤M) (hd : d≤2*M) (hk : k≤M) (p : HeckeEncoding.Labels k d) (b : Bool) :
    let z := code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))
    run (laneGate hm) (ket (padBits (start M) (join z (packedRows hk p b)))) =
      ket (padBits (final M) (join (join z (zeros 0)) (Split.word (path M p b)))) := by sorry

theorem change_run (hm : 1≤M) (hd : d≤2*M) (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    run (changeBoth hm) (ket (input hk p)) = ket (output hk p) := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Path Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pack and unpack the path register in place. Both clocks introduced
by the two copies of the row conversion are uncomputed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform RowExtensionPrinter RowRecursionPrint
open NandCompiler (ket join zeros)
open BitCircuit (code)
open InteractionLayerNext (PortAction chain chain_action)
open CutWidthProjection (Inputs)
variable {M d k w : ℕ}

theorem a₁ (M : ℕ) : pairSize M ≤ inputRoom M := by sorry

theorem a₂ (M : ℕ) : stageWidth M ≤ inputRoom M := by sorry

theorem a₃ (M : ℕ) : stageWidth M ≤ outputRoom M := by sorry

theorem a₄ (M : ℕ) : bits M+(Split.span M+Split.span M) ≤ outputRoom M := by sorry

def marked (hk : k≤M) (p : HeckeEncoding.Labels k d) :=
  join (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) (rows M p)

theorem enter_run (hm : 1≤M) (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    run (enter hm) (ReachPad (a₁ M) (ket (pair hk p))) =
      ReachPad (a₂ M) (ket (input hk p)) := by sorry

theorem leave_run (hm : 1≤M) (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    run (leave hm) (ReachPad (a₃ M) (ket (output hk p))) =
      ReachPad (a₄ M) (ket (marked hk p)) := by sorry

def body (hm : 1≤M) :=
  chain ⟨_,enter hm⟩ (chain ⟨_,changeBoth hm⟩ (chain ⟨_,leave hm⟩ ⟨_,dagger (Scan.gates hm 0)⟩))
def route (hm : 1≤M) := chain ⟨_,convert hm⟩ (body hm)

theorem port (hm : 1≤M) (hd : d≤2*M) (w : ℕ) :
    PortAction (route hm).2
      (fun q : Inputs M d w => ket (RectEncoder.input (AppendPort.label q)))
      (fun q => ket (rows M q.2.val)) 0 := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end
