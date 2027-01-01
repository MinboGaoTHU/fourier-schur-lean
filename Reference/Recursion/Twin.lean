import Reference.CollectiveSwaps.Paths
import Reference.RowOperations.RowExtensionPrinterChain
import Reference.Interactions.WindowMarks
import Reference.Interactions.LedgerNarrow
import Reference.Gaussian.StatePreparation
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Interactions.NextBandFinish
import Reference.AlphabetCircuits.GridRequestTM
set_option Elab.async true

-- Recursive Compiler Twin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both mark banks are lifted at once. The routing circuit copies the
length into the two work banks and erases both copies when it returns. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6800
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Mark
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint
open RowRecursionSplit (marks)
open AlphabetMask (Mask)
open BitCircuit (code)
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed)
variable {M r d c m n : ℕ}
def prefixSize (M : ℕ) := Stage.size M+bits M
def blocks (M : ℕ) := Layout.work (prefixSize M) (bank M)
def room (M : ℕ) := Layout.room (Stage.size M) (bits M) (Split.span M) 0 (prefixSize M) (bank M)
theorem small (M : ℕ) : Stage.header M ≤ room M := by sorry

theorem large (M : ℕ) : blocks M ≤ room M := by sorry

theorem nonempty (hm : 1 ≤ M) : 0 < bits M := by sorry

theorem pairFits (M : ℕ) : bits M+Split.span M+0 ≤ bank M := by sorry

def shuffle (hm : 1 ≤ M) : Circuit (room M) :=
  Layout.circuit (nonempty hm) (show Stage.size M+bits M ≤ prefixSize M from le_rfl) (pairFits M)
def twin (hm : 1 ≤ M) (d c : ℕ) : Circuit (blocks M) :=
  together [] (together (wire hm d c) (wire hm d c))
def circuit (hm : 1 ≤ M) (d c : ℕ) : Circuit (room M) :=
  dagger (shuffle hm) ++ widen (large M) (twin hm d c) ++ shuffle hm

def source (l : Bits (Stage.size M)) (k : Fin (M+1)) (x y : AppendRoute.Reg M) :
    Bits (Stage.header M) :=
  join (join l (code k)) (join (Split.word x) (Split.word y))
def stage (l : Bits (Stage.size M)) (k : Fin (M+1)) (x y : AppendRoute.Reg M) : Bits (blocks M) :=
  Layout.banks (show Stage.size M+bits M ≤ prefixSize M from le_rfl) (pairFits M)
    l (code k) (Split.word x) (Split.word y) (zeros 0) (zeros 0)

theorem joinEnd (x : Bits n) (e : Bits 0) : join x e = x := by sorry

theorem output (hm : 1 ≤ M) (l : Bits (Stage.size M)) (k : Fin (M+1))
    (x y : AppendRoute.Reg M) :
    run (shuffle hm) (ReachPad (large M) (ket (stage l k x y))) =
      ReachPad (small M) (ket (source l k x y)) := by sorry

theorem run_single (hm : 1 ≤ M) (k : Fin (M+1)) (a : Mask k.val r m)
    (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (wire hm d c) (ket (padBits (pairFits M)
      (join (join (code k) (Split.word (marks M d a))) (zeros 0)))) =
    ket (padBits (pairFits M) (join (join (code k) (Split.word (marks M c a))) (zeros 0))) := by sorry

theorem run_twin (hm : 1 ≤ M) (l : Bits (Stage.size M)) (k : Fin (M+1))
    (x y : Mask k.val r m) (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (twin hm d c) (ket (stage l k (marks M d x) (marks M d y))) =
      ket (stage l k (marks M c x) (marks M c y)) := by sorry

theorem action (hm : 1 ≤ M) (l : Bits (Stage.size M)) (k : Fin (M+1))
    (x y : Mask k.val r m) (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (circuit hm d c) (ReachPad (small M) (ket (source l k (marks M d x) (marks M d y)))) =
      ReachPad (small M) (ket (source l k (marks M c x) (marks M c y))) := by sorry

theorem fee (hm : 1 ≤ M) (d c : ℕ) :
    (circuit hm d c).length ≤ 2*(48+blocks M+2*Stage.header M)+2*cost M (2*M+1) := by sorry

section
variable {L D C : ℕ → ℕ}
theorem prefix_fast (hl : Fast L) : Fast (fun q => prefixSize (L q)) := by sorry

theorem blocks_fast (hl : Fast L) : Fast (fun q => blocks (L q)) := by sorry

theorem room_fast (hl : Fast L) : Fast (fun q => room (L q)) := by sorry

theorem twin_print (hl : Fast L) (hd : Fast D) (hc : Fast C) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => blocks (L q)) (fun q => twin (hm q) (D q) (C q)) := by sorry

theorem circuit_print (hl : Fast L) (hd : Fast D) (hc : Fast C) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => room (L q)) (fun q => circuit (hm q) (D q) (C q)) := by sorry

end
end FourierSchur.RecursiveCompiler.Mark

end
end

-- Recursive Compiler Insert TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Gate counts and a single bidirectional binary generator for paired
stream insertion. All dimensions and thresholds are independent inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Stream
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint InteractionLayerNext
variable {M u w t : ℕ} {L U W T : ℕ → ℕ}

def budget (M u w : ℕ) :=
  48+work M u w + 2*space M u w 0 +
  2*(24*Split.fee M+Split.span M+2*Split.length M) +
  (48+work M u w + 2*space M u w (Split.span M))

theorem cost (hm : 1≤M) (hw : 0<w) (u t : ℕ) :
    (split hm hw u t).length ≤ budget M u w := by sorry

theorem width_fast (m : Fast L) (u : Fast U) (w : Fast W) :
    Fast (fun q => full (L q) (U q) (W q)) := by sorry

theorem print (m : Fast L) (u : Fast U) (w : Fast W) (t : Fast T)
    (hm : ∀ q, 1≤L q) (hw : ∀ q, 0<W q) :
    Uniform parameters (fun q => full (L q) (U q) (W q))
      (fun q => split (hm q) (hw q) (U q) (T q)) := by sorry

theorem printed (m : Fast L) (u : Fast U) (w : Fast W) (t : Fast T)
    (hm : ∀ q, 1≤L q) (hw : ∀ q, 0<W q) :
    Printed (fun q => ⟨full (L q) (U q) (W q),split (hm q) (hw q) (U q) (T q)⟩) := by sorry

end FourierSchur.RecursiveCompiler.Stream

end
end

-- Recursive Compiler Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2 in position-major order. Both sides use the same letter
address as the physical halving loop. No permutation adapter is executed. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter
open NandCompiler (join ket)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open RowRecursionSplit (leftInput rightInput)
open RowRecursion (Upper liftWords lengthField clocks)
open RowRecursionLedger.Stage (Basis index weight Pairs)
open RowRecursionBoundary (block_column)
open AppendInsert (Source Key upperWords key restrict)
open AlphabetMask (Pair Paired mergePair low pair_injective)
open RowCut (Words)
open CutWidthProjection (Inputs)
open CutLaw (act act_apply)
open BitCircuit (code)
open RowHalvingPrint (enc pairBits)
variable {M r d h w v : ℕ} {t : ℝ}

def column (hd : 2 ≤ d) (t : ℝ) (q : Inputs M d w) : Space (pairBits M d) :=
  ∑ z : Pair q.1.val d, HeckeFactor.encode q.1.val d t z q.2.val •
    ket (enc M hd ⟨q.1,z⟩)

def recordBits (s : Key M) : Bits (Stage.pairSize M) :=
  join (RowRecursionPrint.Split.word (AppendInsert.record s false))
    (RowRecursionPrint.Split.word (AppendInsert.record s true))

def entry (hd : 2 ≤ d) (t : ℝ) (ψ : Words (Source M r d h w)) : Space (Stage.entrance M r d) :=
  ∑ x, ψ x • front (recordBits (key (r+d) x))
    (column (show 2 ≤ r+d by omega) t (restrict r d h x))

def middle (hd : 2 ≤ d) (i : Upper M r d) : Bits (Guard.size M (Stage.header M) (Stage.body M d)) :=
  code (Ports.back hd i)

theorem middle_inj (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Function.Injective (middle (M:=M) (r:=r) hd) := by sorry

theorem entry_column (hd : 2 ≤ d) (ht : 0 < t) (s : Key M) (q : Inputs M (r+d) w) :
    front (recordBits s) (column (show 2 ≤ r+d by omega) t q) =
      ∑ z : Paired q.1.val r d, HeckeFactor.split (low r d) q.1.val t z q.2.val •
        ket (code (Ports.front hd (⟨s,q.1,z⟩ : Upper M r d))) := by sorry

theorem entry_sum (hd : 2 ≤ d) (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    entry hd t ψ = ∑ x, ψ x • ∑ z : Pairs x, weight t x z •
      ket (Stage.packed hd (⟨x,z⟩ : Basis M r d h w)) := by sorry

theorem middle_column (hd : 2 ≤ d) (x : Source M r d h w) :
    (∑ i, upperWords M w r d h t i x • ket (middle hd i)) =
      ∑ z : Pairs x, weight t x z • ket (middle hd (index ⟨x,z⟩)) := by sorry

theorem middle_sum (hd : 2 ≤ d) (ψ : Words (Source M r d h w)) :
    liftWords (middle hd) (act (upperWords M w r d h t) ψ) =
      ∑ x, ψ x • ∑ z : Pairs x, weight t x z • ket (Stage.raw hd (⟨x,z⟩ : Basis M r d h w)) := by sorry

theorem split_run (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    run (Stage.separate hm hn) (ReachPad (Stage.sepIn M r d) (entry hd t ψ)) =
      ReachPad (Stage.sepOut M r d) (liftWords (middle hd) (act (upperWords M w r d h t) ψ)) := by sorry

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Image
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify the actual compact output with a masked sum of columns on
the narrow decoder's capacity. The sum runs over the width projection. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 6350
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter
open NandCompiler (join ket)
open RectShift (front front_ket)
open RowRecursionSplit (leftInput rightInput marks)
open RowRecursion (Upper liftWords lengthField clocks TagReg lowerClock)
open RowRecursionBoundary (block_column Live res fit)
open AppendInsert (Source upperEncoder preGood encoder preWidth length_test)
open RowCut (Words)
open CutLaw (act act_apply)
open BitCircuit (code)
variable {M r d h w v : ℕ} {t : ℝ}

def label (a : TagReg M) : Bits (Stage.header M) :=
  code (((((a.1.1,LabelConversion.Packed.mk a.1.2.1),LabelConversion.Packed.mk a.1.2.2),a.2.1),
    (LabelConversion.Packed.mk a.2.2.1,LabelConversion.Packed.mk a.2.2.2)))

def smallBits (hd : 2 ≤ d) (N : ℕ) (i : Upper M r d) :=
  Resize.data hd N (label (clocks i)) i.2.2.2.1 i.2.2.2.2

theorem encoded (hd : 2 ≤ d) (k : Fin (M+1)) (x y : Tableaux.Word k.val d)
    (l : Bits v) :
    join l (RowHalvingPrint.enc M hd ⟨k,(x,y)⟩) = Resize.data hd M l x y := by sorry

theorem same (hd : 2 ≤ d) (i : Upper M r d) :
    middle hd i = smallBits hd M i := by sorry

def tags (i : Live M r d v) :=
  label (M:=M) (lowerClock i.val.1,i.val.2.1,marks M d i.val.2.2.1.2.1,
    marks M d i.val.2.2.1.2.2)

theorem live (hd : 2 ≤ d) (i : Live M r d v) :
    ∑ j, upperEncoder M r d t j i.val • ket (smallBits hd (d*v) j) =
      front (tags i) (column hd t (fit (res i))) := by sorry

def projected (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  act (upperEncoder M r d t) (preGood M w r d h v t ψ)

def outgoing (hd : 2 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
    front (tags i) (column hd t (fit (res i)))

theorem distribute {I : Type} [Fintype I] {n : ℕ} (e : I → Space n)
    (f : I → ℂ) (a : ℂ) :
    ∑ i, (f i * a) • e i = a • ∑ i, f i • e i := by sorry

theorem aligned (hd : 2 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    liftWords (smallBits hd (d*v)) (projected t v ψ) = outgoing hd t v ψ := by sorry

end FourierSchur.RecursiveCompiler
end

noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter
open RectShift (front)
open RowRecursionBoundary (Live res fit)
open RowRecursion (liftWords lift_norm raw_inj)
open AppendInsert (Source preGood)
open RowCut (Words)
open CutWidthProjection (Inputs)
variable {M r d w h v : ℕ} {t : ℝ}

theorem entry_norm (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) : ‖entry hd t ψ‖ = ‖ψ‖ := by sorry

def full (hd : 2 ≤ d) (s t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
    front (tags i) (column hd s (res i))

def narrow (hd : 2 ≤ d) (s t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
    front (tags i) (column hd s (fit (res i)))

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One circuit for splitting, testing and changing the two capacities.
All statements refer to the very same gate sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursion (Upper liftWords)
open AppendInsert (Source upperWords)
open RowCut (Words)
open CutLaw (act)
open NandCompiler (ket)
variable {M r d h w v N : ℕ} {t : ℝ}

abbrev area (M r d N : ℕ) := max (Stage.sepSize M r d) (Cut.room (Stage.header M) M N d+3)
def gates (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (N : ℕ) : Circuit (area M r d N) :=
  widen (le_max_left _ _) (Stage.separate hm hn) ++
    widen (le_max_right _ _) (Cut.gates (Stage.tagPos hm) M N d)
theorem first (M r d N : ℕ) : Stage.entrance M r d ≤ area M r d N := by sorry

theorem last (M r d N : ℕ) : Resize.size (Stage.header M) N d ≤ area M r d N := by sorry

theorem guardLeft (M N d : ℕ) : Resize.size (Stage.header M) M d ≤ Cut.room (Stage.header M) M N d+3 := by sorry

theorem guardRight (M N d : ℕ) : Resize.size (Stage.header M) N d ≤ Cut.room (Stage.header M) M N d+3 := by sorry

theorem active_output (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (Cut.gates (Stage.tagPos hm) M (d*v) d)
      (ReachPad (guardLeft M (d*v) d) (liftWords (middle hd) (projected t v ψ))) =
    ReachPad (guardRight M (d*v) d) (outgoing hd t v ψ) := by sorry

def transport (hm : 1 ≤ M) (r d N : ℕ) (z : Space (Resize.size (Stage.header M) M d)) :=
  ReachPad (le_max_right (Stage.sepSize M r d) _)
    (run (Cut.gates (Stage.tagPos hm) M N d) (ReachPad (guardLeft M N d) z))

theorem send (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (N : ℕ) (ψ : Words (Source M r d h w)) :
    run (gates hm hn N) (ReachPad (first M r d N) (entry hd t ψ)) =
      transport hm r d N (liftWords (middle hd) (act (upperWords M w r d h t) ψ)) := by sorry

theorem accept (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    transport hm r d (d*v) (liftWords (middle hd) (projected t v ψ)) =
      ReachPad (last M r d (d*v)) (outgoing hd t v ψ) := by sorry

theorem certificate (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    let c := gates hm hn (d*v)
    let x := ReachPad (first M r d (d*v)) (entry hd t ψ)
    let y := ReachPad (last M r d (d*v)) (outgoing hd t v ψ)
    let e := ‖act (upperWords M w r d h t) ψ - projected t v ψ‖
    ‖run c x-y‖ = e ∧ ‖run (dagger c) y-x‖ = e := by sorry

end FourierSchur.RecursiveCompiler
end

/-! The second call is made at M, with all M letters. Only when it has
returned do we narrow to d*v and expose the true rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open RowRecursionBoundary (Live res fit packed)
open RowRecursion (liftWords lift_norm raw_inj)
open AppendInsert (Source preGood)
open RowCut (Words)
open CutWidthProjection (Inputs)
variable {M r d w h v : ℕ} {t : ℝ}

theorem cut_column (hm : 1 ≤ M) (hd : 2 ≤ d) (s : ℝ) (q : Inputs M d v)
    (l : Bits (Stage.header M)) :
    run (Cut.gates (Stage.tagPos hm) M (d*v) d)
      (ReachPad (show Stage.header M + RowHalvingPrint.pairBits M d ≤ _ from guardLeft M (d*v) d) (front l (column hd s q))) =
    ReachPad (show Stage.header M + RowHalvingPrint.pairBits (d*v) d ≤ _ from guardRight M (d*v) d) (front l (column hd s (fit q))) := by sorry

theorem cut_all (hm : 1 ≤ M) (hd : 2 ≤ d) (s t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (Cut.gates (Stage.tagPos hm) M (d*v) d)
      (ReachPad (show Stage.header M + RowHalvingPrint.pairBits M d ≤ _ from guardLeft M (d*v) d) (full hd s t v ψ)) =
    ReachPad (show Stage.header M + RowHalvingPrint.pairBits (d*v) d ≤ _ from guardRight M (d*v) d) (narrow hd s t v ψ) := by sorry

theorem full_eq (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    full hd t t v ψ = liftWords (middle hd) (projected t v ψ) := by sorry

theorem full_norm (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) : ‖full hd t t v ψ‖ ≤ ‖ψ‖ := by sorry

end FourierSchur.RecursiveCompiler
end

/-! Gate and workspace bound for the same splitter and controlled
capacity converter, including the inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance)
open InteractionLayerNext (Printed)
variable {M r d N : ℕ} {L R D B : ℕ → ℕ}

theorem widths (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M) :
    Resize.size (Stage.header M) N d ≤ 10*allowance M := by sorry

theorem control_size (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M) :
    Cut.room (Stage.header M) M N d+3 ≤ 30*allowance M ∧
    (Cut.gates (Stage.tagPos hm) M N d).length ≤ 3000*allowance M := by sorry

theorem bill (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M) :
    let c := gates hm hn N
    c.length + 6*area M r d N ≤ AppendRoute.fee M ∧
    (dagger c).length + 6*area M r d N ≤ AppendRoute.fee M := by sorry

theorem dimension_fast (m : Fast L) (r : Fast R) (d : Fast D) (n : Fast B) :
    Fast (fun q => area (L q) (R q) (D q) (B q)) := by sorry

theorem print (m : Fast L) (r : Fast R) (d : Fast D) (n : Fast B)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => area (L q) (R q) (D q) (B q))
      (fun q => gates (hm q) (hn q) (B q)) := by sorry

theorem printed (m : Fast L) (r : Fast R) (d : Fast D) (n : Fast B)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Printed (fun q => ⟨area (L q) (R q) (D q) (B q),gates (hm q) (hn q) (B q)⟩) := by sorry

end FourierSchur.RecursiveCompiler
end

end

-- Recursive Compiler Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The letter-by-letter physical interface coincides with that of the
halving and deformation machines. Logical transport never enters the gate
list or the binary printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter
open RectShift (front)
open RowRecursionBoundary (Live res fit)
open RowRecursion (liftWords lift_norm raw_inj)
open AppendInsert (Source preGood)
open RowCut (Words)
open CutWidthProjection (Inputs)
variable {M r d w h v : ℕ} {t : ℝ}

theorem order_eq (hd : 2 ≤ d) (t : ℝ) (q : Inputs M d w) :
    column hd t q = InteractionLayerNext.Order.column (by omega) t q := by sorry

theorem entry_order (hd : 2 ≤ d) (t : ℝ) (ψ : Words (Source M r d h w)) :
    entry hd t ψ =
      ∑ x, ψ x • front (recordBits (AppendInsert.key (r+d) x))
        (InteractionLayerNext.Order.column (show 1 ≤ r+d by omega) t (AppendInsert.restrict r d h x)) := by sorry

theorem narrow_order (hd : 2 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    narrow hd 1 t v ψ =
      ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
        front (tags i) (InteractionLayerNext.Order.output (show 1 ≤ d by omega)
          (AppendPort.label (fit (res i)))) := by sorry

end FourierSchur.RecursiveCompiler

namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter NandCompiler
open BitCircuit (code width code_loc loc)
open AppendRoute (Reg Digit)
open RowRecursionPrint.Split (word span)
open RowHalving (amplitude)
open InitLaunch (Domain)
open RowCut (Words)
open CutWidthProjection (Inputs)
open RectShift (front)
open RectMiddle (front_sum front_smul)
open AppendInsert (Source)
variable {M r d h v : ℕ}

theorem word_zero (x : Reg M) (hx : code x = zeros _) : word x = zeros (span M) := by sorry

theorem lower_zero (r d h : ℕ) (q : Inputs M (r+d) v) :
    recordBits (AppendInsert.key (r+d) (AppendPort.weaken r d h q)) = zeros (Stage.pairSize M) := by sorry

def weak (r d h : ℕ) (x : Domain M (r+d) v) : Words (Source M r d h v) :=
  WithLp.toLp 2 (fun j => ∑ i, if j = AppendPort.weaken r d h i then amplitude x i else 0)

def permuted (hd : 2 ≤ r) (x : Domain M r v) : Space (RowHalvingPrint.pairBits M r) :=
  PulseRoutePlace.transport (InteractionLayerNext.Order.order M r).symm (RowHalving.permutation hd x)

theorem permuted_norm (hd : 2 ≤ r) (x : Domain M r v) : ‖permuted hd x‖ = 1 := by sorry

theorem weak_grouped {n : ℕ} (h : ℕ) (x : Domain M (r+d) v)
    (F : Source M r d h v → Space n) :
    ∑ j, weak r d h x j • F j =
      ∑ i, amplitude x i • F (AppendPort.weaken r d h i) := by sorry

theorem lift_self (x : Inputs M r v) : RowHalving.liftLabel (le_refl r) x = x := by sorry

theorem permuted_sum (hd : 2 ≤ r) (x : Domain M r v) :
    permuted hd x = ∑ i, amplitude x i • column hd 1 i := by sorry

theorem weak_entry (hd : 2 ≤ d) (h : ℕ) (x : Domain M (r+d) v) :
    entry hd 1 (weak r d h x) =
      front (zeros (Stage.pairSize M)) (permuted (show 2 ≤ r+d by omega) x) := by sorry

theorem weak_norm (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (h : ℕ) (x : Domain M (r+d) v) :
    ‖weak r d h x‖ = 1 := by sorry

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed split and narrow pair interface share their job with
the terminal row transformation of Algorithm 5.3. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model EffectiveLibraryBits
open InteractionLayerNext (Printed)
open RowExtension.Integrated (expand room fields fields_fast leading)
open RowRecursionPrice (Input retained delta boundary width)
open RowRecursion (tested_error pass_on_good flag_inj lift_distance)
open AppendInsert (parameter parameter_gt Source upperWords)
open CutLaw (act)
open CutWidth (cutoff)
open RowCut (Words)
variable {L M u s w h v Δ r : ℕ} {A C L' : ℝ}

theorem error (hL : 1 ≤ L') (hC : (M:ℝ) ≤ Real.exp (C*L'))
    (hA : 840+5*C+A ≤ L') (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let t := parameter L' Δ
    let v := cutoff M (r+2*Δ) w
    ‖act (upperWords M w r (2*Δ) h t) ψ - projected t v ψ‖ ≤ Real.exp (-A*L') * ‖ψ‖ := by sorry

def device (M r d N : ℕ) : Σ n, Circuit n :=
  ⟨area (expand M r d) r d N,gates (le_max_left _ _) (room M r d) N⟩
def cap (z : ℕ) :=
  let L := z.unpair.1.unpair.2
  let M := z.unpair.2.unpair.1.unpair.1
  let u := z.unpair.2.unpair.1.unpair.2
  let w := z.unpair.2.unpair.2.unpair.2
  boundary L M u w
def printer (z : ℕ) :=
  device (fields z).1 (fields z).2.1 (fields z).2.2 (cap z)

theorem cap_fast : Fast cap := by sorry

theorem device_printed {M R D N : ℕ → ℕ} (m : Fast M) (r : Fast R) (d : Fast D) (n : Fast N) :
    Printed (fun q => device (M q) (R q) (D q) (N q)) := by sorry

theorem binary : Printed printer := by sorry

def selected (x : Input L M u s w) : Σ n, Circuit n :=
  let hm := (RowRecursionPrice.scale x).2.2.2
  let hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
  ⟨area M (retained L u) (2*delta L u) (boundary L M u w),
    gates hm (by omega : retained L u+2*delta L u ≤ 2*M) (boundary L M u w)⟩

theorem exact_job (x : Input L M u s w) (N : ℕ) :
    printer (InteractionLayerNext.Rows.pack N L M u s w) = selected x := by sorry

theorem cost (x : Input L M u s w) :
    let c := selected x
    c.2.length + 6*c.1 ≤ AppendRoute.fee M ∧
      (dagger c.2).length + 6*c.1 ≤ AppendRoute.fee M := by sorry

end FourierSchur.RecursiveCompiler
end

/-! Both row jobs and the terminal inverse job execute the same printed
circuit. The bound holds for arbitrary coherent source amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model EffectiveLibraryBits InteractionLayerNext
open RowRecursionPrice (Input retained delta boundary width)
open RowHalvingScale (base)
open AppendInsert (Source parameter parameter_gt)
open RowCut (Words)
open PermutationNetwork (job)
variable {L M u s w i a : ℕ} {A B : ℝ}

abbrev Labels (L M u s w : ℕ) := Source M (retained L u) (2*delta L u) (s-u) w
def pairStep {n : ℕ} (c : Circuit n) (p q : Space n) (e : ℝ) :=
  ‖run c p-q‖ ≤ e ∧ ‖run (dagger c) q-p‖ ≤ e

def Acts (x : Input L M u s w) (z : Σ n, Circuit n) (ε : ℝ) : Prop :=
  let hd : 2 ≤ 2*delta L u := by have := (RowRecursionPrice.cut_ok x).2.1; omega
  let t := parameter L (delta L u)
  let v := width M u w
  ∃ ha : RowExtensionPrinter.Stage.entrance M (retained L u) (2*delta L u) ≤ z.1,
    ∃ hb : Resize.size (RowExtensionPrinter.Stage.header M) (boundary L M u w) (2*delta L u) ≤ z.1,
    ∀ ψ : Words (Labels L M u s w),
    let p := ReachPad ha (entry hd t ψ)
    let q := ReachPad hb (outgoing hd t v ψ)
    pairStep z.2 p q (ε*‖ψ‖)

theorem matching_action {r h d : ℕ} {t ε : ℝ} (hm : 1 ≤ M) (hd : 2 ≤ d)
    (hn : r+d ≤ 2*M) (ht : 0 < t) (v : ℕ) (ψ : Words (Source M r d h w))
    (hε : ‖CutLaw.act (AppendInsert.upperWords M w r d h t) ψ - projected t v ψ‖ ≤ ε) :
    let c := gates hm hn (d*v)
    let p := ReachPad (first M r d (d*v)) (entry hd t ψ)
    let q := ReachPad (last M r d (d*v)) (outgoing hd t v ψ)
    pairStep c p q ε := by sorry

theorem terminal_error (x : Input L M u s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ (L:ℝ)) (ψ : Words (Labels L M u s w)) :
    let r := retained L u
    let d := 2*delta L u
    let t := parameter L (delta L u)
    ‖CutLaw.act (AppendInsert.upperWords M w r d (s-u) t) ψ -
      projected t (width M u w) ψ‖ ≤ Real.exp (-A*L)*‖ψ‖ := by sorry

theorem act_gate {r d h : ℕ} {t ε : ℝ} (hm : 1 ≤ M) (hd : 2 ≤ d)
    (hn : r+d ≤ 2*M) (ht : 0 < t) (v : ℕ)
    (bound : ∀ ψ : Words (Source M r d h w),
      ‖CutLaw.act (AppendInsert.upperWords M w r d h t) ψ - projected t v ψ‖ ≤ ε*‖ψ‖) :
    let z : Σ n, Circuit n := ⟨area M r d (d*v), gates hm hn (d*v)⟩
    ∃ ha : RowExtensionPrinter.Stage.entrance M r d ≤ z.1,
    ∃ hb : Resize.size (RowExtensionPrinter.Stage.header M) (d*v) d ≤ z.1,
    ∀ ψ : Words (Source M r d h w),
    let p := ReachPad ha (entry hd t ψ)
    let q := ReachPad hb (outgoing hd t v ψ)
    pairStep z.2 p q (ε*‖ψ‖) := by sorry

theorem acts (x : Input L M u s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ (L:ℝ)) :
    Acts x (selected x) (Real.exp (-A*L)) := by sorry

def request (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let u := z.unpair.2.unpair.2.unpair.1
  let w := z.unpair.2.unpair.2.unpair.2.unpair.1
  Rows.pack (L^2) L M u (base L u) w

theorem request_fast : Fast request := by sorry

theorem request_eq (L M u w a i : ℕ) :
    request (job L M u w a i) = Rows.pack (L^2) L M u (base L u) w := by sorry

def inverse (z : ℕ) := Rows.directed (printer (request z)) true

theorem inverse_printed : Printed inverse := by sorry

theorem inverse_eq (x : RowHalvingScale.Input L M u w) (a i : ℕ) :
    inverse (job L M u w a i) =
      Rows.directed (selected (RowHalvingScale.extension x)) true := by sorry

def Backward (y : Input L M u s w) (c : Σ n, Circuit n) (A : ℝ) : Prop :=
    let hd : 2 ≤ 2*delta L u := by have := (RowRecursionPrice.cut_ok y).2.1; omega
    let t := parameter L (delta L u)
    let v := width M u w
    c.2.length + 6*c.1 ≤ AppendRoute.fee M ∧
    ∃ ha : RowExtensionPrinter.Stage.entrance M (retained L u) (2*delta L u) ≤ c.1,
      ∃ hb : Resize.size (RowExtensionPrinter.Stage.header M) (boundary L M u w) (2*delta L u) ≤ c.1,
      ∀ ψ : Words (Labels L M u s w),
        ‖run c.2 (ReachPad hb (outgoing hd t v ψ))-ReachPad ha (entry hd t ψ)‖ ≤ A*‖ψ‖

theorem terminal_bound (y : Input L M u s w) {z : Σ n, Circuit n}
    (hz : (dagger z.2).length + 6*z.1 ≤ AppendRoute.fee M)
    (h : Acts y z A) :
    Backward y (Rows.directed z true) A := by sorry

theorem terminal (x : RowHalvingScale.Input L M u w) (ha : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ (L:ℝ)) (a i : ℕ) :
    Backward (RowHalvingScale.extension x) (inverse (job L M u w a i)) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursiveCompiler
end

end

-- Recursive Compiler Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same packed separator realizes the other end of the extension.
The auxiliary lower record is empty. One copy of the total clock is
retained in the tag and the two residual packets carry their own clocks. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tail
open Model RowExtensionPrinter NandCompiler
open AppendInsert (Key Source Slots restrict key splitWords postGood encoder postWidth)
open RowRecursion (liftWords lift_distance lift_norm)
open RowRecursionBoundary (block_column)
open RowRecursionChild (Live res tag)
open RowRecursionLedger.Stage (Basis index Pairs weight)
open InteractionLayerNext (PortAction chain Printed chain_printed)
open AlphabetMask (Paired low)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open CutLaw (act act_apply)
open RowCut (Words)
variable {M r d h w v c : ℕ} {t ε : ℝ}

def blank (k : Fin (M+1)) : Key M := ⟨k,fun _ _ => 0⟩

theorem key_blank (r c : ℕ) (q : Inputs M (r+c) w) :
    key (r+c) (AppendPort.weaken r c 0 q) = blank q.1 := by sorry

def packed (hc : 2 ≤ c) (i : Slots M r c) : Bits (Stage.header M + RowHalvingPrint.pairBits M c) :=
  middle hc (⟨blank i.1,i⟩ : RowRecursion.Upper M r c)

theorem packed_inj (hc : 2 ≤ c) (hs : r+c ≤ 2*M) :
    Function.Injective (packed (M:=M) (r:=r) hc) := by sorry

theorem frontBound (M r c : ℕ) :
    Stage.pairSize M + RowHalvingPrint.pairBits M (r+c) ≤ Stage.sepSize M r c := by sorry

theorem backBound (M r c : ℕ) :
    Stage.header M + RowHalvingPrint.pairBits M c ≤ Stage.sepSize M r c := by sorry

def packet (hc : 2 ≤ c) (t : ℝ) (s : Key M) (q : Inputs M (r+c) w) :=
  ∑ z : Paired q.1.val r c, HeckeFactor.split (low r c) q.1.val t z q.2.val •
    ket (middle hc (⟨s,q.1,z⟩ : RowRecursion.Upper M r c))

theorem single (hm : 1 ≤ M) (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    (x : Source M r c h w) :
    run (Stage.separate hm hs) (ReachPad (frontBound M r c)
      (front (recordBits (key (r+c) x)) (column (show 2 ≤ r+c by omega) t (restrict r c h x)))) =
      ReachPad (backBound M r c) (packet hc t (key (r+c) x) (restrict r c h x)) := by sorry

theorem send (hm : 1 ≤ M) (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    (q : Inputs M (r+c) w) :
    run (Stage.separate hm hs) (ReachPad (frontBound M r c)
      (front (zeros (Stage.pairSize M)) (column (show 2 ≤ r+c by omega) t q))) =
      ReachPad (backBound M r c) (∑ i, splitWords M w r c t i q • ket (packed hc i)) := by sorry

def enlarged (hc : 2 ≤ d+h) (s : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • column (show 2 ≤ r+(d+h) by omega) s x

def ideal (hc : 2 ≤ d+h) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (packed hc) (act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ))

theorem send_full (hm : 1 ≤ M) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    run (Stage.separate hm hs) (ReachPad (frontBound M r (d+h))
      (front (zeros (Stage.pairSize M)) (enlarged hc t ψ))) =
      ReachPad (backBound M r (d+h)) (ideal hc t ψ) := by sorry

def badge (i : Live M r c v) :=
  label (M:=M) (RowRecursion.lowerClock (blank i.val.1),tag i.val)

def child (hc : 2 ≤ d+h) (s t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r (d+h) v, postGood M w r d h v t ψ i.val •
    front (badge i) (column hc s (res i))

theorem row (hc : 2 ≤ c) (i : Live M r c v) :
    ∑ j, encoder M r c t j i.val • ket (packed hc j) = front (badge i) (column hc t (res i)) := by sorry

theorem child_eq (hc : 2 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    liftWords (packed hc) (act (encoder M r (d+h) t) (postGood M w r d h v t ψ)) =
      child hc t t v ψ := by sorry

theorem projected (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M)
    (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖child hc t t v ψ - ideal hc t ψ‖ =
      ‖RowRecursionChild.finish (by omega) t v ψ - RowRecursionTail.state (by omega) t ψ‖ := by sorry

end FourierSchur.RecursiveCompiler.Tail

namespace FourierSchur.RecursiveCompiler.Tail
open Model RowExtensionPrinter
open AppendInsert (Source postGood)
open RowRecursion (lift_norm)
open RowRecursionChild (Live res)
open InteractionLayerNext (PortAction chain Printed chain_printed)
open RectShift (front)
open RowCut (Words)
variable {M r d h w v c : ℕ} {t ε δ : ℝ}

abbrev Body := Σ n, Circuit n
def undo (hm : 1 ≤ M) (hs : r+c ≤ 2*M) : Body :=
  ⟨Stage.sepSize M r c,dagger (Stage.separate hm hs)⟩
def suffix (hm : 1 ≤ M) (hs : r+c ≤ 2*M) (a b : Body) : Body :=
  chain (leave (Stage.header M) a) (chain (undo hm hs)
    (chain (Erase.gate (Stage.pairSize M) (RowHalvingPrint.pairBits M (r+c))) b))

theorem child_norm (hd : 0 < d) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 1 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) : ‖child hc t t v ψ‖ ≤ ‖ψ‖ := by sorry

theorem enlarged_norm (hm : 1 ≤ M) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) : ‖enlarged hc t ψ‖ = ‖ψ‖ := by sorry

theorem maps_of_send {n m k : ℕ} {x : Space n} {z : Space m}
    {g : Circuit k} {a : n ≤ k} {b : m ≤ k}
    (e : run g (ReachPad a x) = ReachPad b z) (y : Space m) :
    Maps ⟨k,g⟩ x y ‖y-z‖ := by sorry

theorem back (hm : 1 ≤ M) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    Maps (undo hm hs) (child hc t t v ψ)
      (front (NandCompiler.zeros (Stage.pairSize M)) (enlarged hc t ψ))
      ‖RowRecursionChild.finish (by omega) t v ψ - RowRecursionTail.state (by omega) t ψ‖ := by sorry

theorem suffix_action (hm : 1 ≤ M) (hd : 0 < d) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M)
    (ht : 1 < t) (he : 0 ≤ ε) (v : ℕ) (ψ : Words (Source M r d h w)) (a b : Body)
    (ha : PortAction a.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1 ≤ d+h by omega) 1)
      (InteractionLayerNext.Order.column (show 1 ≤ d+h by omega) t) ε)
    (hb : PortAction b.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ r+(d+h) by omega) t)
      (InteractionLayerNext.Order.column (show 1 ≤ r+(d+h) by omega) 1) ε)
    (hp : ‖RowRecursionChild.finish (by omega) t v ψ - RowRecursionTail.state (by omega) t ψ‖ ≤ δ*‖ψ‖) :
    Maps (suffix hm hs a b) (child hc 1 t v ψ) (enlarged hc 1 ψ) ((2*ε+δ)*‖ψ‖) := by sorry

end FourierSchur.RecursiveCompiler.Tail

end
end

-- Recursive Compiler Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lift a specified padded Fourier gate list through both spectator
registers, with the original address and adjoint retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit
open InteractionLayerNext (chain PortAction)
abbrev Box := Σ n, Model.Circuit n

section
open Model
variable {c d : Box} {m n r : ℕ} {δ ε : ℝ} {I : Type}
    {x : I → Space m} {y : I → Space n} {z : I → Space r}

def Link (c : Box) (x : I → Space m) (y : I → Space n) (δ : ℝ) : Prop :=
  ∃ hm : m≤c.1, ∃ hn : n≤c.1, ∀ i,
    ‖run c.2 (ReachPad hm (x i)) - ReachPad hn (y i)‖ ≤ δ

theorem Link.seq (h : Link c x y δ) (g : Link d y z ε) :
    Link (chain c d) x z (δ+ε) := by sorry

end

open Model
section
open RectShift
variable {c : Box} {n : ℕ} {X : Type} {m : ℕ} {x : X → Space n} {y : X → Space m} {B δ : ℝ}

theorem normalized [Fintype X]
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (h : Link c (fun a : UnitVec X => ∑ i, a.val i • x i)
      (fun a => ∑ i, a.val i • y i) δ) :
    PortAction c.2 x y δ := by sorry

end

open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

def call (n d : ℕ) (F : Box) : Box := leave (u n) (leave (t n d) F)
def fj (n d : ℕ) (C F : Box) := chain C (call n d F)

theorem joint (hη : 0≤η) (hw : W n ≤ F.1) (hf : PacketBoth hw F.2 g η) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) η := by sorry

theorem execute (hη : 0≤η) (hw : W n ≤ F.1) (hf : PacketBoth hw F.2 g η) (d : ℕ) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) η := by sorry

def Wiring (C : Box) (n d v : ℕ) (hd : 2≤d) (δ : ℝ) :=
  Link C (fun a : RectFJ.UnitVec n d v => ∑ i, a.val i • RectRegisters.src hd i)
    (fun a => onImages (contents n d) (input a)) δ

theorem fj_action (hd : 2≤d) (hη : 0≤η) (hw : W n ≤ F.1)
    (hf : PacketBoth hw F.2 g η) (hc : Wiring C n d v hd δ) :
    PortAction (fj n d C F).2 (RectRegisters.src (N:=n) (v:=v) hd) RectRegisters.dst (δ+η) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Pass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two actual deformation calls, the exact separator, a reversible
strict cutoff and a change of capacity. Their gate list accepts Rows.pack;
its inverse accepts PermutationNetwork.job. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter EffectiveLibraryBits
open InteractionLayerNext (PortAction chain chain_printed chain_length Printed)
open RowRecursionBoundary (Live res fit)
open AppendInsert (Source preGood key restrict upperWords)
open RowCut (Words)
open CutLaw (act)
open SmallUniform (nplus)
open RowExtension.Integrated (expand room fields fields_fast)
variable {M r d w h v N : ℕ} {t ε δ : ℝ}

abbrev Cell := Σ n, Circuit n

def cutter (hm : 1 ≤ M) (d N : ℕ) : Cell :=
  ⟨Cut.room (Stage.header M) M N d+3,Cut.gates (Stage.tagPos hm) M N d⟩
def separator (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : Cell :=
  ⟨Stage.sepSize M r d,Stage.separate hm hn⟩
def pass (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (N : ℕ) (c f : Cell) : Cell :=
  chain (leave (Stage.pairSize M) c) (chain (separator hm hn)
    (chain (leave (Stage.header M) f) (cutter hm d N)))

theorem separate_error (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    Maps (separator hm hn) (entry hd t ψ) (full hd t t v ψ)
      ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ := by sorry

theorem pieces (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (he : 0 ≤ ε) (v : ℕ) (ψ : Words (Source M r d h w)) (c f : Cell)
    (hc : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1 ≤ r+d by omega) t) ε)
    (hf : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1 ≤ d by omega) t)
      (InteractionLayerNext.Order.column (show 1 ≤ d by omega) 1) ε)
    (hp : ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ δ*‖ψ‖) :
    Maps (leave (Stage.pairSize M) c) (entry hd 1 ψ) (entry hd t ψ) (ε*‖ψ‖) ∧
    Maps (separator hm hn) (entry hd t ψ) (full hd t t v ψ) (δ*‖ψ‖) ∧
    Maps (chain (leave (Stage.header M) f) (cutter hm d (d*v))) (full hd t t v ψ)
      (narrow hd 1 t v ψ) (ε*‖ψ‖+0) := by sorry

theorem pass_limit (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (he : 0 ≤ ε) (v : ℕ) (ψ : Words (Source M r d h w)) (c f : Cell)
    (hc : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1 ≤ r+d by omega) t) ε)
    (hf : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1 ≤ d by omega) t)
      (InteractionLayerNext.Order.column (show 1 ≤ d by omega) 1) ε)
    (hp : ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ δ*‖ψ‖) :
    Maps (pass hm hn (d*v) c f) (entry hd 1 ψ) (narrow hd 1 t v ψ) ((2*ε+δ)*‖ψ‖) := by sorry

theorem pass_bill (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M) (c f : Cell) :
    let z := pass hm hn N c f
    z.2.length+6*z.1 ≤ AppendRoute.fee M+(c.2.length+6*c.1)+(f.2.length+6*f.1) := by sorry

def binaryPass (T : ℕ → Cell) (z : ℕ) : Cell :=
  let a := fields z
  let m := expand a.1 a.2.1 a.2.2
  pass (show 1 ≤ m from le_max_left _ _) (room a.1 a.2.1 a.2.2) (cap z)
    (InteractionLayerNext.Rows.execute T 0 z) (InteractionLayerNext.Rows.execute T 1 z)

theorem binaryPass_printed {T : ℕ → Cell} (hT : Printed T) : Printed (binaryPass T) := by sorry

def terminalPass (T : ℕ → Cell) (z : ℕ) : Cell :=
  InteractionLayerNext.Rows.directed (binaryPass T (request z)) true

theorem terminalPass_printed {T : ℕ → Cell} (hT : Printed T) : Printed (terminalPass T) := by sorry

end FourierSchur.RecursiveCompiler

namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Rows (pack execute directed)
open RowRecursionPrice (Input delta width retained boundary)
open AppendInsert (parameter parameter_gt)
open RowHalvingScale (base)
open PermutationNetwork (job)
open RowCut (Words)
variable {L M u s w K : ℕ} {A B ε : ℝ}

def fixedPass (M r d N : ℕ) (c f : Cell) :=
  pass (le_max_left _ _) (RowExtension.Integrated.room M r d) N c f

theorem fixedPass_eq {M r d N : ℕ} (hm : 1 ≤ M) (hd : r+d ≤ M) (c f : Cell) :
    fixedPass M r d N c f = pass hm (by omega : r+d ≤ 2*M) N c f := by sorry

theorem pack_pass (x : Input L M u s w) (T : ℕ → Cell) (K : ℕ) :
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
    let z := pack K L M u s w
    binaryPass T z = pass hm (by omega : retained L u+2*delta L u ≤ 2*M)
      (boundary L M u w) (execute T 0 z) (execute T 1 z) := by sorry

def FirstTwo (T : ℕ → Cell) (x : Input L M u s w) (K : ℕ) (ε : ℝ) : Prop :=
  let hd : 2 ≤ 2*delta L u := by have := (RowRecursionPrice.cut_ok x).2.1; omega
  let t := parameter L (delta L u)
  let z := pack K L M u s w
  PortAction (execute T 0 z).2
    (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ retained L u + 2*delta L u by omega) 1)
    (InteractionLayerNext.Order.column (show 1 ≤ retained L u + 2*delta L u by omega) t) ε ∧
  PortAction (execute T 1 z).2
    (InteractionLayerNext.Order.column (M:=M) (w:=width M u w) (show 1 ≤ 2*delta L u by omega) t)
    (InteractionLayerNext.Order.column (show 1 ≤ 2*delta L u by omega) 1) ε

theorem two_calls (x : Input L M u s w) (T : ℕ → Cell) (K : ℕ)
    (hM : (M:ℝ) ≤ Real.exp (B*L)) (hA : 840+5*B+A ≤ (L:ℝ))
    (he : 0 ≤ ε) (htwo : FirstTwo T x K ε) (ψ : Words (Labels L M u s w)) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowRecursionPrice.cut_ok x).2.1; omega)
    let t := parameter L (delta L u)
    let z := pack K L M u s w
    let c := binaryPass T z
    c.2.length + 6*c.1 ≤ AppendRoute.fee M +
      ((execute T 0 z).2.length + 6*(execute T 0 z).1) +
      ((execute T 1 z).2.length + 6*(execute T 1 z).1) ∧
    Maps c (entry hd 1 ψ) (narrow hd 1 t (width M u w) ψ) ((2*ε+Real.exp (-A*L))*‖ψ‖) := by sorry

theorem inverse_two_calls (x : RowHalvingScale.Input L M u w) (T : ℕ → Cell)
    (hM : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hA : 840+5*B+A ≤ (L:ℝ))
    (he : 0 ≤ ε) (htwo : FirstTwo T (RowHalvingScale.extension x) (L^2) ε)
    (a i : ℕ) (ψ : Words (Labels L M u (base L u) w)) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let t := parameter L (delta L u)
    let z := pack (L^2) L M u (base L u) w
    let c := terminalPass T (job L M u w a i)
    c.2.length + 6*c.1 ≤ AppendRoute.fee M +
      ((execute T 0 z).2.length + 6*(execute T 0 z).1) +
      ((execute T 1 z).2.length + 6*(execute T 1 z).1) ∧
    Maps c (narrow hd 1 t (width M u w) ψ) (entry hd 1 ψ) ((2*ε+Real.exp (-A*L))*‖ψ‖) := by sorry

end FourierSchur.RecursiveCompiler

namespace FourierSchur.RecursiveCompiler.Strict
open Model SmallUniform RowExtensionPrinter RowRecursionPrint
open RowRecursion (Upper liftWords lengthField overflow)
open RowRecursionBoundary (branches zero_control)
open NandCompiler (ket)
open AppendInsert (Source)
open RowCut (Words)
open Control (flat)
open ShuffleLift (slot)
variable {M r d w h v K n : ℕ} {t ε : ℝ}

abbrev fits (M d K : ℕ) := Guard.work M (Stage.header M) (Cut.letters M d) ≤ K
theorem address (e : fits M d K) : Resize.size (Stage.header M) M d ≤ K+3 := by sorry

def trigger (e : fits M d K) (N : ℕ) : Circuit (K+3) :=
  Guard.prepare N e ++ finish K

theorem trigger_price (e : fits M d K) (N : ℕ) :
    (trigger e N).length ≤ 12*RowRecursionPrint.count (bits M)+3 := by sorry

theorem trigger_action (e : fits M d K) (N : ℕ) (hd : 2 ≤ d) (i : Upper M r d) :
    run (trigger e N) (ReachPad (address e) (ket (middle hd i))) =
      slot (flat (K+2) 1) (fun _ => overflow N (lengthField i) (lengthField i))
        (ReachPad ((Guard.strict e).le.trans (Nat.le_add_right _ 2)) (ket (middle hd i))) := by sorry

theorem active (e : fits M d K) (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (trigger e (d*v)) (ReachPad (address e) (full hd t t v ψ)) =
      ReachPad (address e) (full hd t t v ψ) := by sorry

/-- The control in this version is synthesized by the general two-qubit
decomposition. This gate-count theorem does not assert uniformity of
that decomposition. The overflow vector is arbitrary, including its work bits. -/
theorem guard (e : fits M d K) (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (c : Circuit K) :
    ∃ D : Circuit (K+3), (trigger e (d*v) ++ D).length ≤
        12*RowRecursionPrint.count (bits M)+3+22*c.length ∧
      (∀ a b, run D (branches a b) = branches
        (run (widen (Nat.le_add_right K 2) c) a) b) ∧
      (∀ b, run (dagger D) (branches 0 b) = branches 0 b) ∧
      ∀ ψ : Words (Source M r d h w), ∀ (y : Space n) (hy : n ≤ K),
        ‖run (trigger e (d*v) ++ D) (ReachPad (address e) (full hd t t v ψ)) -
          ReachPad (hy.trans (Nat.le_add_right _ 3)) y‖ =
        ‖run c (ReachPad (Guard.strict e).le (full hd t t v ψ)) - ReachPad hy y‖ := by sorry

end FourierSchur.RecursiveCompiler.Strict

namespace FourierSchur.RecursiveCompiler
open Model RowExtensionPrinter EffectiveLibraryBits
open InteractionLayerNext (chain chain_length chain_printed Printed)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (delta width retained)
open RowHalvingScale (base)
open PermutationNetwork (job)
open RowHalvingPrint (pairBits pairBits_fast)
open InitLaunch (Domain)
variable {L M u w : ℕ} {A B ε : ℝ}

def recover (T : ℕ → Cell) (z : ℕ) : Cell :=
  let f := RowExtension.Integrated.fields (request z)
  chain (terminalPass T z) (Erase.gate (Stage.pairSize f.1) (pairBits f.1 (f.2.1+f.2.2)))

theorem recover_printed {T : ℕ → Cell} (hT : Printed T) : Printed (recover T) := by sorry

theorem recover_eq (T : ℕ → Cell) (L M u w a i : ℕ) :
    recover T (job L M u w a i) =
      chain (terminalPass T (job L M u w a i))
        (Erase.gate (Stage.pairSize M) (pairBits M (retained L u+2*delta L u))) := by sorry

/-- The input is the ideal narrow rectangular column supplied after the
inverse middle stage. The output consists of the two packed permutation
words. The lower records have actually been removed and the work is clean. -/
theorem recover_permutation (x : RowHalvingScale.Input L M u w) (T : ℕ → Cell)
    (hM : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hA : 840+5*B+A ≤ (L:ℝ))
    (he : 0 ≤ ε) (htwo : FirstTwo T (RowHalvingScale.extension x) (L^2) ε)
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let t := AppendInsert.parameter L (delta L u)
    let z := pack (L^2) L M u (base L u) w
    let c := recover T (job L M u w a i)
    let ψ := weak (retained L u) (2*delta L u) (base L u-u) y
    c.2.length + 6*c.1 ≤ AppendRoute.fee M +
      ((execute T 0 z).2.length + 6*(execute T 0 z).1) +
      ((execute T 1 z).2.length + 6*(execute T 1 z).1) +
      (81 + 15*(Stage.pairSize M+pairBits M u)) ∧
    Maps c (narrow hd 1 t (width M u w) ψ)
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (2*ε+Real.exp (-A*L)) := by sorry

end FourierSchur.RecursiveCompiler

namespace FourierSchur.RecursiveCompiler
open Model
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (Input delta width retained deformation)
variable {L M u s w K : ℕ} {ε : ℝ}

theorem FirstTwo.columns (T : ℕ → Cell) (x : Input L M u s w)
    (a : ∀ hd : 1 ≤ u, PortAction
      (T (InteractionLayerNext.request K M u w (s+w) (L^2) (delta L u))).2
      (InteractionLayerNext.Order.column (M:=M) (w:=w) hd 1)
      (InteractionLayerNext.Order.column hd (Real.exp (-Real.pi*(-(((L^2:ℕ):ℝ)/delta L u))))) ε)
    (b : ∀ hd : 1 ≤ 2*delta L u, PortAction
      (T (InteractionLayerNext.request K M (2*delta L u) (width M u w) (s+w) (L^2) (delta L u))).2
      (InteractionLayerNext.Order.column (M:=M) (w:=width M u w) hd 1)
      (InteractionLayerNext.Order.column hd (Real.exp (-Real.pi*(-(((L^2:ℕ):ℝ)/delta L u))))) ε) :
    FirstTwo T x K ε := by sorry

end FourierSchur.RecursiveCompiler

namespace FourierSchur.RecursiveCompiler.Strict
open Model RowExtensionPrinter
open InteractionLayerNext (chain chain_length PortAction)
open RowRecursionBoundary (branches Live res)
open AppendInsert (Source preGood key restrict upperWords)
open CutLaw (act)
open RowCut (Words)
open SmallUniform (widen)
variable {M r d h v w : ℕ} {t ε δ : ℝ}

/-- The same two calls with the first length check moved before the
second call. The suffix fixes every stopped vector, also in reverse. -/
theorem stopped (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (he : 0 ≤ ε) (v : ℕ) (c f : Cell)
    (hc : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1 ≤ r+d by omega) t) ε)
    (hf : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1 ≤ d by omega) t)
      (InteractionLayerNext.Order.column (show 1 ≤ d by omega) 1) ε)
    (hp : ∀ ψ : Words (Source M r d h w),
      ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ δ*‖ψ‖) :
    let u := chain (leave (Stage.header M) f) (cutter hm d (d*v))
    ∃ e : fits M d u.1, ∃ D : Circuit (u.1+3),
      (trigger e (d*v) ++ D).length ≤ 12*RowRecursionPrint.count (RowRecursionPrint.bits M)+3+
        22*u.2.length ∧
      (∀ a b, run D (branches a b) = branches
        (run (widen (Nat.le_add_right u.1 2) u.2) a) b) ∧
      (∀ b, run (dagger D) (branches 0 b) = branches 0 b) ∧
      ∀ ψ : Words (Source M r d h w),
        Maps (chain (leave (Stage.pairSize M) c)
          (chain (separator hm hn) ⟨u.1+3,trigger e (d*v) ++ D⟩))
          (entry hd 1 ψ) (narrow hd 1 t v ψ) ((2*ε+δ)*‖ψ‖) := by sorry

end FourierSchur.RecursiveCompiler.Strict

end
end
