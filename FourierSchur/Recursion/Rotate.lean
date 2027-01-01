import FourierSchur.Interactions.LayoutReady
import FourierSchur.RowOperations.RowExtensionStop
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.Recursion.Twin
import FourierSchur.RowOperations.RowRecursionPrintJoin
import FourierSchur.Recursion.Matching

-- Recursive Compiler Rotate
section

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
    (step M r d).Maps (packet y.1 (raw b y)) (packet y.1 (RowRecursionMerge.shifted b y)) := by
  have hw : 2*M < 2^digitWidth M := Nat.le_pow_clog (by decide) _
  apply rule_run le_rfl le_rfl (by omega : r ≤ 2*M)
  · intro i hi
    have h := RowRecursionMerge.live hn b y i hi
    simp only [branch,if_true]
    split <;> exact shifted (by omega) (by omega)
  · intro i hi
    simp only [RowRecursionMerge.shifted,RowRecursionSplit.whole,AppendRoute.encoded,
      dif_neg hi.not_gt,Fin.val_zero]

theorem down (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) :
    (step M d r).Maps (packet y.1 (RowRecursionMerge.shifted b y)) (packet y.1 (raw b y)) := by
  have hw : 2*M < 2^digitWidth M := Nat.le_pow_clog (by decide) _
  apply rule_run le_rfl le_rfl (by omega : d ≤ 2*M)
  · intro i hi
    have h := RowRecursionMerge.live hn b y i hi
    simp only [branch,if_true]
    split <;> exact shifted (by omega) (by omega)
  · intro i hi
    simp only [raw,AppendRoute.stream,dif_neg hi.not_gt,Fin.val_zero]

def gates (hm : 1 ≤ M) (r d : ℕ) : Circuit (Mark.bank M) :=
  wireBridge (step M r d) (step M d r) (positive hm _) (positive hm _) (Nat.lt_succ_self _)
theorem charge (hm : 1 ≤ M) (r d : ℕ) :
    (gates hm r d).length ≤ RowExtensionPrinter.cost M (2*M+1) :=
  (wireBridge_fee (step M r d) (step M d r) (positive hm _) (positive hm _)
    (Nat.lt_succ_self _)).2

theorem action (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (b : Bool) (y : Outputs M r d) :
    run (gates hm r d) (ReachPad (Mark.fits M) (ket (packet y.1 (raw b y)))) =
      ReachPad (Mark.fits M) (ket (packet y.1 (RowRecursionMerge.shifted b y))) :=
  wireBridge_run (positive hm _) (positive hm _) (Nat.lt_succ_self _) (Mark.fits M)
    (Mark.fits M) (up hn b y) (down hn b y)

variable {L R D : ℕ → ℕ}
theorem print (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => Mark.bank (L q)) (fun q => gates (hm q) (R q) (D q)) := by
  have z := fast_const (α:=ℕ) (0:ℕ)
  have w := wide_fast m
  exact wireBridge_print (span_fast m w) (span_fast m w) (amount_fast m) (Mark.bank_fast m)
    (rule_print m w w true r (shift_fast m z r) (shift_fast m d z) (fun _ => le_rfl))
    (rule_print m w w true d (shift_fast m z d) (shift_fast m r z) (fun _ => le_rfl))
    (fun q => positive (hm q) _) (fun q => positive (hm q) _) (fun _ => Nat.lt_succ_self _)
end FourierSchur.RecursiveCompiler.Rotation

end
end

-- Recursive Compiler Rotate Pair
section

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
      (join (join (code y.1) (Split.word (RowRecursionMerge.shifted b y))) (zeros 0))) := by
  rw [Mark.joinEnd,Mark.joinEnd,pad_eq,pad_eq]
  exact action hm hn b y

def packed (l : Bits (Stage.size M)) (y : Outputs M r d) :=
  source l y.1 (raw false y) (raw true y)
def rotated (l : Bits (Stage.size M)) (y : Outputs M r d) :=
  source l y.1 (RowRecursionMerge.shifted false y) (RowRecursionMerge.shifted true y)
def decoded (l : Bits (Stage.size M)) (y : Outputs M r d) :=
  Stream.toPair l (code y.1) (mask false y) (mask true y) (short false y) (short true y)

theorem turn (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (joint hm r d) (ReachPad (small M) (ket (packed l y))) =
      ReachPad (small M) (ket (rotated l y)) := by
  have e : run (twin hm r d) (ket (stage l y.1 (raw false y) (raw true y))) =
      ket (stage l y.1 (RowRecursionMerge.shifted false y) (RowRecursionMerge.shifted true y)) :=
    together_run (c:=[]) (by rfl) (together_run (wire hm hn false y) (wire hm hn true y))
  rw [joint,packed,rotated,run_append,run_append,run_dagger,← Mark.output hm l y.1,
    LinearIsometryEquiv.symm_apply_apply,widen_run,e,Mark.output]

def read (hm : 1 ≤ M) (r d : ℕ) :=
  chain ⟨_,joint hm r d⟩ ⟨_,Stream.split hm (nonempty hm) (Stage.size M) d⟩

theorem fits (M : ℕ) : Stage.header M ≤ Stream.full M (Stage.size M) (bits M) :=
  Stream.left _ _ _

theorem separate (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (Stream.split hm (nonempty hm) (Stage.size M) d)
      (ReachPad (fits M) (ket (rotated l y))) =
      ReachPad (Stream.right M (Stage.size M) (bits M)) (ket (decoded l y)) := by
  have e := Stream.action hm (nonempty hm) l (code y.1) (show d ≤ 2*M by omega)
    (RowRecursionMerge.aligned hn false y) (RowRecursionMerge.aligned hn true y)
  unfold Stream.fromPair Layout.ports at e
  rw [Mark.joinEnd] at e
  exact e

theorem action_pair (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (read hm r d).2
      (ReachPad ((small M).trans (le_max_left _ (Stream.full M (Stage.size M) (bits M))))
        (ket (packed l y))) =
      ReachPad ((Stream.right M (Stage.size M) (bits M)).trans (le_max_right (Mark.room M) _))
        (ket (decoded l y)) :=
  by
    have a := Stage.enlarge (le_max_left (Mark.room M) (Stream.full M (Stage.size M) (bits M)))
      (turn hm hn l y)
    have b := Stage.enlarge (le_max_right (Mark.room M) (Stream.full M (Stage.size M) (bits M)))
      (separate hm hn l y)
    unfold read chain
    dsimp only
    rw [run_append,a]
    exact b

theorem charge_pair (hm : 1 ≤ M) (r d : ℕ) :
    (read hm r d).2.length ≤
      2*(48+blocks M+2*Stage.header M)+2*RowExtensionPrinter.cost M (2*M+1)+Stream.budget M (Stage.size M) (bits M) := by
  have a : (shuffle hm).length ≤ 48+blocks M+2*Stage.header M :=
    Layout.price (nonempty hm) (show Stage.size M+bits M ≤ prefixSize M from le_rfl) (pairFits M)
  have b := charge hm r d
  rw [read,InteractionLayerNext.chain_length]
  refine Nat.add_le_add ?_ (Stream.cost hm (nonempty hm) (Stage.size M) d)
  change (joint hm r d).length ≤ _
  erw [joint,List.length_append,List.length_append,dagger_cost,widen_length,twin,
    together_length,together_length,List.length_nil]
  omega

variable {L R D : ℕ → ℕ}
theorem joint_print (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => Mark.room (L q)) (fun q => joint (hm q) (R q) (D q)) := by
  have hs : Uniform parameters (fun q => Mark.room (L q)) (fun q => shuffle (hm q)) :=
    Layout.print (Stage.size_fast m) (bits_fast m) (Split.span_fast m) (fast_const 0)
      (Mark.prefix_fast m) (Mark.bank_fast m) (fun q => nonempty (hm q))
      (fun _ => le_rfl) (fun _ => pairFits _)
  have hw := print m r d hm
  have ht : Uniform parameters (fun q => blocks (L q)) (fun q => twin (hm q) (R q) (D q)) :=
    carry_uniform (together_print (Mark.bank_fast m) (Mark.bank_fast m) hw hw) (Mark.prefix_fast m)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_dagger hs)
    (widen_uniform ht (Mark.room_fast m) (fun _ => large _))) hs

theorem printed (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => read (hm q) (R q) (D q)) :=
  InteractionLayerNext.chain_printed (U:=fun q => ⟨_,joint (hm q) (R q) (D q)⟩)
    ⟨Mark.room_fast m,joint_print m r d hm,TMAdjoint.uniform_dagger (joint_print m r d hm)⟩
    (Stream.printed m (Stage.size_fast m) (bits_fast m) d hm (fun q => nonempty (hm q)))

end FourierSchur.RecursiveCompiler.Rotation

end
end

-- Recursive Compiler Recount
section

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
    Scan.tallied (raw false y) M = y.1.val := by
  rw [Scan.tallied_all]
  simp only [raw,Fin.lt_def,Fin.val_zero,AppendInsert.stream_positive y.2 (Nat.le_of_lt_succ y.1.isLt) hs false]
  rw [Fin.card_filter_val_lt,min_eq_right (Nat.le_of_lt_succ y.1.isLt)]

theorem run_count (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (y : Outputs M r d) :
    run (Scan.gates hm 0) (basisPad (Scan.space M 0) (payload y)) =
      basisPad (Scan.space M 0) (join (code y.1) (payload y)) := by
  let a := raw false y
  let b := raw true y
  let u : Fin (M+1) := 0
  have he : u.val+Scan.tallied a M = y.1.val :=
    (Nat.zero_add _).trans (count hs y)
  have e : run (Scan.gates hm 0) (basisPad (Scan.space M 0) (Scan.input a b u (zeros 0))) =
      basisPad (Scan.space M 0) (join (code y.1) (Scan.input a b u (zeros 0))) :=
    (congrArg (run (Scan.gates hm 0)) (basisPad_eq (Scan.left M 0) _)).trans
      ((Scan.gate_run hm a b u y.1 (zeros 0) he).trans
        (basisPad_eq (Scan.right M 0) (join (code y.1) (Scan.input a b u (zeros 0)))).symm)
  have h : Scan.input a b u (zeros 0) =
      join (Split.word a) (join (Split.word b) (zeros (bits M+0))) := by
    unfold Scan.input u
    rw [empty_clock,join_zero]
    rfl
  let N := Scan.space M 0
  let x := Split.word a
  let z := Split.word b
  let t := zeros (bits M+0)
  let k := code y.1
  have i₁ := (basisPad_assoc x z t N).symm.trans (basisPad_trailing _ _ N)
  have i₂ := (basisPad_assoc k x (join z t) N).symm.trans
    ((basisPad_assoc (join k x) z t N).symm.trans
      ((basisPad_trailing _ _ N).trans (basisPad_assoc k x z N)))
  have hi := (congrArg (basisPad N) h).trans i₁
  have ho := (congrArg (fun f => basisPad N (join k f)) h).trans i₂
  exact (congrArg (run (Scan.gates hm 0)) hi.symm).trans (e.trans ho)

def room (M : ℕ) := Stage.size M + Scan.space M 0
def size (M : ℕ) := Stage.size M + (Split.span M+Split.span M)
def gates (hm : 1 ≤ M) : Circuit (room M) :=
  widen (le_refl (room M)) (SchurControl.carry (Stage.size M) (Scan.gates hm 0))
theorem short (M : ℕ) : Split.span M+Split.span M ≤ Scan.space M 0 := by
  apply le_trans _ (Scan.left M 0)
  unfold Split.span Scan.span Scan.width Split.digitWidth
  omega
theorem long (M : ℕ) : bits M+(Split.span M+Split.span M) ≤ Scan.space M 0 := by
  apply le_trans _ (Scan.right M 0)
  unfold Split.span Scan.full Scan.span Scan.width Split.digitWidth
  omega
theorem left (M : ℕ) : size M ≤ room M := Nat.add_le_add_left (short M) _
theorem right (M : ℕ) : Stage.header M ≤ room M := by
  unfold Stage.header
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (long M) _

theorem restore (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (gates hm) (ReachPad (left M) (ket (join l (payload y)))) =
      ReachPad (right M) (ket (Rotation.packed l y)) := by
  have e := run_count hm hs y
  rw [basisPad_eq (short M),basisPad_eq (long M)] at e
  have f := carryWiden_run (Scan.gates hm 0) (le_refl (room M)) (payload y)
    (join (code y.1) (payload y)) l (short M) (long M) e
  have g := (basisPad_assoc l (code y.1) (payload y) (room M)).symm
  exact (congrArg (run (gates hm)) (basisPad_eq (left M) (join l (payload y))).symm).trans
    (f.trans (g.trans (basisPad_eq (right M) (Rotation.packed l y))))

theorem clean (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (l : Bits (Stage.size M)) (y : Outputs M r d) :
    run (dagger (gates hm)) (ReachPad (right M) (ket (Rotation.packed l y))) =
      ReachPad (left M) (ket (join l (payload y))) := by
  rw [run_dagger,← restore hm hs,LinearIsometryEquiv.symm_apply_apply]

theorem printed {L : ℕ → ℕ} (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => ⟨room (L q),gates (hm q)⟩) := by
  have w := nplus (Stage.size_fast m) (Scan.space_fast m (fast_const 0))
  have h := widen_uniform (carry_uniform (Scan.gates_print m (fast_const 0) hm)
    (Stage.size_fast m)) w (fun _ => le_rfl)
  exact ⟨w,h,TMAdjoint.uniform_dagger h⟩
end FourierSchur.RecursiveCompiler.Clock

end
end

-- Recursive Compiler Join Frame
section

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

theorem taps_safe (M : ℕ) : Accepts (size M+2) (extra M) (taps M) := by
  have hs : Accepts (size M+2) (Split.span M) (fun _ => size M) := fun _ _ => Nat.lt_add_of_pos_right (by decide : 0 < 2)
  have ht : bits M ≤ size M := by unfold size Stage.size; omega
  exact join_safe (join_safe (join_safe ((seq_safe _).weaken (by omega)) hs) hs)
    ((seq_safe _).weaken (by omega))

def copy (M : ℕ) := tapRule (taps_safe M)
def forget (M : ℕ) :=
  tapRule ((seq_at (Stage.size M) (size M)).weaken (Nat.le_add_right (extra M) 2))

theorem copy_run (k : Fin (M+1)) (x y z t : Reg M) :
    (copy M).Maps (before k x y z t) (after k x y z t) := by
  intro v h hr
  have hz : Reads v (fun _ => size M) (zeros (Split.span M)) :=
    fun _ => (firstPair_run hr).1
  have h₀ := (at_join.mp (at_join.mp (at_join.mp h).1).1).1
  exact (((reads_seq h₀).joined hz).joined hz).joined (reads_seq h)

theorem forget_run (k : Fin (M+1)) (x y z t : Reg M) :
    (forget M).Maps (after k x y z t) (before k x y z t) := by
  intro v h _
  have g := (at_join.mp h).2
  rw [Nat.zero_add] at g
  exact reads_at g

def bank (M : ℕ) := size M+extra M+2+1
theorem small (M : ℕ) : size M ≤ bank M := by unfold bank; omega
theorem large (M : ℕ) : extra M ≤ bank M := by unfold bank; omega
theorem nonempty (hm : 1≤M) : 0 < size M := by
  have := Mark.nonempty hm
  unfold size Stage.size
  omega
theorem memory (hm : 1≤M) : 0 < extra M := Nat.add_pos_right _ (nonempty hm)

def fill (hm : 1≤M) : Circuit (bank M) :=
  wireBridge (copy M) (forget M) (nonempty hm) (memory hm) (Nat.lt_succ_self _)

theorem charge (hm : 1≤M) : (fill hm).length ≤ 48+size M+2*extra M :=
  (wireBridge_fee (copy M) (forget M) (nonempty hm) (memory hm) (Nat.lt_succ_self _)).2

theorem fill_run (hm : 1≤M) (k : Fin (M+1)) (x y z t : Reg M) :
    run (fill hm) (ReachPad (small M) (ket (before k x y z t))) =
      ReachPad (large M) (ket (after k x y z t)) :=
  wireBridge_run (nonempty hm) (memory hm) (Nat.lt_succ_self _)
    (small M) (large M) (copy_run k x y z t) (forget_run k x y z t)

theorem room_eq (M : ℕ) : extra M = Stream.space M (Stage.size M) (bits M) (Split.span M) := by
  unfold extra size Stage.size Stream.space Layout.compact
  omega

theorem copy_pair (hm : 1≤M) (k : Fin (M+1)) (x y z t : Reg M) :
    run (fill hm) (ReachPad (small M) (ket (before k x y z t))) =
      ReachPad ((room_eq M).symm.trans_le (large M))
        (ket (Stream.toPair (spare k) (code k) x y z t)) := by
  refine (fill_run hm k x y z t).trans ((basisPad_eq (large M) (after k x y z t)).symm.trans
    (Eq.trans ?_ (basisPad_eq ((room_eq M).symm.trans_le (large M))
      (Stream.toPair (spare k) (code k) x y z t))))
  unfold after before lower Stream.toPair Layout.ports
  refine basisPad_read (x:=join (spare k) (join (join (join (code k) (Split.word x))
    (Split.word y)) (join (Split.word z) (Split.word t))))
    (y:=join (join (join (spare k) (code k)) (join (Split.word x) (Split.word y)))
      (join (Split.word z) (Split.word t))) (room_eq M) ?_ _
  have h := read_all (join (spare k) (join (join (join (code k) (Split.word x))
    (Split.word y)) (join (Split.word z) (Split.word t))))
  simp only [at_join,Nat.zero_add,Nat.add_assoc] at h ⊢
  exact ⟨⟨⟨h.1,h.2.1.1.1⟩,h.2.1.1.2,h.2.1.2⟩,h.2.2⟩

end FourierSchur.RecursiveCompiler.Clock

end
end

-- Recursive Compiler Repack
section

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

theorem blank (k : Fin (M+1)) : head (Tail.blank k) = Clock.spare k := by
  have hz (b : Bool) : record (Tail.blank k) b = fun _ => 0 := by
    funext i
    unfold record
    split
    · exact Fin.ext (AppendRoute.digit_val (Nat.zero_le _))
    · rfl
  rw [head,hz,hz,Clock.lower,empty_word]
  rfl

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
      ReachPad ((Clock.room_eq M).symm.trans_le (Clock.large M)) (ket (ready a)) :=
  Clock.copy_pair hm (left a).val.1.1 (record (left a).val.1 false) (record (left a).val.1 true)
    (raw false (left a).val.2) (raw true (left a).val.2)

theorem place (hm : 1≤M) (hs : r+(d+h)≤2*M) (a : Pair M r d h v) :
    run (dagger (Stream.split hm (Mark.nonempty hm) (Stage.size M) (r+d)))
      (ReachPad (Stream.right M (Stage.size M) (bits M)) (ket (ready a))) =
    ReachPad (Rotation.fits M) (ket (last a)) := by
  obtain ⟨P,A,e,f⟩ := a.property
  change (left a).val.1 = _ at e
  let k := (right a).val.1
  have l := lowerReg_eq (k:=k) P (r+d)
  have x : record (left a).val.1 false = AppendRoute.sparse M (r+d) P false := by
    rw [e]
    exact congrArg Prod.fst l
  have y : record (left a).val.1 true = AppendRoute.sparse M (r+d) P true := by
    rw [e]
    exact congrArg Prod.snd l
  have hk : (left a).val.1.1 = k := congrArg Sigma.fst e
  have z := Stream.insert hm (Mark.nonempty hm) (Clock.spare k) (code k)
    (Nat.le_of_lt_succ k.isLt) (show d≤d+h by omega) hs f
  unfold Stream.fromPair Layout.ports at z
  rw [Mark.joinEnd] at z
  dsimp only [ready]
  rw [x,y,hk,last,blank]
  exact z

def gates (hm : 1≤M) (r d : ℕ) :=
  chain ⟨_,dagger (Clock.gates hm)⟩ (chain ⟨_,Clock.fill hm⟩
    ⟨_,dagger (Stream.split hm (Mark.nonempty hm) (Stage.size M) (r+d))⟩)

theorem action (hm : 1≤M) (hs : r+(d+h)≤2*M) (v : ℕ) :
    PortAction (gates hm r d).2
      (fun a : Pair M r d h v => ket (first a)) (fun a => ket (last a)) 0 := by
  have t₁ : PortAction (dagger (Clock.gates hm)) (fun a : Pair M r d h v => ket (first a))
      (fun a => ket (middle a)) 0 :=
    PortAction.of_exact (Clock.right M) (Clock.left M)
      (fun a => Clock.clean hm (show r+d≤2*M by omega) (head (left a).val.1) (left a).val.2)
  have t₂ : PortAction (Clock.fill hm) (fun a : Pair M r d h v => ket (middle a))
      (fun a => ket (ready a)) 0 :=
    PortAction.of_exact (Clock.small M) ((Clock.room_eq M).symm.trans_le (Clock.large M)) (prep hm)
  have t₃ : PortAction (dagger (Stream.split hm (Mark.nonempty hm) (Stage.size M) (r+d)))
      (fun a : Pair M r d h v => ket (ready a)) (fun a => ket (last a)) 0 :=
    PortAction.of_exact (Stream.right _ _ _) (Rotation.fits M) (place hm hs)
  have t := chain_action (c:=⟨_,dagger (Clock.gates hm)⟩)
    (c':=chain ⟨_,Clock.fill hm⟩ ⟨_,dagger (Stream.split hm (Mark.nonempty hm) (Stage.size M) (r+d))⟩)
    t₁ (chain_action (c:=⟨_,Clock.fill hm⟩)
      (c':=⟨_,dagger (Stream.split hm (Mark.nonempty hm) (Stage.size M) (r+d))⟩) t₂ t₃)
  simpa only [zero_add,gates] using t
end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Clean Merge
section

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
theorem size_fast (m : Fast L) : Fast (fun q => size (L q)) :=
  nplus (Stage.size_fast m) (nplus (RowRecursionPrint.Split.span_fast m) (RowRecursionPrint.Split.span_fast m))
theorem extra_fast (m : Fast L) : Fast (fun q => extra (L q)) :=
  nplus (Stage.size_fast m) (size_fast m)
theorem bank_fast (m : Fast L) : Fast (fun q => bank (L q)) :=
  nplus (nplus (nplus (size_fast m) (extra_fast m)) (fast_const 2)) (fast_const 1)
theorem copy_fields {A B C D : ℕ → ℕ} (ha : Fast A) (hb : Fast B) (hc : Fast C) (hd : Fast D) :
    TableBits (fun q => joinAt (A q)
      (joinAt (B q) (joinAt (C q) id (fun _ => D q)) (fun _ => D q)) id) :=
  joinAt_fast (A:=fun q => joinAt (B q) (joinAt (C q) id (fun _ => D q)) (fun _ => D q))
    (B:=fun _ => id) ha
    (joinAt_fast (A:=fun q => joinAt (C q) id (fun _ => D q)) (B:=fun q _ => D q) hb
      (joinAt_fast (A:=fun _ => id) (B:=fun q _ => D q) hc
        (fun {_} h => h) (fun {_} _ => hd)) (fun {_} _ => hd)) (fun {_} h => h)

theorem copy_fast (m : Fast L) : TableBits (fun q => Clock.taps (L q)) :=
  copy_fields (A:=fun q => Stage.size (L q))
    (B:=fun q => bits (L q)+RowRecursionPrint.Split.span (L q))
    (C:=fun q => bits (L q)) (D:=fun q => Clock.size (L q))
    (Stage.size_fast m) (nplus (bits_fast m) (RowRecursionPrint.Split.span_fast m))
    (bits_fast m) (Clock.size_fast m)

theorem binary (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => ⟨bank (L q),fill (hm q)⟩) := by
  have f := m.comp TMPair.unpair.fst
  have h : Uniform parameters (fun q => bank (L q)) (fun q => fill (hm q)) :=
    wireBridge_print (size_fast m) (extra_fast m) (fast_const 2) (bank_fast m)
      (r:=fun q => copy (L q)) (s:=fun q => forget (L q))
      ⟨firstPair_fast,copy_fast f⟩
      ⟨firstPair_fast,fun {_} hi => nplus (Stage.size_fast f) hi⟩
      (fun q => nonempty (hm q)) (fun q => memory (hm q)) (fun _ => Nat.lt_succ_self _)
  exact ⟨bank_fast m,h,TMAdjoint.uniform_dagger h⟩
end Clock

namespace Insertion
def undo (f : Tail.Body) : Tail.Body := ⟨f.1,dagger f.2⟩
theorem inverse_print {F : ℕ → Tail.Body} (h : Printed F) : Printed (fun z => undo (F z)) :=
  ⟨h.1,h.2.2,TMAdjoint.uniform_dagger h.2.2⟩

theorem printed (m : Fast L) (r : Fast R) (d : Fast D) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => gates (hm q) (R q) (D q)) := by
  have s := Stream.printed m (Stage.size_fast m) (bits_fast m) (nplus r d)
    hm (fun q => Mark.nonempty (hm q))
  have f := chain_printed (Clock.binary m hm) (inverse_print s)
  have k := chain_printed (inverse_print (Clock.printed m hm)) f
  exact k

variable {M r d h v : ℕ}
def merge (hm : 1≤M) (r d h : ℕ) :=
  chain (undo (Rotation.read hm r d)) (chain (gates hm r d) (Rotation.read hm r (d+h)))
def startBits (a : Pair M r d h v) := Rotation.decoded (head (left a).val.1) (left a).val.2
def endBits (a : Pair M r d h v) := Rotation.decoded (head (Tail.blank (right a).val.1)) (right a).val

theorem merge_run (hm : 1≤M) (hs : r+(d+h)≤2*M) (v : ℕ) :
    PortAction (merge hm r d h).2
      (fun a : Pair M r d h v => ket (startBits a)) (fun a => ket (endBits a)) 0 := by
  have t₁ : PortAction (Rotation.read hm r d).2
      (fun a : Pair M r d h v => ket (first a)) (fun a => ket (startBits a)) 0 :=
    PortAction.of_exact ((Mark.small M).trans (le_max_left _ _))
      ((Stream.right _ _ _).trans (le_max_right _ _))
      (fun a => Rotation.action_pair hm (show r+d≤2*M by omega) (head (left a).val.1) (left a).val.2)
  have t₃ : PortAction (Rotation.read hm r (d+h)).2
      (fun a : Pair M r d h v => ket (last a)) (fun a => ket (endBits a)) 0 :=
    PortAction.of_exact ((Mark.small M).trans (le_max_left _ _))
      ((Stream.right _ _ _).trans (le_max_right _ _))
      (fun a => Rotation.action_pair hm hs (head (Tail.blank (right a).val.1)) (right a).val)
  have t := chain_action (c:=undo (Rotation.read hm r d))
    (c':=chain (gates hm r d) (Rotation.read hm r (d+h))) t₁.symm
    (chain_action (c:=gates hm r d) (c':=Rotation.read hm r (d+h)) (action hm hs v) t₃)
  simpa only [merge,zero_add] using t

theorem merge_printed (m : Fast L) (r : Fast R) (d : Fast D) (h : Fast H) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => merge (hm q) (R q) (D q) (H q)) :=
  by
    have f := chain_printed (Insertion.printed m r d hm) (Rotation.printed m r (nplus d h) hm)
    have g := chain_printed (inverse_print (Rotation.printed m r d hm)) f
    exact g

end Insertion
end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Pair Path
section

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
      ReachPad (Clock.long M) (ket (join (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) (rows M p))) := by
  let a := path M p false
  let b := path M p true
  let u : Fin (M+1) := 0
  let K : Fin (M+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have he : u.val+Scan.tallied a M = K.val := by
    rw [Scan.tallied_all]
    simp only [a,path_pos hd p false]
    rw [Fin.card_filter_val_lt,min_eq_right hk]
    exact Nat.zero_add _
  let N := Scan.space M 0
  have e : run (Scan.gates hm 0) (basisPad N (Scan.input a b u (zeros 0))) =
      basisPad N (join (code K) (Scan.input a b u (zeros 0))) :=
    (congrArg (run (Scan.gates hm 0)) (basisPad_eq (Scan.left M 0) _)).trans
      ((Scan.gate_run hm a b u K (zeros 0) he).trans
        (basisPad_eq (Scan.right M 0) (join (code K) (Scan.input a b u (zeros 0)))).symm)
  have h : Scan.input a b u (zeros 0) =
      join (Split.word a) (join (Split.word b) (zeros (bits M+0))) := by
    unfold Scan.input u
    rw [empty_clock,join_zero]
    rfl
  let x := Split.word a
  let z := Split.word b
  let t := zeros (bits M+0)
  have i₁ := (basisPad_assoc x z t N).symm.trans (basisPad_trailing _ _ N)
  have i₂ := (basisPad_assoc (code K) x (join z t) N).symm.trans
    ((basisPad_assoc (join (code K) x) z t N).symm.trans
      ((basisPad_trailing _ _ N).trans (basisPad_assoc (code K) x z N)))
  have hi := ((congrArg (basisPad N) h).trans i₁).trans (basisPad_eq (Clock.short M) (rows M p))
  have ho := ((congrArg (fun f => basisPad N (join (code K) f)) h).trans i₂).trans
    (basisPad_eq (Clock.long M) (join (code K) (rows M p)))
  exact (congrArg (run (Scan.gates hm 0)) hi.symm).trans (e.trans ho)

def clockSpace (M : ℕ) := 0+bits M
def lane (M : ℕ) := RowExtensionPrinter.space M (M+1)
def stageWidth (M : ℕ) := Layout.work (clockSpace M) (lane M)
def inputRoom (M : ℕ) := Load.room 0 (bits M) (M*bits M) (clockSpace M) (lane M)
def outputRoom (M : ℕ) := Layout.room 0 (bits M) 0 (Split.span M) (clockSpace M) (lane M)
theorem start (M : ℕ) : bits M+M*bits M ≤ lane M := RowExtensionPrinter.first M (M+1)
theorem final (M : ℕ) : bits M+0+Split.span M ≤ lane M := RowExtensionPrinter.second M (M+1)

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
      ket (padBits (final M) (join (join z (zeros 0)) (Split.word (path M p b)))) := by
  intro z
  rw [Mark.joinEnd,pad_eq,pad_eq]
  exact to_path hm hd hk p b

theorem change_run (hm : 1≤M) (hd : d≤2*M) (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    run (changeBoth hm) (ket (input hk p)) = ket (output hk p) :=
  together_run (c:=[]) (by rfl) (together_run (singleLine hm hd hk p false) (singleLine hm hd hk p true))
end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Path Stage
section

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

theorem a₁ (M : ℕ) : pairSize M ≤ inputRoom M := by
  have e := Load.before 0 (bits M) (M*bits M) (clockSpace M) (lane M)
  unfold Load.compact at e
  rw [Nat.zero_add] at e
  exact e
theorem a₂ (M : ℕ) : stageWidth M ≤ inputRoom M := Load.after 0 _ _ _ _
theorem a₃ (M : ℕ) : stageWidth M ≤ outputRoom M := Layout.before _ _ 0 _ _ _
theorem a₄ (M : ℕ) : bits M+(Split.span M+Split.span M) ≤ outputRoom M := by
  have e := Layout.after 0 (bits M) 0 (Split.span M) (clockSpace M) (lane M)
  unfold Layout.compact at e
  rw [Nat.zero_add,Nat.zero_add,Nat.add_zero] at e
  exact e

def marked (hk : k≤M) (p : HeckeEncoding.Labels k d) :=
  join (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) (rows M p)

theorem enter_run (hm : 1≤M) (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    run (enter hm) (ReachPad (a₁ M) (ket (pair hk p))) =
      ReachPad (a₂ M) (ket (input hk p)) := by
  have e := Load.run_load (Mark.nonempty hm) (show 0+bits M ≤ clockSpace M from le_rfl)
    (start M) (zeros 0) (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1)))
    (packedRows hk p false) (packedRows hk p true)
  have f := (basisPad_empty (pair hk p) (inputRoom M)).trans (basisPad_eq (a₁ M) _)
  have g := f.symm.trans (basisPad_eq
    (Load.before 0 (bits M) (M*bits M) (clockSpace M) (lane M)) (join (zeros 0) (pair hk p)))
  exact (congrArg (run (enter hm)) g).trans e

theorem leave_run (hm : 1≤M) (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    run (leave hm) (ReachPad (a₃ M) (ket (output hk p))) =
      ReachPad (a₄ M) (ket (marked hk p)) := by
  let K := code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))
  have e := Layout.run_layout (Mark.nonempty hm) (show 0+bits M ≤ clockSpace M from le_rfl)
    (final M) (zeros 0) K (zeros 0) (zeros 0)
    (Split.word (AppendRoute.path M p false)) (Split.word (AppendRoute.path M p true))
  let z := join (join (join (zeros 0) K) (join (zeros 0) (zeros 0))) (rows M p)
  have f : basisPad (outputRoom M) z = basisPad (outputRoom M) (marked hk p) := by
    unfold z
    rw [Mark.joinEnd]
    exact (basisPad_assoc (zeros 0) K (rows M p) _).trans (basisPad_empty _ _)
  have g := (basisPad_eq (Layout.after 0 (bits M) 0 (Split.span M) (clockSpace M) (lane M)) z).symm
  exact e.trans (g.trans (f.trans (basisPad_eq (a₄ M) (marked hk p))))

def body (hm : 1≤M) :=
  chain ⟨_,enter hm⟩ (chain ⟨_,changeBoth hm⟩ (chain ⟨_,leave hm⟩ ⟨_,dagger (Scan.gates hm 0)⟩))
def route (hm : 1≤M) := chain ⟨_,convert hm⟩ (body hm)

theorem port (hm : 1≤M) (hd : d≤2*M) (w : ℕ) :
    PortAction (route hm).2
      (fun q : Inputs M d w => ket (RectEncoder.input (AppendPort.label q)))
      (fun q => ket (rows M q.2.val)) 0 := by
  let h := fun q : Inputs M d w => Nat.le_of_lt_succ q.1.isLt
  have f := PortAction.of_exact (packet_fits M) (streams_fit M)
    (fun q : Inputs M d w => actual hm q)
  have a := PortAction.of_exact (a₁ M) (a₂ M)
    (fun q : Inputs M d w => enter_run hm (h q) q.2.val)
  have b : PortAction (changeBoth hm) (fun q : Inputs M d w => ket (input (h q) q.2.val))
      (fun q => ket (output (h q) q.2.val)) 0 :=
    PortAction.of_exact le_rfl le_rfl (fun q => by
      erw [ReachPad_self,ReachPad_self]
      exact change_run hm hd (h q) q.2.val)
  have c := PortAction.of_exact (a₃ M) (a₄ M)
    (fun q : Inputs M d w => leave_run hm (h q) q.2.val)
  have e := PortAction.of_exact (Clock.short M) (Clock.long M)
    (fun q : Inputs M d w => restore_length hm hd (h q) q.2.val)
  let last := chain ⟨_,leave hm⟩ ⟨_,dagger (Scan.gates hm 0)⟩
  have t := chain_action (c:=⟨_,leave hm⟩) (c':=⟨_,dagger (Scan.gates hm 0)⟩) c e.symm
  have u := chain_action (c:=⟨_,changeBoth hm⟩) (c':=last) b t
  have z := chain_action (c:=⟨_,enter hm⟩) (c':=chain ⟨_,changeBoth hm⟩ last) a u
  have out := chain_action (c:=⟨_,convert hm⟩) (c':=body hm) f z
  simp only [zero_add] at out
  exact out
end FourierSchur.RecursiveCompiler.Visits

end
end
