import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.Interactions.WindowMarks
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.AlphabetCircuits.GridRequestTM
set_option Elab.async true

-- Recursive Compiler Twin
section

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
theorem small (M : ℕ) : Stage.header M ≤ room M := Layout.after _ _ _ 0 _ _
theorem large (M : ℕ) : blocks M ≤ room M := Layout.before _ _ _ 0 _ _
theorem nonempty (hm : 1 ≤ M) : 0 < bits M := Nat.clog_pos (by decide) (by omega)
theorem pairFits (M : ℕ) : bits M+Split.span M+0 ≤ bank M := fits M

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

theorem joinEnd (x : Bits n) (e : Bits 0) : join x e = x := by
  funext i
  exact NandCompiler.join_left x e i

theorem output (hm : 1 ≤ M) (l : Bits (Stage.size M)) (k : Fin (M+1))
    (x y : AppendRoute.Reg M) :
    run (shuffle hm) (ReachPad (large M) (ket (stage l k x y))) =
      ReachPad (small M) (ket (source l k x y)) := by
  refine (Layout.run_layout (nonempty hm) (show Stage.size M+bits M ≤ prefixSize M from le_rfl)
    (pairFits M) l (code k) (Split.word x) (Split.word y) (zeros 0) (zeros 0)).trans ?_
  exact congrArg (fun a => ReachPad (small M) (ket a)) (joinEnd _ _)

theorem run_single (hm : 1 ≤ M) (k : Fin (M+1)) (a : Mask k.val r m)
    (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (wire hm d c) (ket (padBits (pairFits M)
      (join (join (code k) (Split.word (marks M d a))) (zeros 0)))) =
    ket (padBits (pairFits M) (join (join (code k) (Split.word (marks M c a))) (zeros 0))) := by
  rw [joinEnd,joinEnd,pad_eq,pad_eq]
  exact run_wire hm k a hd hc

theorem run_twin (hm : 1 ≤ M) (l : Bits (Stage.size M)) (k : Fin (M+1))
    (x y : Mask k.val r m) (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (twin hm d c) (ket (stage l k (marks M d x) (marks M d y))) =
      ket (stage l k (marks M c x) (marks M c y)) :=
  together_run (c:=[]) (by rfl)
    (together_run (run_single hm k x hd hc) (run_single hm k y hd hc))

theorem action (hm : 1 ≤ M) (l : Bits (Stage.size M)) (k : Fin (M+1))
    (x y : Mask k.val r m) (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (circuit hm d c) (ReachPad (small M) (ket (source l k (marks M d x) (marks M d y)))) =
      ReachPad (small M) (ket (source l k (marks M c x) (marks M c y))) := by
  rw [circuit,run_append,run_append,run_dagger,← output hm l k,
    LinearIsometryEquiv.symm_apply_apply,widen_run,run_twin hm l k x y hd hc,output]

theorem fee (hm : 1 ≤ M) (d c : ℕ) :
    (circuit hm d c).length ≤ 2*(48+blocks M+2*Stage.header M)+2*cost M (2*M+1) := by
  have a : (shuffle hm).length ≤ 48+blocks M+2*Stage.header M :=
    Layout.price (nonempty hm) (show Stage.size M+bits M ≤ prefixSize M from le_rfl) (pairFits M)
  have b := wire_cost hm d c
  erw [circuit,List.length_append,List.length_append,dagger_cost,widen_length,twin,
    together_length,together_length,List.length_nil]
  omega

section
variable {L D C : ℕ → ℕ}
theorem prefix_fast (hl : Fast L) : Fast (fun q => prefixSize (L q)) :=
  nplus (Stage.size_fast hl) (bits_fast hl)
theorem blocks_fast (hl : Fast L) : Fast (fun q => blocks (L q)) :=
  Layout.work_fast (prefix_fast hl) (bank_fast hl)
theorem room_fast (hl : Fast L) : Fast (fun q => room (L q)) :=
  Layout.room_fast (Stage.size_fast hl) (bits_fast hl) (Split.span_fast hl) (fast_const 0)
    (prefix_fast hl) (bank_fast hl)
theorem twin_print (hl : Fast L) (hd : Fast D) (hc : Fast C) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => blocks (L q)) (fun q => twin (hm q) (D q) (C q)) := by
  have hw := wire_print hl hd hc hm
  have ht := together_print (bank_fast hl) (bank_fast hl) hw hw
  have h := carry_uniform ht (prefix_fast hl)
  exact h
theorem circuit_print (hl : Fast L) (hd : Fast D) (hc : Fast C) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => room (L q)) (fun q => circuit (hm q) (D q) (C q)) := by
  have hs : Uniform parameters (fun q => room (L q)) (fun q => shuffle (hm q)) :=
    Layout.print (Stage.size_fast hl) (bits_fast hl) (Split.span_fast hl) (fast_const 0)
      (prefix_fast hl) (bank_fast hl) (fun q => nonempty (hm q))
      (fun _ => le_rfl) (fun _ => pairFits _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_dagger hs)
    (widen_uniform (twin_print hl hd hc hm) (room_fast hl) (fun _ => large _))) hs

end
end FourierSchur.RecursiveCompiler.Mark

end
end

-- Recursive Compiler Insert TM
section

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
    (split hm hw u t).length ≤ budget M u w := by
  have e : (openPair hw u M).length ≤ 48+work M u w+2*space M u w 0 :=
    RowExtensionPrinter.Layout.price hw (show u+w ≤ u+w from le_rfl) (a w M)
  have g : (closePair hw u M).length ≤ 48+work M u w+2*space M u w (Split.span M) :=
    RowExtensionPrinter.Layout.price hw (show u+w ≤ u+w from le_rfl) (b w M)
  have h := (Split.cost hm t).2
  unfold split budget
  erw [List.length_append,List.length_append,widen_length,widen_length,widen_length,dagger_cost]
  unfold double
  erw [together_length,together_length,SchurControl.length,List.length_nil]
  exact Nat.add_le_add (Nat.add_le_add e (by rw [Nat.zero_add,two_mul]; exact Nat.add_le_add h h)) g

theorem width_fast (m : Fast L) (u : Fast U) (w : Fast W) :
    Fast (fun q => full (L q) (U q) (W q)) :=
  let a := nplus u w
  let b := nplus w (Split.room_fast m)
  let k := Split.span_fast m
  max_fast (RowExtensionPrinter.Layout.room_fast u w (fast_const 0) k a b)
    (RowExtensionPrinter.Layout.room_fast u w k k a b)

theorem print (m : Fast L) (u : Fast U) (w : Fast W) (t : Fast T)
    (hm : ∀ q, 1≤L q) (hw : ∀ q, 0<W q) :
    Uniform parameters (fun q => full (L q) (U q) (W q))
      (fun q => split (hm q) (hw q) (U q) (T q)) := by
  have k := Split.span_fast m
  have v := nplus u w
  have f := nplus w (Split.room_fast m)
  have p := RowExtensionPrinter.Layout.print u w (fast_const 0) k v f hw
    (fun _ => le_rfl) (fun _ => a _ _)
  have r := RowExtensionPrinter.Layout.print u w k k v f hw
    (fun _ => le_rfl) (fun _ => b _ _)
  have s := carry_uniform (Split.gates_print m t hm) w
  have x := together_print v (nplus f f) (print_nil v) (together_print f f s s)
  have y := width_fast m u w
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform (TMAdjoint.uniform_dagger p) y (fun _ => le_max_left _ _))
    (widen_uniform x y (fun _ => temp _ _ _)))
    (widen_uniform r y (fun _ => le_max_right _ _))

theorem printed (m : Fast L) (u : Fast U) (w : Fast W) (t : Fast T)
    (hm : ∀ q, 1≤L q) (hw : ∀ q, 0<W q) :
    Printed (fun q => ⟨full (L q) (U q) (W q),split (hm q) (hw q) (U q) (T q)⟩) :=
  let h := print m u w t hm hw
  ⟨width_fast m u w,h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.RecursiveCompiler.Stream

end
end

-- Recursive Compiler Wires
section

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
    Function.Injective (middle (M:=M) (r:=r) hd) := by
  intro i j e
  obtain ⟨N,a,b,_,_,c,_,he⟩ := Ports.exit (by omega : 1 ≤ M) hd hn
  apply RowRecursion.raw_inj hd hn
  apply SmallUniform.ket_inj
  apply (ReachPad b).injective
  exact (he i).symm.trans ((congrArg (fun x => run c (ReachPad a (ket x))) e).trans (he j))

theorem entry_column (hd : 2 ≤ d) (ht : 0 < t) (s : Key M) (q : Inputs M (r+d) w) :
    front (recordBits s) (column (show 2 ≤ r+d by omega) t q) =
      ∑ z : Paired q.1.val r d, HeckeFactor.split (low r d) q.1.val t z q.2.val •
        ket (code (Ports.front hd (⟨s,q.1,z⟩ : Upper M r d))) := by
  rcases q with ⟨k,p⟩
  rw [column,front_sum]
  symm
  refine Fintype.sum_of_injective (mergePair (k:=k.val) (low r d))
    (pair_injective _) _ _ ?_ ?_
  · intro z hz
    have e : HeckeFactor.encode k.val (r+d) t z p.val = 0 :=
      HeckeSplit.unsupported_zero _ (HeckeCharacter.realization _ _) ht _ z hz p.val
    rw [e,zero_smul]
    simp only [front,map_zero]
    rfl
  · intro z
    rw [front_smul,front_ket]
    simp only [Ports.front,RowRecursionLedger.Stage.old,RowHalvingPrint.enc,
      RowHalvingPrint.packed,RowHalvingPrint.packedSide,HalfRoute.data,HodgeLift.code_prod]
    rfl

theorem entry_sum (hd : 2 ≤ d) (ht : 0 < t) (ψ : Words (Source M r d h w)) :
    entry hd t ψ = ∑ x, ψ x • ∑ z : Pairs x, weight t x z •
      ket (Stage.packed hd (⟨x,z⟩ : Basis M r d h w)) := by
  unfold entry
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [entry_column hd ht]
  simp only [← Stage.front_layout]
  rfl

theorem middle_column (hd : 2 ≤ d) (x : Source M r d h w) :
    (∑ i, upperWords M w r d h t i x • ket (middle hd i)) =
      ∑ z : Pairs x, weight t x z • ket (middle hd (index ⟨x,z⟩)) := by
  simp only [upperWords,Matrix.submatrix_apply,id_eq,AppendInsert.split]
  rw [block_column]
  unfold AppendInsert.splitWords
  rw [block_column]
  rfl

theorem middle_sum (hd : 2 ≤ d) (ψ : Words (Source M r d h w)) :
    liftWords (middle hd) (act (upperWords M w r d h t) ψ) =
      ∑ x, ψ x • ∑ z : Pairs x, weight t x z • ket (Stage.raw hd (⟨x,z⟩ : Basis M r d h w)) := by
  simp only [liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e := middle_column (t:=t) hd x
  unfold middle at e
  simp only [Stage.back_layout] at e
  rw [← e,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (upperWords M w r d h t i x) (ψ x),mul_smul]
    rfl

theorem split_run (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    run (Stage.separate hm hn) (ReachPad (Stage.sepIn M r d) (entry hd t ψ)) =
      ReachPad (Stage.sepOut M r d) (liftWords (middle hd) (act (upperWords M w r d h t) ψ)) := by
  rw [entry_sum hd ht,middle_sum]
  simp only [map_sum,map_smul,Stage.separate_run hm hd hn]

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Image
section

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
    join l (RowHalvingPrint.enc M hd ⟨k,(x,y)⟩) = Resize.data hd M l x y := by
  simp only [RowHalvingPrint.enc,RowHalvingPrint.packed,RowHalvingPrint.packedSide,HalfRoute.data,
    HodgeLift.code_prod]
  have e := funext (SmallUniform.fin_numbered k)
  exact congrArg (join l) (congrArg₂ join (congrArg (fun u => join u (Resize.payload hd M x)) e)
    (congrArg (fun u => join u (Resize.payload hd M y)) e))

theorem same (hd : 2 ≤ d) (i : Upper M r d) :
    middle hd i = smallBits hd M i := by
  refine (RectOne.pair_code (Ports.back hd i).1 (Ports.back hd i).2).trans ?_
  exact encoded hd (lengthField i) i.2.2.2.1 i.2.2.2.2 (label (clocks i))

def tags (i : Live M r d v) :=
  label (M:=M) (lowerClock i.val.1,i.val.2.1,marks M d i.val.2.2.1.2.1,
    marks M d i.val.2.2.1.2.2)

theorem live (hd : 2 ≤ d) (i : Live M r d v) :
    ∑ j, upperEncoder M r d t j i.val • ket (smallBits hd (d*v) j) =
      front (tags i) (column hd t (fit (res i))) := by
  rcases i with ⟨⟨a,k,z,p⟩,hp⟩
  unfold upperEncoder encoder HeckeFactor.residual
  rw [block_column,block_column,block_column]
  simp only [column,front,map_sum,map_smul]
  have hk := @front_ket
  unfold front at hk
  simp only [hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with ⟨x,y⟩
  let i : Live M r d v := ⟨⟨a,k,z,p⟩,hp⟩
  exact congrArg (fun u => HeckeFactor.encode z.1.val d t (x,y) p • ket u)
    (encoded hd (fit (res i)).1 x y (tags i)).symm

def projected (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  act (upperEncoder M r d t) (preGood M w r d h v t ψ)

def outgoing (hd : 2 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
    front (tags i) (column hd t (fit (res i)))

theorem distribute {I : Type} [Fintype I] {n : ℕ} (e : I → Space n)
    (f : I → ℂ) (a : ℂ) :
    ∑ i, (f i * a) • e i = a • ∑ i, f i • e i := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,mul_smul]

theorem aligned (hd : 2 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    liftWords (smallBits hd (d*v)) (projected t v ψ) = outgoing hd t v ψ := by
  simp only [projected,outgoing,liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm,← Fintype.sum_subtype_add_sum_subtype (fun i => preWidth i ≤ v)]
  have hz (i : AppendInsert.Stage M r d) (hi : ¬preWidth i ≤ v) :
      preGood M w r d h v t ψ i = 0 := by
    by_contra he
    exact hi (length_test ψ i he).1
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : AppendInsert.Stage M r d // ¬preWidth i ≤ v})),
    add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← live]
    exact distribute (fun j => ket (smallBits hd (d*v) j))
      (fun j => upperEncoder M r d t j i.val) (preGood M w r d h v t ψ i.val)
  · intro i _
    simp only [hz _ i.property,mul_zero,zero_smul,Finset.sum_const_zero]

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
    (ψ : Words (Source M r d h w)) : ‖entry hd t ψ‖ = ‖ψ‖ := by
  have he := RowRecursion.input_norm hd hn ht ψ
  rw [RowRecursion.input,lift_norm _ (raw_inj hd hn)] at he
  rw [← (ReachPad (Stage.sepIn M r d)).norm_map,← (run (Stage.separate hm hn)).norm_map,
    split_run hm hd hn ht,LinearIsometry.norm_map,lift_norm _ (middle_inj hd hn),he]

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
theorem first (M r d N : ℕ) : Stage.entrance M r d ≤ area M r d N :=
  (Stage.sepIn M r d).trans (le_max_left _ _)
theorem last (M r d N : ℕ) : Resize.size (Stage.header M) N d ≤ area M r d N :=
  ((Cut.after _ _ _ _).trans (Nat.le_add_right _ 3)).trans (le_max_right _ _)
theorem guardLeft (M N d : ℕ) : Resize.size (Stage.header M) M d ≤ Cut.room (Stage.header M) M N d+3 :=
  (Cut.before _ _ _ _).trans (Nat.le_add_right _ 3)
theorem guardRight (M N d : ℕ) : Resize.size (Stage.header M) N d ≤ Cut.room (Stage.header M) M N d+3 :=
  (Cut.after _ _ _ _).trans (Nat.le_add_right _ 3)

theorem active_output (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (Cut.gates (Stage.tagPos hm) M (d*v) d)
      (ReachPad (guardLeft M (d*v) d) (liftWords (middle hd) (projected t v ψ))) =
    ReachPad (guardRight M (d*v) d) (outgoing hd t v ψ) := by
  rw [← aligned]
  simp only [liftWords,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : projected t v ψ i = 0
  · rw [he,zero_smul,zero_smul]
  · have hp := RowRecursion.good_pass (v:=v) (t:=t) ψ i he
    have hM : i.2.2.1.1.val ≤ M := Nat.le_of_lt_succ (RowRecursion.lengthField i).isLt
    rw [same]
    exact congrArg (fun z => projected t v ψ i • z)
      (Cut.passed (Stage.tagPos hm) hd hM hp (label (RowRecursion.clocks i)) i.2.2.2.1 i.2.2.2.2)

def transport (hm : 1 ≤ M) (r d N : ℕ) (z : Space (Resize.size (Stage.header M) M d)) :=
  ReachPad (le_max_right (Stage.sepSize M r d) _)
    (run (Cut.gates (Stage.tagPos hm) M N d) (ReachPad (guardLeft M N d) z))

theorem send (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (N : ℕ) (ψ : Words (Source M r d h w)) :
    run (gates hm hn N) (ReachPad (first M r d N) (entry hd t ψ)) =
      transport hm r d N (liftWords (middle hd) (act (upperWords M w r d h t) ψ)) := by
  have h₁ := le_max_left (Stage.sepSize M r d) (Cut.room (Stage.header M) M N d+3)
  have h₂ := le_max_right (Stage.sepSize M r d) (Cut.room (Stage.header M) M N d+3)
  have e := Stage.enlarge h₁ (split_run hm hd hn ht ψ)
  have e' := Stage.enlarge_input h₂ (rfl :
    run (Cut.gates (Stage.tagPos hm) M N d) (ReachPad (guardLeft M N d)
      (liftWords (middle hd) (act (upperWords M w r d h t) ψ))) = _)
  have ee := Stage.chain_run e e'
  unfold gates transport
  exact ee

theorem accept (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    transport hm r d (d*v) (liftWords (middle hd) (projected t v ψ)) =
      ReachPad (last M r d (d*v)) (outgoing hd t v ψ) := by
  rw [transport,active_output hm hd t v ψ]
  exact ReachPad_comp (guardRight M (d*v) d)
    (le_max_right (Stage.sepSize M r d) _) (outgoing hd t v ψ)

theorem certificate (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    let c := gates hm hn (d*v)
    let x := ReachPad (first M r d (d*v)) (entry hd t ψ)
    let y := ReachPad (last M r d (d*v)) (outgoing hd t v ψ)
    let e := ‖act (upperWords M w r d h t) ψ - projected t v ψ‖
    ‖run c x-y‖ = e ∧ ‖run (dagger c) y-x‖ = e := by
  intro c x y e
  have f : ‖run c x-y‖ = e := by
    unfold c x y
    rw [send hm hd hn ht,← accept hm hd,transport,transport,← map_sub,
      LinearIsometry.norm_map,← map_sub,LinearIsometryEquiv.norm_map,← map_sub,
      LinearIsometry.norm_map]
    exact RowRecursion.lift_distance (middle hd) (middle_inj hd hn)
      (act (upperWords M w r d h t) ψ) (projected t v ψ)
  refine ⟨f,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,f]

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
    ReachPad (show Stage.header M + RowHalvingPrint.pairBits (d*v) d ≤ _ from guardRight M (d*v) d) (front l (column hd s (fit q))) := by
  simp only [column,front_sum,front_smul,front_ket,map_sum,map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with ⟨x,y⟩
  erw [encoded,encoded]
  exact congrArg (fun u => HeckeFactor.encode q.1.val d s (x,y) q.2.val • u)
    (Cut.passed (Stage.tagPos hm) hd (Nat.le_of_lt_succ q.1.isLt)
      (Nat.le_of_lt_succ (fit q).1.isLt) l x y)

theorem cut_all (hm : 1 ≤ M) (hd : 2 ≤ d) (s t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (Cut.gates (Stage.tagPos hm) M (d*v) d)
      (ReachPad (show Stage.header M + RowHalvingPrint.pairBits M d ≤ _ from guardLeft M (d*v) d) (full hd s t v ψ)) =
    ReachPad (show Stage.header M + RowHalvingPrint.pairBits (d*v) d ≤ _ from guardRight M (d*v) d) (narrow hd s t v ψ) := by
  simp only [full,narrow,map_sum,map_smul,cut_column hm hd]

theorem full_eq (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    full hd t t v ψ = liftWords (middle hd) (projected t v ψ) := by
  apply (ReachPad (guardLeft M (d*v) d)).injective
  apply (run (Cut.gates (Stage.tagPos hm) M (d*v) d)).injective
  erw [cut_all hm hd t t v ψ,active_output hm hd t v ψ]
  rfl

theorem full_norm (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) : ‖full hd t t v ψ‖ ≤ ‖ψ‖ := by
  have h := RowRecursion.packed_norm hd hn ht v ψ
  rw [packed,lift_norm _ (raw_inj hd hn)] at h
  erw [full_eq hm hd,lift_norm _ (middle_inj hd hn)]
  exact h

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
    Resize.size (Stage.header M) N d ≤ 10*allowance M := by
  obtain ⟨ha,hb,_,hc⟩ := Ports.estimates hm hn
  have hk : RowRecursionPrint.Split.span M ≤ allowance M := hb
  have hx : bits N ≤ allowance M := (Nat.clog_mono_right 2 (Nat.succ_le_succ hv)).trans ha
  have hy : N*Nat.clog 2 d ≤ allowance M := (Nat.mul_le_mul_right _ hv).trans hc
  unfold Resize.size RowRecursionPrint.Heads.span Stage.header Stage.size
  omega

theorem control_size (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M) :
    Cut.room (Stage.header M) M N d+3 ≤ 30*allowance M ∧
    (Cut.gates (Stage.tagPos hm) M N d).length ≤ 3000*allowance M := by
  have ha := widths hm hn (le_refl M)
  have hb := widths hm hn hv
  have he := Cut.price (Stage.tagPos hm) M N d
  have ht : bits M+1 ≤ allowance M :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hm)
  have hf : RowRecursionPrint.count (bits M) ≤ 14*allowance M := by
    unfold RowRecursionPrint.count RowRecursionPrint.block
    omega
  have h₁ : Guard.work M (Stage.header M) (Cut.letters M d) ≤ 26*allowance M := by
    change Resize.size (Stage.header M) M d + (1+(RowRecursionPrint.count (bits M)+1)) ≤ _
    omega
  have h₂ : Resize.bank (Stage.header M) M N d ≤ 23*allowance M := by
    unfold Resize.bank
    omega
  unfold Cut.room
  omega

theorem bill (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M) :
    let c := gates hm hn N
    c.length + 6*area M r d N ≤ AppendRoute.fee M ∧
    (dagger c).length + 6*area M r d N ≤ AppendRoute.fee M := by
  intro c
  rw [dagger_cost]
  have hh := (Stage.complete_price hm hn hv).2
  obtain ⟨hs,hb⟩ := control_size hm hn hv
  have hf : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  simp only [c,gates,List.length_append,widen_length,hf,area]
  omega

theorem dimension_fast (m : Fast L) (r : Fast R) (d : Fast D) (n : Fast B) :
    Fast (fun q => area (L q) (R q) (D q) (B q)) :=
  max_fast (max_fast (Stage.loadSize_fast m r d) (Stage.rearrange_fast m r d))
    (nplus (Cut.room_fast (Stage.header_fast m) m n d) (fast_const 3))

theorem print (m : Fast L) (r : Fast R) (d : Fast D) (n : Fast B)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => area (L q) (R q) (D q) (B q))
      (fun q => gates (hm q) (hn q) (B q)) := by
  have hw := dimension_fast m r d n
  have h := Cut.print (Stage.header_fast m) m n d (fun q => Stage.tagPos (hm q))
  exact TMAdjoint.uniform_append
    (widen_uniform (Stage.separate_print m r d hm hn) hw (fun _ => le_max_left _ _))
    (widen_uniform h hw (fun _ => le_max_right _ _))

theorem printed (m : Fast L) (r : Fast R) (d : Fast D) (n : Fast B)
    (hm : ∀ q, 1 ≤ L q) (hn : ∀ q, R q+D q ≤ 2*L q) :
    Printed (fun q => ⟨area (L q) (R q) (D q) (B q),gates (hm q) (hn q) (B q)⟩) :=
  let h := print m r d n hm hn
  ⟨dimension_fast m r d n,h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.RecursiveCompiler
end

end

-- Recursive Compiler Order
section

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
    column hd t q = InteractionLayerNext.Order.column (by omega) t q := by
  rw [column,Fintype.sum_prod_type]
  simp only [InteractionLayerNext.Order.column,InteractionLayerNext.Order.pair_code]
  rfl

theorem entry_order (hd : 2 ≤ d) (t : ℝ) (ψ : Words (Source M r d h w)) :
    entry hd t ψ =
      ∑ x, ψ x • front (recordBits (AppendInsert.key (r+d) x))
        (InteractionLayerNext.Order.column (show 1 ≤ r+d by omega) t (AppendInsert.restrict r d h x)) := by
  simp only [entry,order_eq]
  rfl

theorem narrow_order (hd : 2 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    narrow hd 1 t v ψ =
      ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
        front (tags i) (InteractionLayerNext.Order.output (show 1 ≤ d by omega)
          (AppendPort.label (fit (res i)))) := by
  simp only [narrow,order_eq,InteractionLayerNext.Order.output_label]
  rfl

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

theorem word_zero (x : Reg M) (hx : code x = zeros _) : word x = zeros (span M) := by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin (width (Digit M)) ≃
    Fin (M*width (Digit M))).surjective j
  have e := congrFun hx (loc (Fin M) (width (Digit M)) (i,b))
  rw [code_loc] at e
  exact (SchurCode.pack_bit (fun i => code (x i)) i b).trans e

theorem lower_zero (r d h : ℕ) (q : Inputs M (r+d) v) :
    recordBits (AppendInsert.key (r+d) (AppendPort.weaken r d h q)) = zeros (Stage.pairSize M) := by
  have e := RowHalving.empty_lower r d h q
  unfold AppendPort.lower AppendInsert.lowerReg at e
  erw [HodgeLift.code_prod,← RowExtensionPrinter.join_zero (width (Reg M)) (width (Reg M)),
    Fisher.join_eq] at e
  erw [recordBits,word_zero _ e.1,word_zero _ e.2,RowExtensionPrinter.join_zero]
  rfl

def weak (r d h : ℕ) (x : Domain M (r+d) v) : Words (Source M r d h v) :=
  WithLp.toLp 2 (fun j => ∑ i, if j = AppendPort.weaken r d h i then amplitude x i else 0)

def permuted (hd : 2 ≤ r) (x : Domain M r v) : Space (RowHalvingPrint.pairBits M r) :=
  PulseRoutePlace.transport (InteractionLayerNext.Order.order M r).symm (RowHalving.permutation hd x)

theorem permuted_norm (hd : 2 ≤ r) (x : Domain M r v) : ‖permuted hd x‖ = 1 := by
  exact (PulseRoutePlace.transport (InteractionLayerNext.Order.order M r).symm).norm_map _ |>.trans
    (RowHalving.target_norm hd x)

theorem weak_grouped {n : ℕ} (h : ℕ) (x : Domain M (r+d) v)
    (F : Source M r d h v → Space n) :
    ∑ j, weak r d h x j • F j =
      ∑ i, amplitude x i • F (AppendPort.weaken r d h i) := by
  refine Eq.trans ?_ (RowRecursion.grouped (AppendPort.weaken r d h) (amplitude x) F)
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun a : ℂ => a • F j) ?_
  simp only [weak,WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : j = AppendPort.weaken r d h i <;> simp [e]

theorem lift_self (x : Inputs M r v) : RowHalving.liftLabel (le_refl r) x = x := by
  rcases x with ⟨k,⟨s,z⟩,h⟩
  rfl

theorem permuted_sum (hd : 2 ≤ r) (x : Domain M r v) :
    permuted hd x = ∑ i, amplitude x i • column hd 1 i := by
  simp only [permuted,← RowHalving.target,RowHalving.state_one,map_sum,map_smul,
    InteractionLayerNext.Order.output_eq,InteractionLayerNext.Order.output_label,lift_self,order_eq]
  rfl

theorem weak_entry (hd : 2 ≤ d) (h : ℕ) (x : Domain M (r+d) v) :
    entry hd 1 (weak r d h x) =
      front (zeros (Stage.pairSize M)) (permuted (show 2 ≤ r+d by omega) x) := by
  rw [entry]
  have e := weak_grouped h x
    (fun j => front (recordBits (AppendInsert.key (r+d) j))
      (column (show 2 ≤ r+d by omega) 1 (AppendInsert.restrict r d h j)))
  refine e.trans ?_
  rw [permuted_sum,front_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lower_zero,RowHalving.restrict_weaken,front_smul]

theorem weak_norm (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (h : ℕ) (x : Domain M (r+d) v) :
    ‖weak r d h x‖ = 1 := by
  rw [← entry_norm hm hd hn zero_lt_one,weak_entry hd]
  change ‖front (zeros (Stage.pairSize M)) (permuted (by omega : 2 ≤ r+d) x)‖ = 1
  rw [front,LinearIsometry.norm_map,permuted_norm]

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Inverse
section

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
    ‖act (upperWords M w r (2*Δ) h t) ψ - projected t v ψ‖ ≤ Real.exp (-A*L') * ‖ψ‖ := by
  have e := tested_error hL hC hA hΔ hu hs ψ
  dsimp only [RowRecursion.tested,RowRecursion.ideal] at e
  rw [← pass_on_good,lift_distance _ (flag_inj (by omega) (by omega) _)] at e
  exact e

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

theorem cap_fast : Fast cap := by
  have w := (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.snd).snd).snd
  have a := RowExtension.Integrated.middle
  exact SmallUniform.nprod (SmallUniform.nprod (fast_const 2)
    (RowHalvingPrint.delta_fast leading a.snd)) (RowHalvingPrint.width_fast a.fst a.snd w)

theorem device_printed {M R D N : ℕ → ℕ} (m : Fast M) (r : Fast R) (d : Fast D) (n : Fast N) :
    Printed (fun q => device (M q) (R q) (D q) (N q)) := by
  have hx : Fast (fun q => expand (M q) (R q) (D q)) :=
    SmallUniform.max_fast (fast_const 1) (SmallUniform.max_fast m (SmallUniform.nplus r d))
  exact printed hx r d n (fun _ => le_max_left _ _) (fun q => room (M q) (R q) (D q))

theorem binary : Printed printer := by
  unfold printer
  exact device_printed fields_fast.fst fields_fast.snd.fst fields_fast.snd.snd cap_fast

def selected (x : Input L M u s w) : Σ n, Circuit n :=
  let hm := (RowRecursionPrice.scale x).2.2.2
  let hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
  ⟨area M (retained L u) (2*delta L u) (boundary L M u w),
    gates hm (by omega : retained L u+2*delta L u ≤ 2*M) (boundary L M u w)⟩

theorem exact_job (x : Input L M u s w) (N : ℕ) :
    printer (InteractionLayerNext.Rows.pack N L M u s w) = selected x := by
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
  have h (a : ℕ) (ha : 1 ≤ a) (hb : retained L u+2*delta L u ≤ 2*a) (e : a=M) :
      (⟨area a (retained L u) (2*delta L u) (boundary L M u w),
        gates ha hb (boundary L M u w)⟩ : Σ n, Circuit n) = selected x := by subst a; rfl
  have eq : expand M (retained L u) (2*delta L u) = M := by unfold expand; omega
  have data : fields (InteractionLayerNext.Rows.pack N L M u s w) =
      (M, retained L u, 2*delta L u) := by
    simp only [fields, InteractionLayerNext.Rows.pack, Nat.unpair_pair]
  have cb : cap (InteractionLayerNext.Rows.pack N L M u s w) = boundary L M u w := by
    simp only [cap, InteractionLayerNext.Rows.pack, Nat.unpair_pair]
  unfold printer
  rw [data,cb]
  exact h _ (le_max_left _ _) (room M (retained L u) (2*delta L u)) eq

theorem cost (x : Input L M u s w) :
    let c := selected x
    c.2.length + 6*c.1 ≤ AppendRoute.fee M ∧
      (dagger c.2).length + 6*c.1 ≤ AppendRoute.fee M := by
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
  exact bill hm (by omega : retained L u+2*delta L u ≤ 2*M)
    (RowRecursionPrice.boundary_ok x).2.2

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
    pairStep c p q ε := by
  have eq := certificate hm hd hn ht v ψ
  exact ⟨eq.1.trans_le hε,eq.2.trans_le hε⟩

theorem terminal_error (x : Input L M u s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ (L:ℝ)) (ψ : Words (Labels L M u s w)) :
    let r := retained L u
    let d := 2*delta L u
    let t := parameter L (delta L u)
    ‖CutLaw.act (AppendInsert.upperWords M w r d (s-u) t) ψ -
      projected t (width M u w) ψ‖ ≤ Real.exp (-A*L)*‖ψ‖ := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) x.scale)
  obtain ⟨_,hΔ,hu,he,_⟩ := RowRecursionPrice.cut_ok x
  have ha := x.site
  have hp := x.upper
  have hs : retained L u+(2*delta L u+(s-u)) ≤ 2*M := by omega
  have h := error (r:=retained L u) (h:=s-u) (w:=w) hl hM hA hΔ (by omega) hs ψ
  dsimp only at h
  rw [show CutWidth.cutoff M (retained L u+2*delta L u) w = width M u w by rw [he]; rfl] at h
  exact h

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
    pairStep z.2 p q (ε*‖ψ‖) := by
  exact ⟨first M r d (d*v), last M r d (d*v),
    fun ψ => matching_action (ε:=ε*‖ψ‖) hm hd hn ht v ψ (bound ψ)⟩

theorem acts (x : Input L M u s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ (L:ℝ)) :
    Acts x (selected x) (Real.exp (-A*L)) := by
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) x.scale)
  have hΔ := (RowRecursionPrice.cut_ok x).2.1
  have hd : 2 ≤ 2*delta L u := by omega
  have hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
  have ht := zero_lt_one.trans (parameter_gt hl hΔ)
  have hroom : retained L u+2*delta L u ≤ 2*M := by omega
  have result := act_gate (r:=retained L u) (h:=s-u) (w:=w)
    (ε:=Real.exp (-A*L)) hm hd hroom ht (width M u w) (terminal_error x hM hA)
  dsimp only [Acts,selected,Labels,boundary]
  dsimp only at result
  exact result

def request (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let u := z.unpair.2.unpair.2.unpair.1
  let w := z.unpair.2.unpair.2.unpair.2.unpair.1
  Rows.pack (L^2) L M u (base L u) w

theorem request_fast : Fast request := by
  have q := TMPair.unpair.comp TMPair.unpair.fst
  have w := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp w.snd
  have y := TMPair.unpair.comp u.snd
  have l := (RowHalvingPrint.small_clog.comp q.fst).binary
  exact Rows.pack_fast (SmallUniform.npow l 2) l w.fst u.fst
    (RowHalvingPrint.base_fast l u.fst) y.fst

theorem request_eq (L M u w a i : ℕ) :
    request (job L M u w a i) = Rows.pack (L^2) L M u (base L u) w := by
  simp only [request,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

def inverse (z : ℕ) := Rows.directed (printer (request z)) true

theorem inverse_printed : Printed inverse := by
  have hw := binary.1.comp request_fast
  have hd := SmallUniform.uniform_reindex binary.2.2 request_fast
  exact ⟨hw,hd,TMAdjoint.uniform_dagger hd⟩

theorem inverse_eq (x : RowHalvingScale.Input L M u w) (a i : ℕ) :
    inverse (job L M u w a i) =
      Rows.directed (selected (RowHalvingScale.extension x)) true := by
  rw [inverse,request_eq,exact_job (RowHalvingScale.extension x)]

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
    Backward y (Rows.directed z true) A := by
  obtain ⟨p,q,act⟩ := h
  exact ⟨hz,p,q,fun ψ => (act ψ).2⟩

theorem terminal (x : RowHalvingScale.Input L M u w) (ha : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ (L:ℝ)) (a i : ℕ) :
    Backward (RowHalvingScale.extension x) (inverse (job L M u w a i)) (Real.exp (-A*L)) := by
  rw [inverse_eq x]
  have y := RowHalvingScale.extension x
  exact terminal_bound y (z:=selected y) (cost y).2 (acts y (RowHalvingScale.terminal_scale x ha).1 hA)

end FourierSchur.RecursiveCompiler
end

end

-- Recursive Compiler Tail
section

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
    key (r+c) (AppendPort.weaken r c 0 q) = blank q.1 := by
  have hz : AppendInsert.marked (r+c) (AppendPort.weaken r c 0 q).2.val =
      (fun _ _ => 0) := by
    funext b i
    have e := (RowHalving.row_weaken r c 0 q b i).trans_lt (CutRatioDelete.row_lt q.2.val b i)
    exact if_neg e.not_ge
  unfold key
  rw [hz]
  rfl

def packed (hc : 2 ≤ c) (i : Slots M r c) : Bits (Stage.header M + RowHalvingPrint.pairBits M c) :=
  middle hc (⟨blank i.1,i⟩ : RowRecursion.Upper M r c)

theorem packed_inj (hc : 2 ≤ c) (hs : r+c ≤ 2*M) :
    Function.Injective (packed (M:=M) (r:=r) hc) := by
  intro a b e
  exact congrArg (fun i : RowRecursion.Upper M r c => i.2) (middle_inj hc hs e)

theorem frontBound (M r c : ℕ) :
    Stage.pairSize M + RowHalvingPrint.pairBits M (r+c) ≤ Stage.sepSize M r c :=
  Stage.sepIn M r c

theorem backBound (M r c : ℕ) :
    Stage.header M + RowHalvingPrint.pairBits M c ≤ Stage.sepSize M r c :=
  Stage.sepOut M r c

def packet (hc : 2 ≤ c) (t : ℝ) (s : Key M) (q : Inputs M (r+c) w) :=
  ∑ z : Paired q.1.val r c, HeckeFactor.split (low r c) q.1.val t z q.2.val •
    ket (middle hc (⟨s,q.1,z⟩ : RowRecursion.Upper M r c))

theorem single (hm : 1 ≤ M) (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    (x : Source M r c h w) :
    run (Stage.separate hm hs) (ReachPad (frontBound M r c)
      (front (recordBits (key (r+c) x)) (column (show 2 ≤ r+c by omega) t (restrict r c h x)))) =
      ReachPad (backBound M r c) (packet hc t (key (r+c) x) (restrict r c h x)) := by
  have ef : front (recordBits (key (r+c) x))
      (column (show 2 ≤ r+c by omega) t (restrict r c h x)) =
      ∑ z : Pairs x, weight t x z • ket (Stage.packed hc (⟨x,z⟩ : Basis M r c h w)) := by
    rw [entry_column hc ht]
    simp only [← Stage.front_layout]
    rfl
  have eb : packet hc t (key (r+c) x) (restrict r c h x) =
      ∑ z : Pairs x, weight t x z • ket (Stage.raw hc (⟨x,z⟩ : Basis M r c h w)) := by
    simp only [← Stage.back_layout]
    rfl
  have action :
      run (Stage.separate hm hs) (ReachPad (Stage.sepIn M r c)
        (∑ z : Pairs x, weight t x z • ket (Stage.packed hc (⟨x,z⟩ : Basis M r c h w)))) =
      ReachPad (Stage.sepOut M r c)
        (∑ z : Pairs x, weight t x z • ket (Stage.raw hc (⟨x,z⟩ : Basis M r c h w))) := by
    simp only [map_sum,map_smul,Stage.separate_run hm hc hs]
  rw [ef,eb]
  exact action

theorem send (hm : 1 ≤ M) (hc : 2 ≤ c) (hs : r+c ≤ 2*M) (ht : 0 < t)
    (q : Inputs M (r+c) w) :
    run (Stage.separate hm hs) (ReachPad (frontBound M r c)
      (front (zeros (Stage.pairSize M)) (column (show 2 ≤ r+c by omega) t q))) =
      ReachPad (backBound M r c) (∑ i, splitWords M w r c t i q • ket (packed hc i)) := by
  have e := single hm hc hs ht (AppendPort.weaken r c 0 q)
  rw [lower_zero,RowHalving.restrict_weaken,key_blank] at e
  refine e.trans (congrArg (ReachPad (backBound M r c)) ?_)
  rcases q with ⟨k,p⟩
  unfold splitWords
  rw [block_column]
  rfl

def enlarged (hc : 2 ≤ d+h) (s : ℝ) (ψ : Words (Source M r d h w)) :=
  ∑ x, ψ x • column (show 2 ≤ r+(d+h) by omega) s x

def ideal (hc : 2 ≤ d+h) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (packed hc) (act (encoder M r (d+h) t) (CutLaw.full M w r d h t ψ))

theorem send_full (hm : 1 ≤ M) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    run (Stage.separate hm hs) (ReachPad (frontBound M r (d+h))
      (front (zeros (Stage.pairSize M)) (enlarged hc t ψ))) =
      ReachPad (backBound M r (d+h)) (ideal hc t ψ) := by
  rw [ideal,AppendInsert.post_words ht]
  simp only [liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm,enlarged,front_sum]
  simp only [front_smul,map_sum,map_smul,send hm hc hs ht,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]

def badge (i : Live M r c v) :=
  label (M:=M) (RowRecursion.lowerClock (blank i.val.1),tag i.val)

def child (hc : 2 ≤ d+h) (s t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r (d+h) v, postGood M w r d h v t ψ i.val •
    front (badge i) (column hc s (res i))

theorem row (hc : 2 ≤ c) (i : Live M r c v) :
    ∑ j, encoder M r c t j i.val • ket (packed hc j) = front (badge i) (column hc t (res i)) := by
  rcases i with ⟨⟨k,z,p⟩,hp⟩
  unfold encoder HeckeFactor.residual
  rw [block_column,block_column]
  simp only [column,front_sum,front_smul,front_ket]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with ⟨x,y⟩
  rw [packed,same]
  erw [encoded]
  rfl

theorem child_eq (hc : 2 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    liftWords (packed hc) (act (encoder M r (d+h) t) (postGood M w r d h v t ψ)) =
      child hc t t v ψ := by
  simp only [child,liftWords,act_apply,Finset.sum_smul]
  rw [Finset.sum_comm,← Fintype.sum_subtype_add_sum_subtype (fun i => postWidth i ≤ v)]
  have hz (i : CutWidthProjection.Outputs M r (d+h)) (hi : ¬postWidth i ≤ v) :
      postGood M w r d h v t ψ i = 0 := by rw [postGood,AppendInsert.project_at,if_neg hi]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={i : CutWidthProjection.Outputs M r (d+h) //
    ¬postWidth i ≤ v})),add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← row]
    exact distribute (fun j => ket (packed hc j))
      (fun j => encoder M r (d+h) t j i.val) (postGood M w r d h v t ψ i.val)
  · intro i _
    simp only [hz _ i.property,mul_zero,zero_smul,Finset.sum_const_zero]

theorem projected (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M)
    (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖child hc t t v ψ - ideal hc t ψ‖ =
      ‖RowRecursionChild.finish (by omega) t v ψ - RowRecursionTail.state (by omega) t ψ‖ := by
  rw [← child_eq,ideal,RowRecursionChild.finish,RowRecursionTail.state,
    lift_distance _ (packed_inj hc hs),lift_distance _ (RowRecursionTail.bits_inj hc hs)]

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
    (v : ℕ) (ψ : Words (Source M r d h w)) : ‖child hc t t v ψ‖ ≤ ‖ψ‖ := by
  have e := RowRecursionChild.finish_le hd hc hs ht v ψ
  rw [RowRecursionChild.finish,lift_norm _ (RowRecursionTail.bits_inj hc hs)] at e
  rw [← child_eq,lift_norm _ (packed_inj hc hs)]
  exact e

theorem enlarged_norm (hm : 1 ≤ M) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) : ‖enlarged hc t ψ‖ = ‖ψ‖ := by
  have e := RowRecursionTail.state_norm hc hs ht ψ
  rw [RowRecursionTail.state,lift_norm _ (RowRecursionTail.bits_inj hc hs)] at e
  have u := congrArg norm (send_full hm hc hs ht ψ)
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,front,LinearIsometry.norm_map,
    LinearIsometry.norm_map,ideal,lift_norm _ (packed_inj hc hs)] at u
  exact u.trans e

theorem maps_of_send {n m k : ℕ} {x : Space n} {z : Space m}
    {g : Circuit k} {a : n ≤ k} {b : m ≤ k}
    (e : run g (ReachPad a x) = ReachPad b z) (y : Space m) :
    Maps ⟨k,g⟩ x y ‖y-z‖ := by
  refine ⟨a,b,?_⟩
  change ‖run g (ReachPad a x) - ReachPad b y‖ ≤ ‖y-z‖
  rw [e,← map_sub,LinearIsometry.norm_map,norm_sub_rev]

theorem back (hm : 1 ≤ M) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    Maps (undo hm hs) (child hc t t v ψ)
      (front (NandCompiler.zeros (Stage.pairSize M)) (enlarged hc t ψ))
      ‖RowRecursionChild.finish (by omega) t v ψ - RowRecursionTail.state (by omega) t ψ‖ := by
  have e : Maps ⟨Stage.sepSize M r (d+h),Stage.separate hm hs⟩
      (front (NandCompiler.zeros (Stage.pairSize M)) (enlarged hc t ψ))
      (child hc t t v ψ) ‖child hc t t v ψ - ideal hc t ψ‖ :=
    maps_of_send (send_full hm hc hs ht ψ) (child hc t t v ψ)
  rw [← projected hc hs]
  exact e.reverse

theorem suffix_action (hm : 1 ≤ M) (hd : 0 < d) (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M)
    (ht : 1 < t) (he : 0 ≤ ε) (v : ℕ) (ψ : Words (Source M r d h w)) (a b : Body)
    (ha : PortAction a.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1 ≤ d+h by omega) 1)
      (InteractionLayerNext.Order.column (show 1 ≤ d+h by omega) t) ε)
    (hb : PortAction b.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ r+(d+h) by omega) t)
      (InteractionLayerNext.Order.column (show 1 ≤ r+(d+h) by omega) 1) ε)
    (hp : ‖RowRecursionChild.finish (by omega) t v ψ - RowRecursionTail.state (by omega) t ψ‖ ≤ δ*‖ψ‖) :
    Maps (suffix hm hs a b) (child hc 1 t v ψ) (enlarged hc 1 ψ) ((2*ε+δ)*‖ψ‖) := by
  have e : Maps (leave (Stage.header M) a) (child hc 1 t v ψ) (child hc t t v ψ) (ε*‖ψ‖) := by
    have q := (ha.reindex (res (M:=M) (r:=r) (c:=d+h) (v:=v))).carry he badge
    obtain ⟨i,j,q⟩ := q
    obtain ⟨h₁,h₂⟩ := q _ id (fun i => postGood M w r d h v t ψ i.val)
    rw [h₁] at h₂
    apply Maps.weaken _ (mul_le_mul_of_nonneg_left (child_norm hd hc hs ht v ψ) he)
    simp only [child,order_eq]
    exact ⟨i,j,h₂⟩
  have g := (back hm hc hs (zero_lt_one.trans ht) v ψ).weaken hp
  have f : Maps b (enlarged hc t ψ) (enlarged hc 1 ψ) (ε*‖ψ‖) := by
    rw [← enlarged_norm hm hc hs (zero_lt_one.trans ht) ψ]
    simp only [enlarged,order_eq]
    obtain ⟨i,j,p⟩ := hb
    exact ⟨i,j,(p _ id (fun x => ψ x)).2⟩
  have r := Erase.remove (Stage.pairSize M) (enlarged hc t ψ)
  exact (e.seq (g.seq (r.seq f))).weaken (by linarith)

end FourierSchur.RecursiveCompiler.Tail

end
end

-- Recursive Compiler Packet
section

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
    Link (chain c d) x z (δ+ε) := by
  obtain ⟨a,b,f⟩ := h
  obtain ⟨s,t,r⟩ := g
  refine ⟨a.trans (le_max_left ..),t.trans (le_max_right ..),?_⟩
  intro i
  have h : Maps c (x i) (y i) δ := ⟨a,b,f i⟩
  obtain ⟨_,_,p⟩ := h.seq (d:=d) (z:=z i) (δ:=ε) ⟨s,t,r i⟩
  exact p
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
    PortAction c.2 x y δ := by
  have hi {I : Type} [Fintype I] (f : I → X) (a : I → ℂ) :
      ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖ := by
    rw [← group f a x, ← group f a y]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hx _).trans (hy _).symm)
  obtain ⟨hn,hm,he⟩ := h
  refine ⟨hn,hm,?_⟩
  intro I _ f a
  refine ⟨hi f a,RectShift.scale hn hm c.2 (hi f a) ?_⟩
  intro z hz
  let b := fun j => ∑ i, if j = f i then z * a i else 0
  have hg {k : ℕ} (v : X → Space k) : ∑ j, b j • v j = z • ∑ i, a i • v (f i) := by
    simp only [b,group,Finset.smul_sum,smul_smul]
  have hb : ∑ i, ‖b i‖^2 = 1 := by rw [← hx,hg,hz,one_pow]
  rw [← hg,← hg]
  exact he ⟨b,hb⟩

end

open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

def call (n d : ℕ) (F : Box) : Box := leave (u n) (leave (t n d) F)
def fj (n d : ℕ) (C F : Box) := chain C (call n d F)

theorem joint (hη : 0≤η) (hw : W n ≤ F.1) (hf : PacketBoth hw F.2 g η) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) η := by
  obtain ⟨N,c⟩ := F
  change W n ≤ N at hw
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hw
  have h : ∀ x y, (GateBounds.narrow Main.data n v).valid x y → ‖x‖ = 1 →
      ‖run c (clean (W n) b x) - clean (W n) b y‖ ≤ η := by
    intro x y hx hy
    have e := (hf.2 (fun i => Tableaux.width i.2.1 ≤ v) x y hx hy).1
    change ‖run c (ReachPad (Nat.le_add_right (W n) b) x) -
      ReachPad (Nat.le_add_right (W n) b) y‖ ≤ η at e
    rw [ReachPad_add] at e
    exact e
  have ht := Nat.add_le_add_left hw (t n d)
  have hu := Nat.add_le_add_left ht (u n)
  change Link ⟨_,carry (u n) (carry (t n d) c)⟩ _ _ η
  refine ⟨hu,hu,fun a => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) hη).mp
  have hi : Function.Injective (fun k : Fin (n+1) => BitCircuit.code k) :=
    BitCircuit.Encoding.inj
  have hj (k : Fin (n+1)) : Function.Injective (fun μ => BitCircuit.code (contents n d k μ)) :=
    BitCircuit.Encoding.inj.comp (contents_injective k)
  unfold keep
  rw [difference ht _ hi]
  calc
    _ ≤ ∑ k, η^2 * (∑ x, ‖(input a).val k x‖^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [difference hw _ (hj k),← SchurCode.load_norm_sq (SchurCode.code k.val d).input,
        ← norm_sq k ((input a).val k),Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [ReachPad_add,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (scaled c h _ _ (valid k (amplitudes a.val k) (support a.val k) μ)) 2
    _ = η^2 := by rw [← Finset.mul_sum,(input a).property,mul_one]

theorem execute (hη : 0≤η) (hw : W n ≤ F.1) (hf : PacketBoth hw F.2 g η) (d : ℕ) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) η := by
  have h := joint (d:=d) (v:=v) hη hw hf
  have he : (fun a : RectFJ.UnitVec n d v => ∑ i, a.val i • RectRegisters.dst i) =
      (fun a => onLabels (contents n d) (input a)) :=
    funext fun a => (target_amplitudes a).symm
  rw [he]
  simp only [keep,store,src,dst,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  exact h

def Wiring (C : Box) (n d v : ℕ) (hd : 2≤d) (δ : ℝ) :=
  Link C (fun a : RectFJ.UnitVec n d v => ∑ i, a.val i • RectRegisters.src hd i)
    (fun a => onImages (contents n d) (input a)) δ

theorem fj_action (hd : 2≤d) (hη : 0≤η) (hw : W n ≤ F.1)
    (hf : PacketBoth hw F.2 g η) (hc : Wiring C n d v hd δ) :
    PortAction (fj n d C F).2 (RectRegisters.src (N:=n) (v:=v) hd) RectRegisters.dst (δ+η) :=
  normalized (RectFJ.norm_src hd) RectFJ.norm_dst
    (Link.seq hc (execute (v:=v) hη hw hf d))

end FourierSchur.RecursiveCompiler.Direct.Explicit

end
end

-- Recursive Compiler Pass
section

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
      ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ := by
  refine ⟨Stage.sepIn M r d,Stage.sepOut M r d,?_⟩
  change ‖run (Stage.separate hm hn) (ReachPad (Stage.sepIn M r d) (entry hd t ψ)) -
    ReachPad (Stage.sepOut M r d) (full hd t t v ψ)‖ ≤ _
  rw [split_run hm hd hn ht,full_eq hm hd,← map_sub,LinearIsometry.norm_map,
    RowRecursion.lift_distance _ (middle_inj hd hn)]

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
      (narrow hd 1 t v ψ) (ε*‖ψ‖+0) := by
  have a : Maps (leave (Stage.pairSize M) c) (entry hd 1 ψ) (entry hd t ψ) (ε*‖ψ‖) := by
    rw [← entry_norm hm hd hn zero_lt_one ψ,entry_order,entry_order]
    exact leave_action (c:=c) hc he (fun x => ψ x) (restrict r d h)
      (fun x => recordBits (key (r+d) x))
  have b := (separate_error hm hd hn ht v ψ).weaken hp
  have g : Maps (leave (Stage.header M) f) (full hd t t v ψ) (full hd 1 t v ψ) (ε*‖ψ‖) := by
    apply Maps.weaken _ (mul_le_mul_of_nonneg_left (full_norm hm hd hn ht v ψ) he)
    simp only [full,order_eq]
    exact leave_action (c:=f) hf he
      (fun i : Live M r d v => preGood M w r d h v t ψ i.val) res tags
  have j : Maps (cutter hm d (d*v)) (full hd 1 t v ψ) (narrow hd 1 t v ψ) 0 := by
    refine ⟨guardLeft M (d*v) d,guardRight M (d*v) d,?_⟩
    change ‖run (Cut.gates (Stage.tagPos hm) M (d*v) d)
      (ReachPad (guardLeft M (d*v) d) (full hd 1 t v ψ)) -
      ReachPad (guardRight M (d*v) d) (narrow hd 1 t v ψ)‖ ≤ 0
    exact le_of_eq (norm_eq_zero.mpr (sub_eq_zero.mpr (cut_all hm hd 1 t v ψ)))
  exact ⟨a,b,g.seq j⟩

theorem pass_limit (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t)
    (he : 0 ≤ ε) (v : ℕ) (ψ : Words (Source M r d h w)) (c f : Cell)
    (hc : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1 ≤ r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1 ≤ r+d by omega) t) ε)
    (hf : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1 ≤ d by omega) t)
      (InteractionLayerNext.Order.column (show 1 ≤ d by omega) 1) ε)
    (hp : ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ δ*‖ψ‖) :
    Maps (pass hm hn (d*v) c f) (entry hd 1 ψ) (narrow hd 1 t v ψ) ((2*ε+δ)*‖ψ‖) := by
  obtain ⟨a,b,g⟩ := pieces hm hd hn ht he v ψ c f hc hf hp
  exact (a.seq (b.seq g)).weaken (by linarith)

theorem pass_bill (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M) (c f : Cell) :
    let z := pass hm hn N c f
    z.2.length+6*z.1 ≤ AppendRoute.fee M+(c.2.length+6*c.1)+(f.2.length+6*f.1) := by
  have a := (Stage.complete_price hm hn hv).2
  obtain ⟨b,e⟩ := control_size hm hn hv
  have w := Stage.sepIn M r d
  have s := Stage.sepOut M r d
  unfold Stage.entrance Load.compact at w
  unfold Guard.size Stage.body RowRecursionPrint.Heads.span at s
  have h : AppendRoute.fee M = 15000000*RowRecursionPrint.Stage.allowance M :=
    Nat.mul_assoc _ _ _
  simp only [pass,InteractionLayerNext.chain_length,leave_length]
  simp only [InteractionLayerNext.chain_width,h]
  dsimp only [leave,separator,cutter]
  omega

def binaryPass (T : ℕ → Cell) (z : ℕ) : Cell :=
  let a := fields z
  let m := expand a.1 a.2.1 a.2.2
  pass (show 1 ≤ m from le_max_left _ _) (room a.1 a.2.1 a.2.2) (cap z)
    (InteractionLayerNext.Rows.execute T 0 z) (InteractionLayerNext.Rows.execute T 1 z)

theorem binaryPass_printed {T : ℕ → Cell} (hT : Printed T) : Printed (binaryPass T) := by
  let m := fun z => expand (fields z).1 (fields z).2.1 (fields z).2.2
  have r := fields_fast.snd.fst
  have d := fields_fast.snd.snd
  have h : Fast m := SmallUniform.max_fast (fast_const 1)
    (SmallUniform.max_fast fields_fast.fst (nplus r d))
  have hm : ∀ z, 1 ≤ m z := fun _ => le_max_left _ _
  have hd := Stage.header_fast h
  have hc : Printed (fun z => cutter (hm z) (fields z).2.2 (cap z)) := by
    have u := Cut.print hd h cap_fast d (fun z => Stage.tagPos (hm z))
    exact ⟨nplus (Cut.room_fast hd h cap_fast d) (fast_const 3),u,TMAdjoint.uniform_dagger u⟩
  have a := leave_printed (Stage.pairSize_fast h) (InteractionLayerNext.Rows.execute_printed hT 0)
  have b := leave_printed hd (InteractionLayerNext.Rows.execute_printed hT 1)
  have e := RowExtension.Integrated.binary h r d hm
    (fun z => room (fields z).1 (fields z).2.1 (fields z).2.2)
  exact chain_printed a (chain_printed e (chain_printed b hc))

def terminalPass (T : ℕ → Cell) (z : ℕ) : Cell :=
  InteractionLayerNext.Rows.directed (binaryPass T (request z)) true

theorem terminalPass_printed {T : ℕ → Cell} (hT : Printed T) : Printed (terminalPass T) := by
  have h := binaryPass_printed hT
  have u := SmallUniform.uniform_reindex h.2.2 request_fast
  exact ⟨h.1.comp request_fast,u,TMAdjoint.uniform_dagger u⟩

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
    fixedPass M r d N c f = pass hm (by omega : r+d ≤ 2*M) N c f := by
  have g {a : ℕ} (ha : 1 ≤ a) (hb : r+d ≤ 2*a) (e : a=M) :
      pass ha hb N c f = pass hm (by omega : r+d ≤ 2*M) N c f := by subst a; rfl
  have h : RowExtension.Integrated.expand M r d = M := by
    unfold RowExtension.Integrated.expand
    omega
  exact g (le_max_left _ _) (RowExtension.Integrated.room M r d) h

theorem pack_pass (x : Input L M u s w) (T : ℕ → Cell) (K : ℕ) :
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
    let z := pack K L M u s w
    binaryPass T z = pass hm (by omega : retained L u+2*delta L u ≤ 2*M)
      (boundary L M u w) (execute T 0 z) (execute T 1 z) := by
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
  let z := pack K L M u s w
  have e : RowExtension.Integrated.fields z = (M,retained L u,2*delta L u) := by
    simp only [z,RowExtension.Integrated.fields,pack,Nat.unpair_pair]
  have f : cap z = boundary L M u w := by simp only [z,cap,pack,Nat.unpair_pair]
  have h : fixedPass (RowExtension.Integrated.fields z).1
      (RowExtension.Integrated.fields z).2.1 (RowExtension.Integrated.fields z).2.2
      (cap z) (execute T 0 z) (execute T 1 z) =
      fixedPass M (retained L u) (2*delta L u) (boundary L M u w)
        (execute T 0 z) (execute T 1 z) := by rw [e,f]
  exact h.trans (fixedPass_eq hm hn _ _)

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
    Maps c (entry hd 1 ψ) (narrow hd 1 t (width M u w) ψ) ((2*ε+Real.exp (-A*L))*‖ψ‖) := by
  obtain ⟨_,hΔ,hu,hcut,_,_,_,_,_⟩ := RowRecursionPrice.cut_ok x
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) x.scale)
  have ha := x.site
  have hp := x.upper
  have hd : 2 ≤ 2*delta L u := by omega
  have hn : retained L u+2*delta L u ≤ 2*M := by omega
  have hs : retained L u+(2*delta L u+(s-u)) ≤ 2*M := by omega
  have ht := zero_lt_one.trans (parameter_gt hl hΔ)
  have h := error (r:=retained L u) hl hM hA hΔ (by omega) hs ψ
  dsimp only at h
  rw [show CutWidth.cutoff M (retained L u+2*delta L u) w = width M u w by rw [hcut]; rfl] at h
  dsimp only
  rw [pack_pass x T K]
  exact ⟨pass_bill hm hn (RowRecursionPrice.boundary_ok x).2.2 _ _,
    pass_limit hm hd hn ht he (width M u w) ψ _ _ htwo.1 htwo.2 h⟩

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
    Maps c (narrow hd 1 t (width M u w) ψ) (entry hd 1 ψ) ((2*ε+Real.exp (-A*L))*‖ψ‖) := by
  obtain ⟨hc,hp⟩ := two_calls (RowHalvingScale.extension x) T (L^2)
    (RowHalvingScale.terminal_scale x hM).1 hA he htwo ψ
  dsimp only [terminalPass]
  rw [request_eq]
  exact ⟨by simpa only [directed,if_true,dagger_cost] using hc,hp.reverse⟩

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
theorem address (e : fits M d K) : Resize.size (Stage.header M) M d ≤ K+3 :=
  (Guard.strict e).le.trans (Nat.le_add_right K 3)
def trigger (e : fits M d K) (N : ℕ) : Circuit (K+3) :=
  Guard.prepare N e ++ finish K

theorem trigger_price (e : fits M d K) (N : ℕ) :
    (trigger e N).length ≤ 12*RowRecursionPrint.count (bits M)+3 := by
  have h : (finish K).length ≤ 1 := BinaryQFT.switch_cost _ _
  have a := Guard.test_fee M (Stage.header M) (Cut.letters M d) N
  simp only [trigger,Guard.prepare,List.length_append,route_length,widen_length]
  omega

theorem trigger_action (e : fits M d K) (N : ℕ) (hd : 2 ≤ d) (i : Upper M r d) :
    run (trigger e N) (ReachPad (address e) (ket (middle hd i))) =
      slot (flat (K+2) 1) (fun _ => overflow N (lengthField i) (lengthField i))
        (ReachPad ((Guard.strict e).le.trans (Nat.le_add_right _ 2)) (ket (middle hd i))) := by
  rw [same,trigger,run_append]
  have h := Guard.prepare_run N e (label (RowRecursion.clocks i)) (lengthField i) (lengthField i)
    (Resize.payload hd M i.2.2.2.1) (Resize.payload hd M i.2.2.2.2)
  exact (congrArg (run (finish K)) h).trans ((finish_run _ _).trans
    (congrArg (slot (flat (K+2) 1) (fun _ => overflow N (lengthField i) (lengthField i)))
      (ReachPad_comp _ _ _)))

theorem active (e : fits M d K) (hm : 1 ≤ M) (hd : 2 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (trigger e (d*v)) (ReachPad (address e) (full hd t t v ψ)) =
      ReachPad (address e) (full hd t t v ψ) := by
  rw [full_eq hm hd]
  have ha : Guard.size M (Stage.header M) (Stage.body M d) ≤ K+3 := address e
  change run (trigger e (d*v)) (ReachPad ha (liftWords (middle hd) (projected t v ψ))) =
    ReachPad ha (liftWords (middle hd) (projected t v ψ))
  simp only [liftWords,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : projected t v ψ i = 0
  · rw [h,zero_smul,zero_smul]
  · have hp := RowRecursion.good_pass (v:=v) (t:=t) ψ i h
    have z : overflow (d*v) (lengthField i) (lengthField i) = false :=
      (RowRecursion.pass_spec ..).mpr ⟨hp,hp⟩
    have q (u : Space (K+2)) :
        slot (flat (K+2) 1) (fun _ => false) u = ReachPad (Nat.le_add_right _ 1) u := by
      rw [← RowRecursion.empty_last,branches,map_zero,add_zero]
    have a := trigger_action e (d*v) hd i
    rw [z,q,ReachPad_comp] at a
    exact congrArg (fun u => projected t v ψ i • u) a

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
        ‖run c (ReachPad (Guard.strict e).le (full hd t t v ψ)) - ReachPad hy y‖ := by
  obtain ⟨D,hD,use⟩ := zero_control (widen (Nat.le_add_right K 2) c)
  rw [widen_length] at hD
  refine ⟨D,by rw [List.length_append]; exact Nat.add_le_add (trigger_price e _) hD,use,?_,?_⟩
  · intro b
    have h : run D (branches 0 b) = branches 0 b := by rw [use,map_zero]
    apply (run D).injective
    rw [run_dagger,LinearIsometryEquiv.apply_symm_apply,h]
  · intro ψ y hy
    rw [run_append,active e hm hd]
    erw [← ReachPad_comp (Guard.strict e).le (Nat.le_add_right K 3) (full hd t t v ψ),
      ← ReachPad_comp hy (Nat.le_add_right K 3) y]
    have q (z : Space K) :
        ReachPad (Nat.le_add_right K 3) z = branches (ReachPad (Nat.le_add_right _ 2) z) 0 :=
      ((ReachPad_comp (Nat.le_add_right K 2) (Nat.le_add_right _ 1) z).symm.trans
        (RowRecursion.empty_last _).symm)
    rw [q,q,use,RowRecursionBoundary.branch_error,widen_run,← map_sub,LinearIsometry.norm_map]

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

theorem recover_printed {T : ℕ → Cell} (hT : Printed T) : Printed (recover T) := by
  have f := RowExtension.Integrated.fields_fast.comp request_fast
  exact chain_printed (terminalPass_printed hT) (Erase.binary (Stage.pairSize_fast f.fst)
    (pairBits_fast f.fst (SmallUniform.nplus f.snd.fst f.snd.snd)))

theorem recover_eq (T : ℕ → Cell) (L M u w a i : ℕ) :
    recover T (job L M u w a i) =
      chain (terminalPass T (job L M u w a i))
        (Erase.gate (Stage.pairSize M) (pairBits M (retained L u+2*delta L u))) := by
  simp only [recover,request_eq,RowExtension.Integrated.fields,InteractionLayerNext.Rows.pack,Nat.unpair_pair]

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
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (2*ε+Real.exp (-A*L)) := by
  intro hd t z c ψ
  have hm := (RowRecursionPrice.scale (RowHalvingScale.extension x)).2.2.2
  have h := (RowHalvingScale.cut x).1
  have hn : retained L u+2*delta L u ≤ 2*M := h.trans_le (x.site.trans (by omega))
  obtain ⟨hf,hp⟩ := inverse_two_calls x T hM hA he htwo a i ψ
  have hψ : ‖ψ‖ = 1 := weak_norm hm hd hn _ y
  rw [hψ,mul_one] at hp
  unfold ψ at hp
  rw [weak_entry hd] at hp
  unfold c
  rw [recover_eq]
  constructor
  · have hfee := Erase.fee (Stage.pairSize M) (pairBits M (retained L u+2*delta L u))
    rw [h] at hfee
    rw [chain_length,InteractionLayerNext.chain_width,h]
    unfold z
    omega
  · have hq := hp.seq (Erase.remove _ _)
    rwa [add_zero] at hq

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
    FirstTwo T x K ε := by
  have e : Real.exp (-Real.pi*(-(((L^2:ℕ):ℝ)/delta L u))) = AppendInsert.parameter L (delta L u) := by
    rw [Nat.cast_pow]
    exact RowRecursionPrice.parameter_eq L u
  rw [e] at a b
  have hu := (RowRecursionPrice.dimensions x).1
  have hd := (RowRecursionPrice.cut_ok x).2.1
  have a' (n : ℕ) (hn : n = u) (h : 1 ≤ n) : PortAction
      (T (InteractionLayerNext.request K M u w (s+w) (L^2) (delta L u))).2
      (InteractionLayerNext.Order.column (M:=M) (w:=w) h 1)
      (InteractionLayerNext.Order.column h (AppendInsert.parameter L (delta L u))) ε := by
    subst n
    exact a h
  have e₀ : execute T 0 (pack K L M u s w) =
      T (InteractionLayerNext.request K M u w (s+w) (L^2) (delta L u)) := by
    rw [execute, InteractionLayerNext.Rows.index_eq]
    rfl
  have e₁ : execute T 1 (pack K L M u s w) = InteractionLayerNext.Rows.directed
      (T (InteractionLayerNext.request K M (2*delta L u) (width M u w) (s+w) (L^2) (delta L u))) true := by
    rw [execute, InteractionLayerNext.Rows.index_eq]
    rfl
  unfold FirstTwo
  dsimp only
  rw [e₀,e₁]
  have rev := (b (by omega)).symm
  exact ⟨a' _ hu (by omega),rev⟩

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
          (entry hd 1 ψ) (narrow hd 1 t v ψ) ((2*ε+δ)*‖ψ‖) := by
  intro u
  have e : fits M d u.1 := by
    have h := le_max_left (Guard.work M (Stage.header M) (Cut.letters M d))
      (Resize.bank (Stage.header M) M (d*v) d)
    exact (h.trans (Nat.le_add_right _ 3)).trans (le_max_right _ _)
  obtain ⟨D,hD,hold,back,live⟩ := guard (n:=Resize.size (Stage.header M) (d*v) d)
    (r:=r) (w:=w) (h:=h) e hm hd t v u.2
  refine ⟨e,D,hD,hold,back,?_⟩
  intro ψ
  obtain ⟨a,b,g⟩ := pieces hm hd hn ht he v ψ c f hc hf (hp ψ)
  obtain ⟨_,hy,runBody⟩ := g
  have last : Maps ⟨u.1+3,trigger e (d*v) ++ D⟩ (full hd t t v ψ)
      (narrow hd 1 t v ψ) (ε*‖ψ‖+0) :=
    ⟨address e,hy.trans (Nat.le_add_right _ 3),(live ψ _ hy).trans_le runBody⟩
  exact (a.seq (b.seq last)).weaken (by linarith)

end FourierSchur.RecursiveCompiler.Strict

end
end
