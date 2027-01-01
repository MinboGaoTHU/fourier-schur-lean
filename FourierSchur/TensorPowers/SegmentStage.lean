import FourierSchur.Uniformity.PositiveVariableMiddleFigureOrder
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Uniformity.PositiveFixedValidity
import FourierSchur.CircuitAssembly.StablePrint
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.Uniformity.RefinementMap
import FourierSchur.Uniformity.RefineSlotCircuit
import FourierSchur.Uniformity.PositiveMatchSortCost

-- Main Tensor Segment Stage
section

/-! Prefix trajectories preserving exact mass and the Hamiltonian promise at every cut. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

def prefixOp (o k : ℕ) (A : TensorCall.Mat a) : Table k a :=
  fun i => if i.val < o then A else 1

theorem move (o s : ℕ) (A : TensorCall.Mat a) (v : Word k a → ℂ) :
    act (piece o s k A) (act (prefixOp o k A) v) = act (prefixOp (o+s) k A) v := by
  rw [act,act,mulVec_mulVec,← multiply]
  congr 2
  funext i
  simp only [piece,prefixOp,active]
  by_cases hi : i.val < o
  · simp [hi,not_le.mpr hi,show i.val < o+s by omega]
  · simp [hi,le_of_not_gt hi]

def stageValue (o : ℕ) (x : Input l a p d) (H : Block a p) (k : Fin (l+1)) :=
  act (prefixOp o k.val (target d H)) (x.val H k)

theorem empty (o : ℕ) (x : Input l a p d) (H : Block a p) (h : x.val H = 0) :
    stageValue o x H = 0 := by
  funext k
  simp [stageValue,act,h]

def stage (o : ℕ) (x : Input l a p d) : Input l a p d := by
  refine ⟨stageValue o x,?_,fun H h => x.property.2 H (mt (empty o x H) h)⟩
  refine Eq.trans ?_ x.property.1
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hv : x.val H = 0
  · rw [empty o x H hv,hv]
  refine Finset.sum_congr rfl fun k _ => mass _ ?_ _
  intro i
  unfold prefixOp
  split
  · exact DigitalPulse.hamiltonian_unitary (x.property.2 H hv).1
  · exact one_mem _

theorem stage_start (x : Input l a p d) : stage 0 x = x := by
  apply Subtype.ext
  funext H k
  change act (prefixOp 0 k.val (target d H)) _ = _
  have he : prefixOp 0 k.val (target d H) = fun _ => 1 := funext fun i => if_neg (Nat.not_lt_zero _)
  rw [he,act,identity,one_mulVec]

theorem stage_last (ha : 2 ≤ a) (x : Input l a p d) :
    exactInput ha (stage l x) = exactOutput ha x := by
  apply congrArg (TensorCall.physical ha BitCircuit.code)
  funext H k
  change act (prefixOp l k.val (target d H)) _ = _
  have he : prefixOp l k.val (target d H) = fun _ => target d H := by
    funext i
    exact if_pos (show i.val < l by omega)
  rw [he]
  rfl

theorem advance (o s : ℕ) (x : Input l a p d) (H : Block a p) (k : Fin (l+1)) :
    act (piece o s k.val (target d H)) ((stage o x).val H k) = (stage (o+s) x).val H k :=
  move o s _ _

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Occupancies
section

/-! The matrix promise for the middle circuit is imposed only on the occupied Hamiltonian labels. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open FourierSchur.Uniform (params)
open SchurSlice (W)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H L Q P : ℕ → ℕ}

abbrev countSpan (l a : ℕ) := pvTagWidth l + a*a*LinearOccupationSort.bits (a*a)

variable [NeZero l] {S : Circuit N}

def shearAction (l p d : ℕ) [NeZero l] (ha : 2 ≤ a) (S : Circuit N) (ε : ℝ) : Prop :=
  ∃ hs : result a p + countSpan l a ≤ N, ∀ w : Sample l a p d,
    ‖run S (ReachPad hs (controlled matrix (counts ha ∘ w.src) w.weight)) -
      ReachPad hs (controlled matrix (counts ha ∘ w.dst) w.weight)‖ ≤ ε

def countAction (l : ℕ) [NeZero l] (ha : 2 ≤ a) (D : Circuit n) (η : ℝ) : Prop :=
  ∃ (hd : pvEncodedWidth l a ≤ n) (hc : countSpan l a ≤ n),
    ∀ v : VariableInput l a, ‖run D (ReachPad hd (pvEncoded ha v)) -
      ReachPad hc (counts ha v)‖ ≤ η

theorem occupation {D : Circuit n} {ha : 2 ≤ a} (hη : 0 ≤ η)
    (hd : countAction l ha D η) (hs : shearAction l p d ha S ε)
    {E : Circuit m} {hi : pvSourceSpan l a ≤ m} {ho : pvEncodedWidth l a ≤ m}
    (hδ : 0 ≤ δ)
    (he : ∀ v, ‖run E (ReachPad hi (pvSource ha v)) - ReachPad ho (pvEncoded ha v)‖ ≤ δ) :
    acts l p d ha (assemble a p E D S) (2*δ+(2*η+ε)) := by
  obtain ⟨_,_,hp⟩ := hd
  obtain ⟨_,hm⟩ := hs
  exact joint ha (counts ha) hδ hη he hp hm

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Erase
section

/-! # The inverse of the printed coset embedding on every symmetric row -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

theorem msErase_unit (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ψ : Row n d) (hψ : ‖ψ‖=1) :
    ‖run (dagger (cosetFront n d q)) (ReachPad (cosetFrontOut n d q) (msMiddle ψ)) -
      ReachPad ((msWord_fit n d).trans (cosetFrontIn n d q)) (msFinish ψ)‖ ≤ 1/(q:ℝ) := by
  rw [← msMiddle_eq ψ hψ,← ReachPad_comp (msWord_fit n d) (cosetFrontIn n d q),msFinish_eq ψ hψ]
  exact cosetFront_reverse hn hd hq _

theorem msErase (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (dagger (cosetFront n d q)) (ReachPad (cosetFrontOut n d q) (msMiddle ψ)) -
      ReachPad ((msWord_fit n d).trans (cosetFrontIn n d q)) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by
  by_cases hz : ‖ψ‖=0
  · have he := norm_eq_zero.mp hz
    subst ψ
    simp [msMiddle,msFinish]
  let z : ℂ := (‖ψ‖:ℂ)⁻¹
  have h : ‖z‖ = ‖ψ‖⁻¹ := by simp [z]
  have hx : ‖z • ψ‖ = 1 := by rw [norm_smul,h,inv_mul_cancel₀ hz]
  have he := msErase_unit hn hd hq _ hx
  rw [msMiddle_scale,msFinish_scale,map_smul,map_smul,map_smul,
    ← smul_sub,norm_smul,h] at he
  rw [mul_comm (1/(q:ℝ))]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp he

def msZero (n : ℕ) : Contents n 2 := ⟨fun _ => 0,monotone_const⟩
def msPoint (n : ℕ) : Row n 2 := EuclideanSpace.single (msZero n) 1

theorem msPoint_norm (n : ℕ) : ‖msPoint n‖ = 1 := by
  rw [msPoint,EuclideanSpace.norm_single,norm_one]

theorem msZero_unique (x : Word n 2) (h : Coset.sort x = msZero n) : x = (msZero n).val := by
  funext i
  obtain ⟨j,rfl⟩ := (Tuple.sort x).surjective i
  exact congrFun (congrArg Subtype.val h) j

theorem msZero_amp (n : ℕ) : amp (Coset.Orbit (msZero n))=1 := by
  have he : Fintype.card (Coset.Orbit (msZero n))=1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨(msZero n).val,Coset.sort_id _⟩,?_⟩
    intro x
    exact Subtype.ext (msZero_unique x.val x.property)
  simp [Coset.amp,he]

theorem msZero_bits (n : ℕ) : msRaw (msZero n).val = zeros (digitLength n 2) := by
  funext i
  obtain ⟨⟨u,b⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (bits 2) ≃ Fin (n*bits 2)).surjective i
  change SchurCode.pack (fun j => code ((msZero n).val j)) (finProdFinEquiv (u,b)) = false
  rw [SchurCode.pack_bit,LabelConversion.code_fin]
  simp [msZero,SchurCode.binary]

theorem msPoint_input (n : ℕ) :
    msFinish (msPoint n) = ket (zeros (digitLength n 2)) := by
  rw [msFinish,Finset.sum_eq_single_of_mem (msZero n).val (Finset.mem_univ _)]
  · rw [Coset.symmetric_apply,Coset.sort_id,msZero_amp,msPoint,EuclideanSpace.single_apply,
      if_pos rfl,one_mul,one_smul,msZero_bits]
  · intro x _ hx
    have he : Coset.sort x ≠ msZero n := fun h => hx (msZero_unique x h)
    rw [Coset.symmetric_apply,msPoint,EuclideanSpace.single_apply,if_neg he,mul_zero,zero_smul]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass
section

/-! # All positive capacities in the physical Schur bypass -/
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

variable [NeZero n]

def pvBypassAt (n : ℕ) [NeZero n] (hd : 2≤d) (q : ℕ) (C : Circuit N) :=
  ∃ (hi : pvSourceSpan n d ≤ N) (ho : pvEncodedWidth n d ≤ N), ∀ x : VariableInput n d,
    ‖run C (ReachPad hi (pvSource hd x)) - ReachPad ho (pvEncoded hd x)‖ ≤ 2*(1/(q:ℝ)) ∧
    ‖run (dagger C) (ReachPad ho (pvEncoded hd x)) - ReachPad hi (pvSource hd x)‖ ≤ 2*(1/(q:ℝ))

theorem pvBypassAt_select (hd : 2≤d) (q : ℕ) (t : Bool) (A : Circuit k) (D : Circuit m)
    (hA : t=true → pvBypassAt n hd q A) (hD : t=false → pvBypassAt n hd q D) :
    pvBypassAt n hd q (pvSelect t A D) := by
  cases t
  · exact hD rfl
  · exact hA rfl

theorem pvBypassAt_tiny (hd : 2≤d) (q : ℕ) (ht : n<2) :
    pvBypassAt n hd q (pvTinyEncoder (le_max_left 2 d)) := by
  have hn : n=1 := by have := NeZero.pos n;omega
  subst n
  have h : ∀ v (hv : 2≤v), v=d → pvBypassAt 1 hd q (pvTinyEncoder hv) := by
    rintro v hv rfl
    refine ⟨pvTinyEncoderIn _,pvTinyEncoderOut _,fun x => ?_⟩
    rw [pvTinyEncoder_run,pvTinyEncoder_reverse,sub_self,sub_self,norm_zero]
    constructor <;> positivity
  exact h _ _ (max_eq_right hd)

theorem pvBypassAt_of {hn : 2≤n} {hd : 2≤d} {C : Circuit N}
    (h : pvEncodingAction hn hd (2*(1/(q:ℝ))) C) : pvBypassAt n hd q C := h

theorem pvBypassAt_run (hd : 2≤d) (hq : 10≤q) (hu : pvOracle U) :
    pvBypassAt n hd q (pvBypass U (n,d,q)) := by
  refine pvBypassAt_select hd q (pvIsTiny (n,d,q)) (pvTinyEncoder (le_max_left 2 d))
    (pvEncoderProgram U (n,d,q)) ?_ ?_
  · exact fun ht => pvBypassAt_tiny hd q (of_decide_eq_true ht)
  · intro ht
    have hn : 2≤n := Nat.le_of_not_gt (of_decide_eq_false ht)
    have hc := pvEncoderProgram_action hn hd hq hu (le_rfl : 1/(q:ℝ)≤_)
    exact pvBypassAt_of hc

theorem pvBypass_action (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) (hu : pvOracle U)
    (x : VariableInput n d) :
    ‖run (pvBypass U (n,d,q)) (ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)‖ ≤ 2*(1/(q:ℝ)) ∧
    ‖run (dagger (pvBypass U (n,d,q))) (ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)‖ ≤ 2*(1/(q:ℝ)) := by
  obtain ⟨_,_,h⟩ := pvBypassAt_run (n:=n) hd hq hu
  exact h x

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Slice
section

/-! # Clipped length of a contiguous slice and its uniform binary circuit -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

theorem pvSlicePos {s : ℕ} (hs : 0<s) : 0<digits s :=
  Nat.clog_pos (by decide) (by omega : 1<s+1)

theorem pvSliceLe {s o : ℕ} (h : o+s≤m) : digits s ≤ digits m :=
  Nat.clog_mono_right 2 (Nat.succ_le_succ (by omega : s≤m))

def pvSlice (m o s : ℕ) (hs : 0<s) (h : o+s≤m) : BinaryMap (digits m) (digits s) :=
  positiveChoose (pvSliceLess (digits m) o)
    (positiveConst _ (pvSlicePos hs) 0)
    (positiveChoose (pvSliceLess (digits m) (o+s))
      (pvSliceDiff (digits m) o (pvSlicePos hs) (pvSliceLe h))
      (positiveConst _ (pvSlicePos hs) s))

theorem pvSlice_fin {s : ℕ} (k : Fin (s+1)) :
    code (BitVec.ofNat (digits s) k.val) = code k := by
  funext i
  rw [LabelRankBits.code_fin]
  change (BitVec.ofNat (digits s) k.val).getLsbD i.val = _
  rw [← BitVec.testBit_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (pvSliceNat k)]

theorem pvSlice_run (m o s : ℕ) (hs : 0<s) (h : o+s≤m) (k : Fin (m+1)) :
    ComputesBits (pvSlice m o s hs h) (code k)
      (code (⟨min (k.val-o) s,by omega⟩ : Fin (s+1))) := by
  have hv := positiveChoose_run (pvSliceLess_run k (by omega : o≤m))
    (positiveConst_run (code k) (pvSlicePos hs) 0)
    (positiveChoose_run (pvSliceLess_run k h)
      (pvSliceDiff_raw (pvSlicePos hs) (pvSliceLe h) k o)
      (positiveConst_run (code k) (pvSlicePos hs) s))
  have hh : ∀ y, ComputesBits (pvSlice m o s hs h) (code k) y →
      y = code (⟨min (k.val-o) s,by omega⟩ : Fin (s+1)) →
      ComputesBits (pvSlice m o s hs h) (code k)
        (code (⟨min (k.val-o) s,by omega⟩ : Fin (s+1))) := by
    rintro y he rfl
    exact he
  refine hh _ hv ?_
  simp only [decide_eq_true_eq]
  split_ifs with h₁ h₂
  · have hh : min (k.val-o) s=0 := by omega
    exact (pvSlice_fin (⟨0,by omega⟩ : Fin (s+1))).trans
      (by apply congrArg BitCircuit.code; exact Fin.ext hh.symm)
  · have hh : min (k.val-o) s=k.val-o := by omega
    exact (pvSliceValue_eq (s:=s) k (by omega : o≤m) (by omega) (by omega)).trans
      (by apply congrArg BitCircuit.code; exact Fin.ext hh.symm)
  · have hh : min (k.val-o) s=s := by omega
    exact (pvSlice_fin (⟨s,by omega⟩ : Fin (s+1))).trans
      (by apply congrArg BitCircuit.code; exact Fin.ext hh.symm)

theorem pvSlice_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hs : ∀ i, 0<h i) (he : ∀ i, g i+h i≤f i) :
    BinaryPrinted (fun i => pvSlice (f i) (g i) (h i) (hs i) (he i)) := by
  have hw := index_fast.comp (nplus hf (fast_const 1))
  have ht := index_fast.comp (nplus hh (fast_const 1))
  have hp := fun i => pvSlicePos (hs i)
  exact positiveChoose_print hw ht (pvSliceLess_print hw hg)
    (positiveConst_print hw hp (fast_const 0))
    (positiveChoose_print hw ht (pvSliceLess_print hw (nplus hg hh))
      (pvSliceDiff_print hw hg hp (fun i => pvSliceLe (he i))) (positiveConst_print hw hp hh))

theorem pvSlice_count (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hs : ∀ i, 0<h i) (he : ∀ i, g i+h i≤f i) :
    Fast (fun i => (pvSlice (f i) (g i) (h i) (hs i) (he i)).count) :=
  (pvSlice_print hf hg hh hs he).1

theorem pvSlice_bound (m o s : ℕ) (hs : 0<s) (h : o+s≤m) :
    (pvSlice m o s hs h).count ≤ 42*(digits m+1) := by
  change 2+(1+7*digits m)+(2+(2+(1+7*digits m)+(2+diffFee (digits m)+2)+4*digits s))+
      4*digits s ≤ _
  unfold diffFee sumFee
  have := pvSliceLe h
  omega

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Fiber
section

/-! Index every external spectator by the unchanged global length and the letters outside the selected interval. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open SchurFront (VarWord variableWord)
open TensorCall (Raw single transform)
open NandCompiler (join ket)

abbrev Fiber (l a o s : ℕ) := Σ k : Fin (l+1), Rest o s k.val a

def fill (ha : 2 ≤ a) (z : Rest o s k a) : Word k a :=
  fun i => if h : active o s i then ⟨0,by omega⟩ else z ⟨i,h⟩

def tag (ha : 2 ≤ a) (z : Fiber l a o s) : Bits (pvSourceSpan l a) :=
  pvWord ha z.1 (fill ha z.2)

theorem tag_inj (ha : 2 ≤ a) : Function.Injective (tag (l:=l) (o:=o) (s:=s) ha) := by
  rintro ⟨k,x⟩ ⟨j,y⟩ h
  have he : (⟨k,fill ha x⟩ : VarWord l a) = ⟨j,fill ha y⟩ := by
    apply RectFJ.word_injective ha
    exact (pvOrder l a).surjective.injective_comp_right
      (by change variableWord ha k (fill ha x) ∘ pvOrder l a =
              variableWord ha j (fill ha y) ∘ pvOrder l a
          rw [pvWord_order,pvWord_order]; exact h)
  obtain ⟨rfl,ht⟩ := Sigma.mk.inj he
  have hf : fill ha x = fill ha y := eq_of_heq ht
  apply congrArg (Sigma.mk k)
  funext i
  simpa only [fill,dif_neg i.property] using congrFun hf i.val

abbrev localLength (o s k : ℕ) : Fin (s+1) := ⟨count o s k, Nat.lt_succ_of_le (min_le_right _ _)⟩

def slice (x : Block a p → Raw l a) (z : Fiber l a o s) (H : Block a p) : Raw s a :=
  single (localLength o s z.1.val) (fetch (x H z.1) z.2)

theorem slice_zero {x : Block a p → Raw l a} {H : Block a p} (h : x H = 0)
    (z : Fiber l a o s) : slice x z H = 0 := by
  have ht : fetch (x H z.1) z.2 = 0 := by rw [h];rfl
  unfold slice
  rw [ht]
  exact Pi.single_zero _

end Segment

end FourierSchur.MainTensor

end
end

-- Main Horner Frame
section

/-! # The joint shear in the MainTensor count layout -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform MainShear
open MainShearEnd (modes widthAll)
open TensorCall (Header state Sample controlled)
open ShearEndJoint (State operator)
open ShearGatesWords (Block)
open ShearGatesBudget (parameter)
open BitCircuit (width)
open TensorPad (T)
open scoped Classical ShearGatesPhysical
variable {a p κ t b L d : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

abbrev zerosWidth (a κ t : ℕ) := MainShearEnd.N (modes a) κ + t
abbrev inside (a p κ t b : ℕ) := widthAll a p κ t + b
abbrev door (L a p κ t b : ℕ) :=
  shell a p (width (Header L)) + (width (Header L) + inside a p κ t b) + 2 + 2 + 3
abbrev frameWidth (L a p κ t b : ℕ) :=
  door L a p κ t b + (width (Header L) + inside a p κ t b) + door L a p κ t b

def frameGate (ha : 2≤a) (L p κ t b : ℕ) : Circuit (door L a p κ t b) :=
  codec (incoming ha p (width (Header L)) (zerosWidth a κ t) b)
    (outgoing ha p (width (Header L)) (zerosWidth a κ t) b)

def framed (ha : 2≤a) (L : ℕ) (C : Circuit (inside a p κ t b)) :
    Circuit (frameWidth L a p κ t b) :=
  MainTensor.frame (frameGate ha L p κ t b) (SchurControl.carry (width (Header L)) C)

theorem framed_length (ha : 2≤a) (L : ℕ) (C : Circuit (inside a p κ t b)) :
    frameWidth L a p κ t b + (framed ha L C).length ≤
      4*shell a p (width (Header L)) + 7*(width (Header L) + inside a p κ t b) + 110 + C.length := by
  have he : (frameGate ha L p κ t b).length ≤
      12*(2+2) + shell a p (width (Header L)) + 2*(width (Header L)+inside a p κ t b) :=
    codec_fee (incoming ha p (width (Header L)) (zerosWidth a κ t) b)
      (outgoing ha p (width (Header L)) (zerosWidth a κ t) b)
  rw [framed,MainTensor.frame_length,SchurControl.length]
  unfold frameWidth door
  omega

theorem framed_charge (ha : 2≤a) (hL : L≤a^2) (C : Circuit (inside a p κ t b)) :
    frameWidth L a p κ t b + (framed ha L C).length ≤
      240*a^2*parameter a p κ + 11*(inside a p κ t b+C.length) := by
  have hh := TensorShear.header_bound ha hL p κ
  have hl : labelSpan a ≤ 2*a^2*parameter a p κ := by
    have h := (TensorShear.labels_bound a p κ).1
    change Fintype.card (Fin (a*a)) * LinearOccupationSort.bits (a*a) ≤ _ at h
    rw [Fintype.card_fin] at h
    exact h
  have hc : DigitalPulse.Edge.Binary.result a p ≤ inside a p κ t b := by
    rw [← control_eq]
    exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hq : 1 ≤ a^2*parameter a p κ := by
    have ht : 0 < parameter a p κ := by unfold parameter; omega
    exact Nat.one_le_of_lt (by positivity)
  apply (framed_length ha L C).trans
  unfold shell
  nlinarith only [hh,hl,hc,hq]

end FourierSchur.MainHorner

end
end

-- Small Uniform Chronology Multiset Shift
section

/-! # Moving a permutation past a zero word and clearing the temporary register -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

theorem msW_pos (hn : 2≤n) : 0<W n :=
  Nat.mul_pos (Nat.succ_pos (n*4)) (Nat.clog_pos (by decide) (by omega : 1<n+1))

def msPrepend (hn : 2≤n) : BinaryMap (W n) (packedMiddleWidth n 2) :=
  (positiveConst _ (cosetDigit_pos hn (by decide : 2≤2)) 0).pair (positiveId (msW_pos hn))

def msShiftMap (hn : 2≤n) := BinaryMap.snd (digitLength n 2) (msW_pos hn)

abbrev msShiftWidth (n : ℕ) := packedMiddleWidth n 2 + W n + 2 + 3

def msShift (hn : 2≤n) : Circuit (msShiftWidth n) :=
  codec (msShiftMap hn) (msPrepend hn)

theorem msShiftIn (n : ℕ) : packedMiddleWidth n 2 ≤ msShiftWidth n :=
  ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
theorem msShiftOut (n : ℕ) : W n ≤ msShiftWidth n :=
  ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

theorem msPrepend_run (hn : 2≤n) (x : Bits (W n)) :
    ComputesBits (msPrepend hn) x (join (zeros (digitLength n 2)) x) := by
  have hv := positiveConst_run x (cosetDigit_pos hn (by decide : 2≤2)) 0
  have hz : code (BitVec.ofNat (digitLength n 2) 0) = zeros (digitLength n 2) := by
    funext i
    change (BitVec.ofNat _ 0).getLsbD i.val = false
    simp
  rw [hz] at hv
  exact hv.pair (positiveId_run (msW_pos hn) x)

theorem msShift_run (hn : 2≤n) (x : Bits (W n)) :
    run (msShift hn) (ReachPad (msShiftIn n) (ket (join (zeros (digitLength n 2)) x))) =
      ReachPad (msShiftOut n) (ket x) :=
  codec_run (ComputesBits.snd (msW_pos hn) _ _) (msPrepend_run hn x)

theorem msShiftWidth_fast (hf : Fast f) : Fast (fun j => msShiftWidth (f j)) := by
  have hw := recordSize_fast.comp hf
  exact nplus (nplus (nplus (nplus (digitLength_fast hf (fast_const 2)) hw) hw)
    (fast_const 2)) (fast_const 3)

theorem msShift_print (hf : Fast f) (hn : ∀ j, 2≤f j) :
    Uniform parameters (fun j => msShiftWidth (f j)) (fun j => msShift (hn j)) := by
  have hw := recordSize_fast.comp hf
  have hx := digitLength_fast hf (fast_const 2)
  have hm := BinaryPrinted.snd hx (fun j => msW_pos (hn j))
  have hi := positiveId_print (fun j => msW_pos (hn j))
  have hz := positiveConst_print hw (fun j => cosetDigit_pos (hn j) (by decide : 2≤2))
    (fast_const 0)
  exact codec_print (nplus hx hw) hw hm (hz.pair hi hw hx)

def msPerm (n : ℕ) : Space (W n) :=
  amp (Perm n) • ∑ g : Perm n, ket ((FourierCode.code n).input ⟨Fin.last n,g⟩)

theorem msShift_point (hn : 2≤n) :
    run (msShift hn) (ReachPad (msShiftIn n) (msMiddle (msPoint n))) =
      ReachPad (msShiftOut n) (msPerm n) := by
  have hh (g : Perm n) :
      run (msShift hn) (ReachPad (msShiftIn n) (ket (cosetRecord (msZero n) g))) =
        ReachPad (msShiftOut n) (ket ((FourierCode.code n).input ⟨Fin.last n,g⟩)) := by
    have hv := msShift_run hn ((FourierCode.code n).input ⟨Fin.last n,g⟩)
    rw [← msZero_bits] at hv
    exact hv
  have hx (μ : Contents n 2) : (msPoint n) μ = if μ=msZero n then 1 else 0 :=
    PiLp.single_apply _ _ _ _ _
  rw [msMiddle,Finset.sum_eq_single_of_mem (msZero n) (Finset.mem_univ _)]
  · rw [hx,if_pos rfl,one_smul,msPerm]
    simp only [map_smul,map_sum,hh]
  · intro μ _ hμ
    rw [hx,if_neg hμ,zero_smul]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Short
section

/-! # The child accuracy need not equal the reciprocal used to generate the parent -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvSchur_relative (hn : 2≤n) (hd : 2≤d) (hq : 0<q) {c : Circuit (W n+b)}
    (hc : pvShort n d c δ) (hδ : 0≤δ) :
    pvAction hn hd (δ+1/(q:ℝ)) (pvSchur hn hd q c) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  have hq' : 0<6*q := by omega
  obtain ⟨R,hR,hF⟩ := psDecoder_action hn (pvFits hd n) hq'
  obtain ⟨hu,hv⟩ := psDecoder_fit n (d+n) (6*q)
  have hx := pvWhole_run hn hd hq' (c:=c) hc hδ hu hv (pvDecoderColumns_iff.mpr hF)
    hR (by positivity)
  have hy := pvWhole_reverse hn hd hq' (c:=c) hc hδ hu hv (pvDecoderColumns_iff.mpr hF)
    hR (by positivity)
  have he : 1/((6*q:ℕ):ℝ)+(δ+1/((6*q:ℕ):ℝ)) ≤ δ+1/(q:ℝ) := by
    have hr : 0 < (q:ℝ) := by positivity
    rw [Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  have hh := pvAssembleAction hn hd (D:=pvWhole hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q)))
    (pvWholeIn n d (6*q) b (psDecoderWidth n (d+n) (6*q)))
    (pvWholeOut hn d (6*q) b (psDecoderWidth n (d+n) (6*q))) (ε:=δ+1/(q:ℝ))
    (fun x => (hx x).trans he) (fun x => (hy x).trans he)
  exact hh

theorem pvProgram_relative (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hδ : 0≤δ) (hu : pvShort n d (U (n,d,3*q)) δ) :
    pvAction hn hd (δ+1/(q:ℝ)) (pvProgram U (n,d,q)) := by
  have hc := pvSchur_relative hn hd (by omega : 0<q) hu hδ
  exact pvAction_transfer (pvProgramWidth_eq hn hd hq B) (pvProgram_eq hn hd hq U) hc

theorem pvEncoderProgram_relative (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hδ : 0≤δ) (hu : pvShort n d (U (n,d,3*q)) δ) :
    pvEncodingAction hn hd (2*(δ+1/(q:ℝ))) (pvEncoderProgram U (n,d,q)) := by
  have hc := pvProgram_relative hn hd hq hδ hu
  have h : ∀ x y (hx : 2≤x), x=n → y=d →
      pvEncodingAction hn hd (2*(δ+1/(q:ℝ))) (pvEncoder hx y (pvProgram U (n,d,q))) := by
    rintro x y hx rfl rfl
    exact pvEncode_at hn hd (by positivity) hc
  exact h _ _ (le_max_left _ _) (max_eq_right hn) (max_eq_right hd)

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Mass
section

/-! Slicing preserves total squared mass, and the local ideal tensor maps each slice to the next full state. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open TensorCall (Raw single transform)

theorem local_mass (x : Block a p → Raw l a) (z : Fiber l a o s) (H : Block a p) :
    (∑ i, ∑ y, ‖slice x z H i y‖^2) =
    ∑ y : Word (count o s z.1.val) a, ‖fetch (x H z.1) z.2 y‖^2 :=
  TensorCall.single_norm (localLength o s z.1.val) (fetch (x H z.1) z.2)

theorem slice_mass (x : Block a p → Raw l a) :
    (∑ z : Fiber l a o s, weight2 (slice x z)) = weight2 x := by
  simp only [weight2,local_mass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (split o s k.val a).symm,Fintype.sum_prod_type]
  rfl

theorem transform_single (A : TensorCall.Mat a) (k : Fin (s+1)) (x : Word k.val a → ℂ) :
    (fun i => SlotBlocks.tensor i.val A (single k x i)) =
      single k (SlotBlocks.tensor k.val A x) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [TensorCall.single]
  · simp [TensorCall.single,Pi.single_eq_of_ne hi]

theorem next_slice (x : Input l a p d) (z : Fiber l a o s) :
    transform (target d) (slice (stage o x).val z) = slice (stage (o+s) x).val z := by
  funext H
  change (fun k => SlotBlocks.tensor k.val (target d H) (slice (stage o x).val z H k)) = _
  rw [slice,slice,transform_single,← advance,extract]

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Separate
section

/-! On each basis word the selected letters occupy consecutive wires. The original length remains in the spectator. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open NandCompiler (join ket)
open TensorCall (Raw single)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)

def separated (ha : 2 ≤ a) (o s : ℕ) (x : Block a p → Raw l a) :=
  controlled (tag (l:=l) (o:=o) (s:=s) ha) (fun z => packet ha (slice x z)) (fun _ => 1)

theorem single_packet (ha : 2 ≤ a) (x : Block a p → Raw l a) (z : Fiber l a o s) :
    packet ha (slice x z) =
      ∑ H, ∑ y : Word (count o s z.1.val) a,
        fetch (x H z.1) z.2 y • ket (label ha H (localLength o s z.1.val) y) := by
  unfold packet
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (localLength o s z.1.val)]
  · simp only [slice,TensorCall.single,Pi.single_eq_same]
  · intro k _ hk
    simp [slice,TensorCall.single,Pi.single_eq_of_ne hk]
  · simp

def output (ha : 2 ≤ a) (o s : ℕ) (H : Block a p) (k : Fin (l+1)) (y : Word k.val a) :=
  join (tag (l:=l) (o:=o) (s:=s) ha ⟨k,(split o s k.val a y).1⟩)
    (label ha H (localLength o s k.val) (split o s k.val a y).2)

theorem expanded (ha : 2 ≤ a) (o s : ℕ) (x : Block a p → Raw l a) :
    separated ha o s x =
      ∑ H, ∑ k, ∑ y, x H k y • ket (output ha o s H k y) := by
  simp only [separated,controlled,one_smul,single_packet,map_sum,map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (split o s k.val a).symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
  let z := (w,y)
  rw [output,Equiv.apply_symm_apply]
  exact congrArg (fun v => x H k ((split o s k.val a).symm z) • v)
    (tagged_ket (tag ha (⟨k,z.1⟩ : Fiber l a o s)) (label ha H (localLength o s k.val) z.2))

end Segment

end FourierSchur.MainTensor

end
end

-- Main Horner Frame Action
section

/-! # Coherent action including the saved tableau reference -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform MainShear
open MainShearEnd (modes widthAll)
open TensorCall (Header state Sample controlled)
open ShearEndJoint (State operator)
open ShearGatesWords (Block)
open ShearGatesBudget (parameter)
open BitCircuit (width)
open TensorPad (T)
open scoped Classical ShearGatesPhysical
variable {a p κ t b L d : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

open TensorShear (embed)
open DigitalPulse.Edge.Binary (matrix)
open ShearGatesDecode (lift)
variable [NeZero L] {ε : ℝ}

omit [NeZero L] in
theorem frame_exact {i j m : ℕ} (D : Circuit m) (C : Circuit j) (hi : i≤m) (ho : j≤m)
    (x y : Space i) (u v : Space j)
    (hx : run D (ReachPad hi x) = ReachPad ho u)
    (hy : run D (ReachPad hi y) = ReachPad ho v)
    (hc : ‖run C u-v‖ ≤ ε) :
    ‖run (MainTensor.frame D C) (ReachPad (MainTensor.frame_room (n:=j) hi) x) -
      ReachPad (MainTensor.frame_room (n:=j) hi) y‖ ≤ ε := by
  have h : ‖run C (ReachPad (le_refl j) u) - ReachPad (le_refl j) v‖ ≤ ε := by
    rw [ReachPad_self,ReachPad_self]; exact hc
  have h₁ : ‖run D (ReachPad hi x) - ReachPad ho u‖ ≤ 0 := by rw [hx,sub_self,norm_zero]
  have h₂ : ‖run D (ReachPad hi y) - ReachPad ho v‖ ≤ 0 := by rw [hy,sub_self,norm_zero]
  exact (MainTensor.frame_run (MainTensor.frame_room hi) h₁ h₂ h).trans_eq (by ring)

theorem embed_bound {m : ℕ} (C : Circuit m) (x y : ShearGatesTensor.Joint (T L a) m)
    (hc : ‖lift C x - y‖ ≤ ε) :
    ‖run (SchurControl.carry (width (Header L)) C) (embed x) - embed y‖ ≤ ε := by
  rw [SchurControl.carry,TensorShear.embed_run,← TensorShear.embed_sub,TensorShear.embed_norm]
  exact hc

theorem exposed_action (ha : 2≤a) (hL : L≤a^2) (C : Circuit (widthAll a p κ t + b))
    (x y : State (T L a) a p L)
    (hc : ‖lift C (MainShearEnd.encode κ t b x) - MainShearEnd.encode κ t b y‖ ≤ ε) :
    ‖run (MainTensor.frame (layout ha L p κ t b) (SchurControl.carry (width (Header L)) C))
      (ReachPad (MainTensor.frame_room (n:=innerSpan L a p κ t b) (leftFit L a p κ t b)) (exposed x)) -
      ReachPad (MainTensor.frame_room (n:=innerSpan L a p κ t b) (leftFit L a p κ t b)) (exposed y)‖ ≤ ε := by
  with_reducible
    exact frame_exact (i:=MainShear.visible L a p) (j:=innerSpan L a p κ t b) (m:=layoutSpan L a p κ t b)
         (layout ha L p κ t b) (SchurControl.carry (width (Header L)) C)
        (leftFit L a p κ t b) (rightFit L a p κ t b) (exposed x) (exposed y)
        (embed (MainShearEnd.encode κ t b x)) (embed (MainShearEnd.encode κ t b y))
        (layout_run ha hL κ t b x) (layout_run ha hL κ t b y)
        (embed_bound C (MainShearEnd.encode κ t b x) (MainShearEnd.encode κ t b y) hc)

end FourierSchur.MainHorner

end
end

-- Main Horner Frame Cost
section

/-! # External register cost and polynomial closure for the count layout -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform MainShear
open MainShearEnd (modes widthAll)
open TensorCall (Header state Sample controlled)
open ShearEndJoint (State operator)
open ShearGatesWords (Block)
open ShearGatesBudget (parameter)
open BitCircuit (width)
open TensorPad (T)
open scoped Classical ShearGatesPhysical
variable {a p κ t b L d : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

open ElementarySize (IsPolynomial const index)

def wrapperFee (P : ℕ → ℕ) (m : ℕ) := 240*m + 11*P m

theorem wrapperFee_poly {P : ℕ → ℕ} (hP : IsPolynomial P) : IsPolynomial (wrapperFee P) :=
  ((const 240).mul index).add ((const 11).mul hP)

theorem framed_cost (ha : 2≤a) (hL : L≤a^2) (hτ : Rank.omega < τ)
    (C : Circuit (inside a p κ t b)) (P : ℕ → ℕ)
    (hc : ((inside a p κ t b + C.length : ℕ):ℝ) ≤ (a:ℝ)^τ * (P (parameter a p κ):ℝ)) :
    ((frameWidth L a p κ t b + (framed ha L C).length : ℕ):ℝ) ≤
      (a:ℝ)^τ * (wrapperFee P (parameter a p κ):ℝ) := by
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1≤a by omega)
  have h₂ : (a:ℝ)^2 ≤ (a:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num; linarith [Rank.two_le_omega])
  apply (Nat.cast_le.mpr (framed_charge ha hL C)).trans
  unfold wrapperFee
  push_cast at hc ⊢
  linarith only [hc,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (parameter a p κ))]

end FourierSchur.MainHorner

end
end

-- Main Horner Frame TM
section

/-! # Binary program generator for both layout changes and the central call -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform MainShear
open MainShearEnd (modes widthAll)
open TensorCall (Header state Sample controlled)
open ShearEndJoint (State operator)
open ShearGatesWords (Block)
open ShearGatesBudget (parameter)
open BitCircuit (width)
open TensorPad (T)
open scoped Classical ShearGatesPhysical
variable {a p κ t b L d : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

theorem frameWidth_fast (hL : Fast l) (hf : Fast f) (hp : Fast u) (he : Fast e)
    (ht : Fast h) (hb : Fast z) :
    Fast (fun i => frameWidth (l i) (f i) (u i) (e i) (h i) (z i)) := by
  have hD := layoutSpan_fast hL hf hp he ht hb
  exact nplus (nplus hD (innerSpan_fast hL hf hp he ht hb)) hD

theorem framed_print (hL : Fast l) (hf : Fast f) (hp : Fast u) (he : Fast e) (ht : Fast h) (hb : Fast z)
    (ha : ∀ i, 2≤f i) {C : ∀ i, Circuit (inside (f i) (u i) (e i) (h i) (z i))}
    (hc : Uniform parameters (fun i => inside (f i) (u i) (e i) (h i) (z i)) C) :
    Uniform parameters (fun i => frameWidth (l i) (f i) (u i) (e i) (h i) (z i))
      (fun i => framed (ha i) (l i) (C i)) :=
  MainTensor.frame_uniform (layout_print hL hf hp he ht hb ha) (carry_uniform hc (header_fast hL))

end FourierSchur.MainHorner

end
end

-- Main Horner Shear Program
section

/-! # Total program on packed occupation labels -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform MainShear
open MainShearEnd (modes widthAll)
open TensorCall (Header state Sample controlled)
open ShearEndJoint (State operator)
open ShearGatesWords (Block)
open ShearGatesBudget (parameter)
open BitCircuit (width)
open TensorPad (T)
open scoped Classical ShearGatesPhysical
variable {a p κ t b L d : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

open MainCount (Driver)
open MainShearEnd (scratch circuit)
open ShearEndEncoder (threshold)
variable {A c R : ℝ}

theorem dim_pos (ha : 2≤a) : 0<a := by omega

def shearWidth (F : Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :=
  frameWidth L a p κ (scratch D a κ) (MainShearEnd.extra F (dim_pos ha) hp hk d)

def shear (F : Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :
    Circuit (shearWidth F D ha hp hk L d) :=
  framed ha L (circuit F D (dim_pos ha) hp hk d)

end FourierSchur.MainHorner

end
end
