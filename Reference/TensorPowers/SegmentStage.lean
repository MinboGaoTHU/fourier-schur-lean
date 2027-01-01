import Reference.Uniformity.PositiveVariableMiddleFigureOrder
import Reference.TensorPowers.ControlledTransform
import Reference.Uniformity.PositiveFixedValidity
import Reference.CircuitAssembly.StablePrint
import Reference.RowOperations.RowCutBound
import Reference.Uniformity.RefinementMap
import Reference.Uniformity.RefineSlotCircuit
import Reference.Uniformity.PositiveMatchSortCost

-- Main Tensor Segment Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    act (piece o s k A) (act (prefixOp o k A) v) = act (prefixOp (o+s) k A) v := by sorry

def stageValue (o : ℕ) (x : Input l a p d) (H : Block a p) (k : Fin (l+1)) :=
  act (prefixOp o k.val (target d H)) (x.val H k)

theorem empty (o : ℕ) (x : Input l a p d) (H : Block a p) (h : x.val H = 0) :
    stageValue o x H = 0 := by sorry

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

theorem stage_start (x : Input l a p d) : stage 0 x = x := by sorry

theorem stage_last (ha : 2 ≤ a) (x : Input l a p d) :
    exactInput ha (stage l x) = exactOutput ha x := by sorry

theorem advance (o s : ℕ) (x : Input l a p d) (H : Block a p) (k : Fin (l+1)) :
    act (piece o s k.val (target d H)) ((stage o x).val H k) = (stage (o+s) x).val H k := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Occupancies
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    acts l p d ha (assemble a p E D S) (2*δ+(2*η+ε)) := by sorry

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Erase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad ((msWord_fit n d).trans (cosetFrontIn n d q)) (msFinish ψ)‖ ≤ 1/(q:ℝ) := by sorry

theorem msErase (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (dagger (cosetFront n d q)) (ReachPad (cosetFrontOut n d q) (msMiddle ψ)) -
      ReachPad ((msWord_fit n d).trans (cosetFrontIn n d q)) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

def msZero (n : ℕ) : Contents n 2 := ⟨fun _ => 0,monotone_const⟩
def msPoint (n : ℕ) : Row n 2 := EuclideanSpace.single (msZero n) 1

theorem msPoint_norm (n : ℕ) : ‖msPoint n‖ = 1 := by sorry

theorem msZero_unique (x : Word n 2) (h : Coset.sort x = msZero n) : x = (msZero n).val := by sorry

theorem msZero_amp (n : ℕ) : amp (Coset.Orbit (msZero n))=1 := by sorry

theorem msZero_bits (n : ℕ) : msRaw (msZero n).val = zeros (digitLength n 2) := by sorry

theorem msPoint_input (n : ℕ) :
    msFinish (msPoint n) = ket (zeros (digitLength n 2)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pvBypassAt n hd q (pvSelect t A D) := by sorry

theorem pvBypassAt_tiny (hd : 2≤d) (q : ℕ) (ht : n<2) :
    pvBypassAt n hd q (pvTinyEncoder (le_max_left 2 d)) := by sorry

theorem pvBypassAt_of {hn : 2≤n} {hd : 2≤d} {C : Circuit N}
    (h : pvEncodingAction hn hd (2*(1/(q:ℝ))) C) : pvBypassAt n hd q C := by sorry

theorem pvBypassAt_run (hd : 2≤d) (hq : 10≤q) (hu : pvOracle U) :
    pvBypassAt n hd q (pvBypass U (n,d,q)) := by sorry

theorem pvBypass_action (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) (hu : pvOracle U)
    (x : VariableInput n d) :
    ‖run (pvBypass U (n,d,q)) (ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)‖ ≤ 2*(1/(q:ℝ)) ∧
    ‖run (dagger (pvBypass U (n,d,q))) (ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)‖ ≤ 2*(1/(q:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvSlicePos {s : ℕ} (hs : 0<s) : 0<digits s := by sorry

theorem pvSliceLe {s o : ℕ} (h : o+s≤m) : digits s ≤ digits m := by sorry

def pvSlice (m o s : ℕ) (hs : 0<s) (h : o+s≤m) : BinaryMap (digits m) (digits s) :=
  positiveChoose (pvSliceLess (digits m) o)
    (positiveConst _ (pvSlicePos hs) 0)
    (positiveChoose (pvSliceLess (digits m) (o+s))
      (pvSliceDiff (digits m) o (pvSlicePos hs) (pvSliceLe h))
      (positiveConst _ (pvSlicePos hs) s))

theorem pvSlice_fin {s : ℕ} (k : Fin (s+1)) :
    code (BitVec.ofNat (digits s) k.val) = code k := by sorry

theorem pvSlice_run (m o s : ℕ) (hs : 0<s) (h : o+s≤m) (k : Fin (m+1)) :
    ComputesBits (pvSlice m o s hs h) (code k)
      (code (⟨min (k.val-o) s,by omega⟩ : Fin (s+1))) := by sorry

theorem pvSlice_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hs : ∀ i, 0<h i) (he : ∀ i, g i+h i≤f i) :
    BinaryPrinted (fun i => pvSlice (f i) (g i) (h i) (hs i) (he i)) := by sorry

theorem pvSlice_count (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hs : ∀ i, 0<h i) (he : ∀ i, g i+h i≤f i) :
    Fast (fun i => (pvSlice (f i) (g i) (h i) (hs i) (he i)).count) := by sorry

theorem pvSlice_bound (m o s : ℕ) (hs : 0<s) (h : o+s≤m) :
    (pvSlice m o s hs h).count ≤ 42*(digits m+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem tag_inj (ha : 2 ≤ a) : Function.Injective (tag (l:=l) (o:=o) (s:=s) ha) := by sorry

abbrev localLength (o s k : ℕ) : Fin (s+1) := ⟨count o s k, Nat.lt_succ_of_le (min_le_right _ _)⟩

def slice (x : Block a p → Raw l a) (z : Fiber l a o s) (H : Block a p) : Raw s a :=
  single (localLength o s z.1.val) (fetch (x H z.1) z.2)

theorem slice_zero {x : Block a p → Raw l a} {H : Block a p} (h : x H = 0)
    (z : Fiber l a o s) : slice x z H = 0 := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Horner Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      4*shell a p (width (Header L)) + 7*(width (Header L) + inside a p κ t b) + 110 + C.length := by sorry

theorem framed_charge (ha : 2≤a) (hL : L≤a^2) (C : Circuit (inside a p κ t b)) :
    frameWidth L a p κ t b + (framed ha L C).length ≤
      240*a^2*parameter a p κ + 11*(inside a p κ t b+C.length) := by sorry

end FourierSchur.MainHorner

end
end

-- Small Uniform Chronology Multiset Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem msW_pos (hn : 2≤n) : 0<W n := by sorry

def msPrepend (hn : 2≤n) : BinaryMap (W n) (packedMiddleWidth n 2) :=
  (positiveConst _ (cosetDigit_pos hn (by decide : 2≤2)) 0).pair (positiveId (msW_pos hn))

def msShiftMap (hn : 2≤n) := BinaryMap.snd (digitLength n 2) (msW_pos hn)

abbrev msShiftWidth (n : ℕ) := packedMiddleWidth n 2 + W n + 2 + 3

def msShift (hn : 2≤n) : Circuit (msShiftWidth n) :=
  codec (msShiftMap hn) (msPrepend hn)

theorem msShiftIn (n : ℕ) : packedMiddleWidth n 2 ≤ msShiftWidth n := by sorry

theorem msShiftOut (n : ℕ) : W n ≤ msShiftWidth n := by sorry

theorem msPrepend_run (hn : 2≤n) (x : Bits (W n)) :
    ComputesBits (msPrepend hn) x (join (zeros (digitLength n 2)) x) := by sorry

theorem msShift_run (hn : 2≤n) (x : Bits (W n)) :
    run (msShift hn) (ReachPad (msShiftIn n) (ket (join (zeros (digitLength n 2)) x))) =
      ReachPad (msShiftOut n) (ket x) := by sorry

theorem msShiftWidth_fast (hf : Fast f) : Fast (fun j => msShiftWidth (f j)) := by sorry

theorem msShift_print (hf : Fast f) (hn : ∀ j, 2≤f j) :
    Uniform parameters (fun j => msShiftWidth (f j)) (fun j => msShift (hn j)) := by sorry

def msPerm (n : ℕ) : Space (W n) :=
  amp (Perm n) • ∑ g : Perm n, ket ((FourierCode.code n).input ⟨Fin.last n,g⟩)

theorem msShift_point (hn : 2≤n) :
    run (msShift hn) (ReachPad (msShiftIn n) (msMiddle (msPoint n))) =
      ReachPad (msShiftOut n) (msPerm n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Short
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pvAction hn hd (δ+1/(q:ℝ)) (pvSchur hn hd q c) := by sorry

theorem pvProgram_relative (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hδ : 0≤δ) (hu : pvShort n d (U (n,d,3*q)) δ) :
    pvAction hn hd (δ+1/(q:ℝ)) (pvProgram U (n,d,q)) := by sorry

theorem pvEncoderProgram_relative (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hδ : 0≤δ) (hu : pvShort n d (U (n,d,3*q)) δ) :
    pvEncodingAction hn hd (2*(δ+1/(q:ℝ))) (pvEncoderProgram U (n,d,q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∑ y : Word (count o s z.1.val) a, ‖fetch (x H z.1) z.2 y‖^2 := by sorry

theorem slice_mass (x : Block a p → Raw l a) :
    (∑ z : Fiber l a o s, weight2 (slice x z)) = weight2 x := by sorry

theorem transform_single (A : TensorCall.Mat a) (k : Fin (s+1)) (x : Word k.val a → ℂ) :
    (fun i => SlotBlocks.tensor i.val A (single k x i)) =
      single k (SlotBlocks.tensor k.val A x) := by sorry

theorem next_slice (x : Input l a p d) (z : Fiber l a o s) :
    transform (target d) (slice (stage o x).val z) = slice (stage (o+s) x).val z := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Separate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        fetch (x H z.1) z.2 y • ket (label ha H (localLength o s z.1.val) y) := by sorry

def output (ha : 2 ≤ a) (o s : ℕ) (H : Block a p) (k : Fin (l+1)) (y : Word k.val a) :=
  join (tag (l:=l) (o:=o) (s:=s) ha ⟨k,(split o s k.val a y).1⟩)
    (label ha H (localLength o s k.val) (split o s k.val a y).2)

theorem expanded (ha : 2 ≤ a) (o s : ℕ) (x : Block a p → Raw l a) :
    separated ha o s x =
      ∑ H, ∑ k, ∑ y, x H k y • ket (output ha o s H k y) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Horner Frame Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (MainTensor.frame_room (n:=j) hi) y‖ ≤ ε := by sorry

theorem embed_bound {m : ℕ} (C : Circuit m) (x y : ShearGatesTensor.Joint (T L a) m)
    (hc : ‖lift C x - y‖ ≤ ε) :
    ‖run (SchurControl.carry (width (Header L)) C) (embed x) - embed y‖ ≤ ε := by sorry

theorem exposed_action (ha : 2≤a) (hL : L≤a^2) (C : Circuit (widthAll a p κ t + b))
    (x y : State (T L a) a p L)
    (hc : ‖lift C (MainShearEnd.encode κ t b x) - MainShearEnd.encode κ t b y‖ ≤ ε) :
    ‖run (MainTensor.frame (layout ha L p κ t b) (SchurControl.carry (width (Header L)) C))
      (ReachPad (MainTensor.frame_room (n:=innerSpan L a p κ t b) (leftFit L a p κ t b)) (exposed x)) -
      ReachPad (MainTensor.frame_room (n:=innerSpan L a p κ t b) (leftFit L a p κ t b)) (exposed y)‖ ≤ ε := by sorry

end FourierSchur.MainHorner

end
end

-- Main Horner Frame Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem wrapperFee_poly {P : ℕ → ℕ} (hP : IsPolynomial P) : IsPolynomial (wrapperFee P) := by sorry

theorem framed_cost (ha : 2≤a) (hL : L≤a^2) (hτ : Rank.omega < τ)
    (C : Circuit (inside a p κ t b)) (P : ℕ → ℕ)
    (hc : ((inside a p κ t b + C.length : ℕ):ℝ) ≤ (a:ℝ)^τ * (P (parameter a p κ):ℝ)) :
    ((frameWidth L a p κ t b + (framed ha L C).length : ℕ):ℝ) ≤
      (a:ℝ)^τ * (wrapperFee P (parameter a p κ):ℝ) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Horner Frame TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => frameWidth (l i) (f i) (u i) (e i) (h i) (z i)) := by sorry

theorem framed_print (hL : Fast l) (hf : Fast f) (hp : Fast u) (he : Fast e) (ht : Fast h) (hb : Fast z)
    (ha : ∀ i, 2≤f i) {C : ∀ i, Circuit (inside (f i) (u i) (e i) (h i) (z i))}
    (hc : Uniform parameters (fun i => inside (f i) (u i) (e i) (h i) (z i)) C) :
    Uniform parameters (fun i => frameWidth (l i) (f i) (u i) (e i) (h i) (z i))
      (fun i => framed (ha i) (l i) (C i)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Horner Shear Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem dim_pos (ha : 2≤a) : 0<a := by sorry

def shearWidth (F : Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :=
  frameWidth L a p κ (scratch D a κ) (MainShearEnd.extra F (dim_pos ha) hp hk d)

def shear (F : Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :
    Circuit (shearWidth F D ha hp hk L d) :=
  framed ha L (circuit F D (dim_pos ha) hp hk d)

end FourierSchur.MainHorner

end
end
