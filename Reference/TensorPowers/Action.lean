import Reference.TensorPowers.SegmentStage
import Reference.TensorPowers.Bill
import Reference.Uniformity.PositiveVariableMiddleFigureOrder

-- Main Tensor Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the same restricted Fourier family in all four positions. The only error from the two directions of the Section 8 preprocessing is four reciprocal units. -/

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

variable [NeZero l] {D : Circuit n} {S : Circuit N} {ha : 2 ≤ a}

theorem program_acts (hU : pvOracle U) (hq : 10 ≤ q) (hη : 0 ≤ η)
    (hd : countAction l ha D η) (hs : shearAction l p d ha S ε) :
    acts l p d ha (program U l a p q D S) (4*(1/(q:ℝ))+(2*η+ε)) := by sorry

open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)

theorem program_valid [NeZero (a^2)] (hU : pvOracle U) (hq : 10 ≤ q) (hη : 0 ≤ η)
    (hd : countAction (a^2) ha D η)
    (hs : shearAction (a^2) (fractionAt d+3) (fractionAt d) ha S ε) :
    Valid ha d (program U (a^2) a (fractionAt d+3) q D S) (4*(1/(q:ℝ))+(2*η+ε)) := by sorry

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Permutations from the coset transform on one all-zero word -/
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

abbrev msOrderWidth (n q : ℕ) := cosetFrontWidth n 2 q + msShiftWidth n

def msOrder (hn : 2≤n) (q : ℕ) : Circuit (msOrderWidth n q) :=
  pvTie (cosetFront n 2 q) (msShift hn)

theorem msOrderFit (n q : ℕ) : W n ≤ msOrderWidth n q := by sorry

theorem msPadZeros (h : i≤N) : ReachPad h (ket (zeros i)) = ket (zeros N) := by sorry

theorem msOrder_run (hn : 2≤n) (hq : 0<q) :
    ‖run (msOrder hn q) (ReachPad (msOrderFit n q) (ket (zeros (W n)))) -
      ReachPad (msOrderFit n q) (msPerm n)‖ ≤ 1/(q:ℝ) := by sorry

theorem msOrderWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun j => msOrderWidth (f j) (g j)) := by sorry

theorem msOrder_print (hf : Fast f) (hg : Fast g) (hn : ∀ i, 2≤f i) :
    Uniform parameters (fun j => msOrderWidth (f j) (g j)) (fun j => msOrder (hn j) (g j)) := by sorry

def msKeys (n d : ℕ) (μ : Contents n d) : Bits (digitLength n d) := msRaw μ.val

theorem msKeys_inj (n d : ℕ) : Function.Injective (msKeys n d) := by sorry

theorem msBefore (ψ : Row n d) :
    SchurControl.store (msKeys n d) (fun μ => ψ μ • ket (zeros (W n))) =
      ReachPad (Nat.le_add_right (digitLength n d) (W n)) (msStart ψ) := by sorry

theorem msAfter (ψ : Row n d) :
    SchurControl.store (msKeys n d) (fun μ => ψ μ • msPerm n) = msMiddle ψ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Relative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Relative error for an arbitrary single recursive child family -/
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

variable [NeZero n]

def pvBypassWithin (n : ℕ) [NeZero n] (hd : 2≤d) (ε : ℝ) (C : Circuit N) :=
  ∃ (hi : pvSourceSpan n d ≤ N) (ho : pvEncodedWidth n d ≤ N), ∀ x : VariableInput n d,
    ‖run C (ReachPad hi (pvSource hd x)) - ReachPad ho (pvEncoded hd x)‖ ≤ ε ∧
    ‖run (dagger C) (ReachPad ho (pvEncoded hd x)) - ReachPad hi (pvSource hd x)‖ ≤ ε

theorem pvBypassWithin_select (hd : 2≤d) (ε : ℝ) (t : Bool) (A : Circuit k) (D : Circuit m)
    (hA : t=true → pvBypassWithin n hd ε A) (hD : t=false → pvBypassWithin n hd ε D) :
    pvBypassWithin n hd ε (pvSelect t A D) := by sorry

theorem pvBypassWithin_tiny {hd : 2≤d} {C : Circuit N} (hδ : 0≤δ)
    (h : pvBypassAt n hd q C) : pvBypassWithin n hd (2*(δ+1/(q:ℝ))) C := by sorry

theorem pvBypassWithin_of {hn : 2≤n} {hd : 2≤d} {C : Circuit N}
    (h : pvEncodingAction hn hd ε C) : pvBypassWithin n hd ε C := by sorry

theorem pvBypassWithin_run (hd : 2≤d) (hq : 10≤q) (hδ : 0≤δ)
    (hu : 2≤n → pvShort n d (U (n,d,3*q)) δ) :
    pvBypassWithin n hd (2*(δ+1/(q:ℝ))) (pvBypass U (n,d,q)) := by sorry

theorem pvBypass_relative (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) (hδ : 0≤δ)
    (hu : 2≤n → pvShort n d (U (n,d,3*q)) δ) (x : VariableInput n d) :
    ‖run (pvBypass U (n,d,q)) (ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)‖ ≤ 2*(δ+1/(q:ℝ)) ∧
    ‖run (dagger (pvBypass U (n,d,q))) (ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)‖ ≤ 2*(δ+1/(q:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Carried
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combining fibers costs one local error, including all external lengths and positions. -/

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

open TensorCall (Raw)
open SchurControl (carry)
open ShuffleLift (slot_run)

theorem carried_defect {X : Type} [Fintype X] (f : X → Bits t) (hf : Function.Injective f)
    (C : Circuit N) (hi : n ≤ N) (x y : X → Space n) :
    ‖run (carry t C)
      (ReachPad (Nat.add_le_add_left hi t) (controlled f x (fun _ => 1))) -
        ReachPad (Nat.add_le_add_left hi t) (controlled f y (fun _ => 1))‖^2 =
    ∑ i, ‖run C (ReachPad hi (x i)) - ReachPad hi (y i)‖^2 := by sorry

theorem carried {ha : 2 ≤ a} {T : Circuit N} (hi : port s a p ≤ N)
    (h : acts s p d ha T ε) (hε : 0 ≤ ε) (o : ℕ) (x : Input l a p d) :
    ‖run (carry (pvSourceSpan l a) T)
      (ReachPad (Nat.add_le_add_left hi _) (separated ha o s (stage o x).val)) -
        ReachPad (Nat.add_le_add_left hi _) (separated ha o s (stage (o+s) x).val)‖ ≤ ε := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Take a consecutive slice, set it to zero on the saved tape, and merge it back after the call. These maps are used only inside the reversible codec. -/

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

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

def select (z m i : ℕ) : Prop := z ≤ i ∧ i < z+m

def blankPort (n z m i : ℕ) := if select z m i then n else i
def mergePort (n z m i : ℕ) := if select z m i then n+(i-z) else i

def blank (hn : 0 < n) (z m : ℕ) : BinaryMap n n where
  count := 2
  rows := firstPair
  out := blankPort n z m
  pos := hn
  safe := firstPair_safe _
  ready := by intro i hi; unfold blankPort;split <;> omega

def merge (hn : 0 < n) (z m : ℕ) : BinaryMap (n+m) n :=
  BinaryMap.wiring hn (mergePort n z m) (by
    intro i hi
    unfold mergePort select
    split <;> omega)

theorem blank_run (hn : 0 < n) {x y : Bits n}
    (h : ∀ i, y i = if select z m i.val then false else x i) :
    ComputesBits (blank hn z m) x y := by sorry

theorem take_run (hm : 0 < m) (hz : z+m ≤ n) {x : Bits n} {y : Bits m}
    (h : ∀ i, y i = x ⟨z+i.val,by omega⟩) :
    ComputesBits (BinaryMap.slice hm z hz) x y := by sorry

theorem merge_run (hn : 0 < n) {x y : Bits n} {u : Bits m}
    (h : ∀ i, x i = if select z m i.val then false else y i)
    (h' : ∀ i : Fin n, ∀ j : Fin m, i.val=z+j.val → u j = y i) :
    ComputesBits (merge hn z m) (join x u) y := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Horner Frame Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # External shear action on the two occupied matrix fibers -/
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

open TensorShear (embed)
open DigitalPulse.Edge.Binary (matrix)
open ShearGatesDecode (lift)
variable [NeZero L] {ε : ℝ}

theorem framed_ok (ha : 2≤a) (hL : L≤a^2) (C : Circuit (inside a p κ t b))
    (hc : ∀ w : Sample L a p d,
      ‖lift C (MainShearEnd.encode κ t b (state ha w.weight w.src)) -
        MainShearEnd.encode κ t b (state ha w.weight w.dst)‖ ≤ ε) :
    MainTensor.shearAction L p d ha (framed ha L C) ε := by sorry

end FourierSchur.MainHorner

end
end

-- Small Uniform Chronology Multiset Body
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two coset circuits share one physical row of spectator bits -/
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

abbrev msCarryWidth (n d q : ℕ) := digitLength n d + msOrderWidth n q

def msCarry (hn : 2≤n) (d q : ℕ) : Circuit (msCarryWidth n d q) :=
  carry (digitLength n d) (msOrder hn q)

theorem msCarryIn (n d q : ℕ) : digitLength n d ≤ msCarryWidth n d q := by sorry

theorem msCarryOut (n d q : ℕ) : packedMiddleWidth n d ≤ msCarryWidth n d q := by sorry

theorem msCarry_run (hn : 2≤n) (hq : 0<q) (ψ : Row n d) :
    ‖run (msCarry hn d q) (ReachPad (msCarryIn n d q) (msStart ψ)) -
      ReachPad (msCarryOut n d q) (msMiddle ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

abbrev msBodyWidth (n d q : ℕ) := msCarryWidth n d (2*q) + cosetFrontWidth n d (2*q)

def msBody (hn : 2≤n) (d q : ℕ) : Circuit (msBodyWidth n d q) :=
  pvTie (msCarry hn d (2*q)) (dagger (cosetFront n d (2*q)))

theorem msBody_fit (n d q : ℕ) : digitLength n d ≤ msBodyWidth n d q := by sorry

theorem msBody_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msBody hn d q) (ReachPad (msBody_fit n d q) (msStart ψ)) -
      ReachPad (msBody_fit n d q) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

theorem msBodyWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun j => msBodyWidth (f j) (g j) (h j)) := by sorry

theorem msBody_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msBodyWidth (f j) (g j) (h j))
      (fun j => msBody (hn j) (g j) (h j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Relative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The error of an actual recursive child is added once per visit. The one-letter circuit incurs no recursive error. -/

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

variable [NeZero l] {D : Circuit n} {S : Circuit N} {ha : 2 ≤ a}

theorem program_relative (hq : 10 ≤ q) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hu : 2 ≤ l → pvShort l a (U (l,a,3*q)) δ)
    (hd : countAction l ha D η) (hs : shearAction l p d ha S ε) :
    acts l p d ha (program U l a p q D S)
      ((multiplicity l:ℝ)*δ + (4*(1/(q:ℝ))+2*η+ε)) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Window TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Computing both directions of an interval permutation from binary offsets. -/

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

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

theorem tap_fast {I X : ℕ → ℕ} (hz : Fast O) (hm : Fast S) (hi : Fast I) (hx : Fast X) :
    Fast (fun q => if select (O q) (S q) (I q) then X q else I q) := by sorry

theorem blank_print (hL : Fast L) (hz : Fast O) (hm : Fast S) (hn : ∀ q, 0 < L q) :
    WordPrinted (fun q => blank (hn q) (O q) (S q)) := by sorry

theorem merge_print (hL : Fast L) (hz : Fast O) (hm : Fast S) (hn : ∀ q, 0 < L q) :
    WordPrinted (fun q => merge (hn q) (O q) (S q)) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform symmetrization in the contiguous word representation -/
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

def msShuffleWidth (n d q : ℕ) :=
  pvSelectWidth (decide (n<2)) (digitLength n d) (msBodyWidth (max 2 n) d q)

def msAll (n d q : ℕ) : Circuit (msShuffleWidth n d q) :=
  pvSelect (decide (n<2)) ([] : Circuit (digitLength n d)) (msBody (le_max_left 2 n) d q)

abbrev msShuffle (_hn : 1≤n) (_hd : 2≤d) (q : ℕ) : Circuit (msShuffleWidth n d q) :=
  msAll n d q

theorem msAll_fit (n d q : ℕ) : digitLength n d ≤ msShuffleWidth n d q := by sorry

theorem msShuffle_fit (_hn : 1≤n) (_hd : 2≤d) (q : ℕ) :
    digitLength n d ≤ msShuffleWidth n d q := by sorry

theorem msShuffleWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun j => msShuffleWidth (f j) (g j) (h j)) := by sorry

theorem msEmpty_print (hf : Fast f) : Uniform parameters f (fun _ => []) := by sorry

theorem msAll_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msShuffleWidth (f j) (g j) (h j))
      (fun j => msAll (f j) (g j) (h j)) := by sorry

theorem msShuffle_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 1≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msShuffleWidth (f j) (g j) (h j))
      (fun j => msShuffle (hn j) (hd j) (h j)) := by sorry

theorem msShuffle_reverse_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 1≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msShuffleWidth (f j) (g j) (h j))
      (fun j => dagger (msShuffle (hn j) (hd j) (h j))) := by sorry

def msActs (ψ : Row n d) (q : ℕ) (C : Circuit N) :=
  ∃ h : digitLength n d ≤ N, ‖run C (ReachPad h (msStart ψ)) -
    ReachPad h (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖

theorem msActs_select (ψ : Row n d) (q : ℕ) (t : Bool) (A : Circuit k) (D : Circuit m)
    (hA : t=true → msActs ψ q A) (hD : t=false → msActs ψ q D) :
    msActs ψ q (pvSelect t A D) := by sorry

theorem msAll_acts (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    msActs ψ q (msAll n d q) := by sorry

theorem msAll_run (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msAll n d q) (ReachPad (msAll_fit n d q) (msStart ψ)) -
      ReachPad (msAll_fit n d q) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

theorem msShuffle_run (hn : 1≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msShuffle hn hd q) (ReachPad (msShuffle_fit hn hd q) (msStart ψ)) -
      ReachPad (msShuffle_fit hn hd q) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

theorem msAll_reverse (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (dagger (msAll n d q)) (ReachPad (msAll_fit n d q) (msFinish ψ)) -
      ReachPad (msAll_fit n d q) (msStart ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

theorem msShuffle_reverse (hn : 1≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (dagger (msShuffle hn hd q)) (ReachPad (msShuffle_fit hn hd q) (msFinish ψ)) -
      ReachPad (msShuffle_fit hn hd q) (msStart ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The saved clock and word use the same little-endian packing as the coherent Schur input. -/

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

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

open SchurFront (zeroWord)
open SchurCode (pack pack_bit)

def letters (ha : 2 ≤ a) (k : Fin (l+1)) (x : Word k.val a) : Bits (l*bits a) :=
  pack (fun i => code (zeroWord ha k x i))

theorem letter_at (ha : 2 ≤ a) (k : Fin (l+1)) (x : Word k.val a)
    (i : Fin l) (j : Fin (bits a)) :
    letters ha k x (finProdFinEquiv (i,j)) = code (zeroWord ha k x i) j := by sorry

theorem zero_bit (ha : 2 ≤ a) (j : Fin (bits a)) :
    code (⟨0,by omega⟩ : Fin a) j = false := by sorry

theorem pair_index (i : Fin l) (j : Fin w) :
    (finProdFinEquiv (i,j)).val = j.val+w*i.val := by sorry

theorem row_lt (i : Fin l) (j : Fin w) (o : ℕ) :
    (finProdFinEquiv (i,j)).val < o*w ↔ i.val < o := by sorry

theorem selected (i : Fin l) (j : Fin w) :
    select (o*w) (s*w) (finProdFinEquiv (i,j)).val ↔ active o s i := by sorry

theorem saved (ha : 2 ≤ a) (o s : ℕ) (k : Fin (l+1)) (x : Word k.val a)
    (i : Fin (l*bits a)) :
    letters ha k (fill ha (split o s k.val a x).1) i =
      if select (o*bits a) (s*bits a) i.val then false else letters ha k x i := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Maps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The forward map sends the matrix and a slice to the tensor port. The reverse map restores the original positions and drops the redundant local clock. -/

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

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

def openMap (hw : 0 < w) (hi : 0 < i) (hn : 0 < n) (hm : 0 < m)
    (hz : z+m ≤ n) (P : BinaryMap i j) :
    BinaryMap (w+(i+n)) ((i+n)+(w+(j+m))) :=
  let body := BinaryMap.snd w (Nat.add_pos_left hi n)
  let key := (BinaryMap.fst hi n).comp body
  let word := (BinaryMap.snd i hn).comp body
  (key.pair ((blank hn z m).comp word)).pair
    ((BinaryMap.fst hw (i+n)).pair ((P.comp key).pair ((BinaryMap.slice hm z hz).comp word)))

def shutMap (hw : 0 < w) (hi : 0 < i) (hn : 0 < n) (hm : 0 < m) (z j : ℕ) :
    BinaryMap ((i+n)+(w+(j+m))) (w+(i+n)) :=
  let body := BinaryMap.fst (Nat.add_pos_left hi n) (w+(j+m))
  let call := BinaryMap.snd (i+n) (Nat.add_pos_left hw (j+m))
  let key := (BinaryMap.fst hi n).comp body
  let word := (BinaryMap.snd i hn).comp body
  let mat := (BinaryMap.fst hw (j+m)).comp call
  let part := (BinaryMap.snd j hm).comp ((BinaryMap.snd w (Nat.add_pos_right j hm)).comp call)
  mat.pair (key.pair ((merge hn z m).comp (word.pair part)))

theorem open_fee (hw : 0 < w) (hi : 0 < i) (hn : 0 < n) (hm : 0 < m)
    (hz : z+m ≤ n) (P : BinaryMap i j) :
    (openMap hw hi hn hm hz P).count = 2+P.count := by sorry

theorem shut_fee (hw : 0 < w) (hi : 0 < i) (hn : 0 < n) (hm : 0 < m) (z j : ℕ) :
    (shutMap hw hi hn hm z j).count = 0 := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate counts and space used by both directions of symmetrization -/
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

theorem msCharge_mono (n q : ℕ) (hd : a ≤ d) :
    cosetFrontScale n a q ≤ cosetFrontScale n d q := by sorry

theorem msCharge_base (n d q : ℕ) :
    digitLength n d ≤ cosetFrontScale n d q := by sorry

theorem msShift_fee (hn : 2≤n) :
    (msShift hn).length ≤ 12*2 + packedMiddleWidth n 2 + 2*W n := by sorry

theorem msBody_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    msBodyWidth n d q + (msBody hn d q).length ≤
      10000000000 * cosetFrontScale n d (2*q) := by sorry

theorem msAll_bound (n : ℕ) (hd : 2≤d) (q : ℕ) :
    msShuffleWidth n d q + (msAll n d q).length ≤
      10000000000 * cosetFrontScale n d (2*q) := by sorry

theorem msShuffle_bound (hn : 1≤n) (hd : 2≤d) (q : ℕ) :
    msShuffleWidth n d q + (msShuffle hn hd q).length ≤
      10000000000 * cosetFrontScale n d (2*q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The local word contains exactly the letters in its occupied interval, followed by zero letters. -/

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

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

open SchurFront (zeroWord)

theorem hit (ho : o+s ≤ l) (i : Fin s) : o+i.val < l := by sorry

theorem read_letter (ha : 2 ≤ a) (ho : o+s ≤ l) (k : Fin (l+1)) (x : Word k.val a)
    (i : Fin s) :
    zeroWord ha (localLength o s k.val) (split o s k.val a x).2 i =
      zeroWord ha k x ⟨o+i.val,hit ho i⟩ := by sorry

theorem read_bits (ha : 2 ≤ a) (ho : o+s ≤ l) (k : Fin (l+1)) (x : Word k.val a)
    (u : Fin (s*bits a)) (v : Fin (l*bits a))
    (hv : v.val=o*bits a+u.val) :
    letters ha (localLength o s k.val) (split o s k.val a x).2 u = letters ha k x v := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Maps Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reversible map retains the original length and returns the chosen block to its prescribed location. -/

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

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

variable {hw : 0 < w} {hi : 0 < i} {hn : 0 < n} {hm : 0 < m}
    {hz : z+m ≤ n} {P : BinaryMap i j}
    {K : Bits i} {J : Bits j} {A : Bits w} {X Y : Bits n} {V : Bits m}

theorem open_run (hp : ComputesBits P K J) (hb : ComputesBits (blank hn z m) X Y)
    (hs : ComputesBits (BinaryMap.slice hm z hz) X V) :
    ComputesBits (openMap hw hi hn hm hz P)
      (join A (join K X)) (join (join K Y) (join A (join J V))) := by sorry

theorem shut_run (hx : ComputesBits (merge hn z m) (join Y V) X) :
    ComputesBits (shutMap hw hi hn hm z j)
      (join (join K Y) (join A (join J V))) (join A (join K X)) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Maps TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniformity of the extraction and reinsertion circuits under arbitrary binary parameters. -/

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

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

variable {hw : ∀ q, 0 < P q} {hi : ∀ q, 0 < A q} {hn : ∀ q, 0 < L q} {hm : ∀ q, 0 < S q}
    {hz : ∀ q, O q+S q ≤ L q} {F : ∀ q, BinaryMap (A q) (R q)}

theorem open_print (hp : Fast P) (hl : Fast L) (hs : Fast S) (ho : Fast O)
    (hf : WordPrinted F) :
    WordPrinted (fun q => openMap (hw q) (hi q) (hn q) (hm q) (hz q) (F q)) := by sorry

theorem shut_print (hp : Fast P) (ha : Fast A) (hl : Fast L)
    (hs : Fast S) (ho : Fast O) (hr : Fast R) :
    WordPrinted (fun q => shutMap (hw q) (hi q) (hn q) (hm q) (O q) (R q)) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent error on arbitrary retained binary headers -/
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

variable {I : Type} [Fintype I]

theorem msJoint (hd : 2≤d) (hq : 0<q) (r : I → Bits t) (hr : Function.Injective r)
    (ψ : I → Row n d) {b : ℝ} (hb : 0≤b) (hn : ∑ i, ‖ψ i‖^2 ≤ b^2) :
    ‖run (carry t (msAll n d q))
      (ReachPad (Nat.add_le_add_left (msAll_fit n d q) t)
        (SchurControl.store r (fun i => msStart (ψ i)))) -
     ReachPad (Nat.add_le_add_left (msAll_fit n d q) t)
       (SchurControl.store r (fun i => msFinish (ψ i)))‖ ≤ 1/(q:ℝ)*b := by sorry

theorem msJoint_rows (hd : 2≤d) (hq : 0<q) (r : I → Bits t) (hr : Function.Injective r)
    (ψ : I → Row n d) (hn : ∑ i, ‖ψ i‖^2 ≤ 1) :
    ‖run (carry t (msAll n d q))
      (ReachPad (Nat.add_le_add_left (msAll_fit n d q) t)
        (∑ i, ∑ μ, ψ i μ • ket (join (r i) (msRaw μ.val)))) -
     ReachPad (Nat.add_le_add_left (msAll_fit n d q) t)
        (∑ i, ∑ x, symmetric n (Fin d) (ψ i) x • ket (join (r i) (msRaw x)))‖ ≤ 1/(q:ℝ) := by sorry

end FourierSchur.SmallUniform

end
end
