import FourierSchur.TensorPowers.SegmentStage
import FourierSchur.TensorPowers.Bill
import FourierSchur.Uniformity.PositiveVariableMiddleFigureOrder

-- Main Tensor Action
section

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
    acts l p d ha (program U l a p q D S) (4*(1/(q:ℝ))+(2*η+ε)) := by
  have he := occupation (δ:=2*(1/(q:ℝ))) hη hd hs (by positivity)
    (fun v => (pvBypass_action (NeZero.pos l) ha hq hU v).1)
  exact acts_mono he (by linarith)

open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)

theorem program_valid [NeZero (a^2)] (hU : pvOracle U) (hq : 10 ≤ q) (hη : 0 ≤ η)
    (hd : countAction (a^2) ha D η)
    (hs : shearAction (a^2) (fractionAt d+3) (fractionAt d) ha S ε) :
    Valid ha d (program U (a^2) a (fractionAt d+3) q D S) (4*(1/(q:ℝ))+(2*η+ε)) :=
  valid (program_acts hU hq hη hd hs)

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Order
section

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

theorem msOrderFit (n q : ℕ) : W n ≤ msOrderWidth n q :=
  (msShiftOut n).trans (Nat.le_add_left ..)

theorem msPadZeros (h : i≤N) : ReachPad h (ket (zeros i)) = ket (zeros N) := by
  rw [ReachPad_ket]
  apply congrArg ket
  funext j
  simp [zeros]

theorem msOrder_run (hn : 2≤n) (hq : 0<q) :
    ‖run (msOrder hn q) (ReachPad (msOrderFit n q) (ket (zeros (W n)))) -
      ReachPad (msOrderFit n q) (msPerm n)‖ ≤ 1/(q:ℝ) := by
  have hp := msPoint_norm n
  have hh := cosetFront_run hn (by decide : 2≤2) hq (msUnit (msPoint n) hp)
  rw [msMiddle_eq] at hh
  erw [← msFinish_eq (msPoint n) hp,msPoint_input] at hh
  have hx : ‖run (msShift hn) (ReachPad (msShiftIn n) (msMiddle (msPoint n))) -
      ReachPad (msShiftOut n) (msPerm n)‖ ≤ (0:ℝ) := by
    rw [msShift_point,sub_self,norm_zero]
  have h := pvTie_error ((cosetFrontIn n 2 q).trans (Nat.le_add_right ..))
    (msOrderFit n q) hh hx
  rw [add_zero,ReachPad_comp,msPadZeros] at h
  rw [msPadZeros]
  exact h

theorem msOrderWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun j => msOrderWidth (f j) (g j)) :=
  nplus (cosetFrontWidth_fast hf (fast_const 2) hg) (msShiftWidth_fast hf)

theorem msOrder_print (hf : Fast f) (hg : Fast g) (hn : ∀ i, 2≤f i) :
    Uniform parameters (fun j => msOrderWidth (f j) (g j)) (fun j => msOrder (hn j) (g j)) :=
  pvTie_print (cosetFront_print hf (fast_const 2) hg hn (fun _ => by decide)) (msShift_print hf hn)

def msKeys (n d : ℕ) (μ : Contents n d) : Bits (digitLength n d) := msRaw μ.val

theorem msKeys_inj (n d : ℕ) : Function.Injective (msKeys n d) :=
  fun _ _ e => Subtype.ext (congrArg Packed.data (BitCircuit.Encoding.inj e))

theorem msBefore (ψ : Row n d) :
    SchurControl.store (msKeys n d) (fun μ => ψ μ • ket (zeros (W n))) =
      ReachPad (Nat.le_add_right (digitLength n d) (W n)) (msStart ψ) := by
  simp only [ReachPad_add,SchurControl.store,msStart,map_sum,map_smul,slot_ket,
    pack_turn,NandCompiler.clean_ket]
  rfl

theorem msAfter (ψ : Row n d) :
    SchurControl.store (msKeys n d) (fun μ => ψ μ • msPerm n) = msMiddle ψ := by
  simp only [SchurControl.store,msPerm,msMiddle,map_smul,map_sum,slot_ket,pack_turn]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Relative
section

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
    pvBypassWithin n hd ε (pvSelect t A D) := by
  cases t
  · exact hD rfl
  · exact hA rfl

theorem pvBypassWithin_tiny {hd : 2≤d} {C : Circuit N} (hδ : 0≤δ)
    (h : pvBypassAt n hd q C) : pvBypassWithin n hd (2*(δ+1/(q:ℝ))) C := by
  obtain ⟨hi,ho,h⟩ := h
  have he : 2*(1/(q:ℝ)) ≤ 2*(δ+1/(q:ℝ)) := by linarith
  exact ⟨hi,ho,fun x => ⟨(h x).1.trans he,(h x).2.trans he⟩⟩

theorem pvBypassWithin_of {hn : 2≤n} {hd : 2≤d} {C : Circuit N}
    (h : pvEncodingAction hn hd ε C) : pvBypassWithin n hd ε C := h

theorem pvBypassWithin_run (hd : 2≤d) (hq : 10≤q) (hδ : 0≤δ)
    (hu : 2≤n → pvShort n d (U (n,d,3*q)) δ) :
    pvBypassWithin n hd (2*(δ+1/(q:ℝ))) (pvBypass U (n,d,q)) := by
  refine pvBypassWithin_select hd _ (pvIsTiny (n,d,q)) (pvTinyEncoder (le_max_left 2 d))
    (pvEncoderProgram U (n,d,q)) ?_ ?_
  · exact fun ht => pvBypassWithin_tiny hδ (pvBypassAt_tiny hd q (of_decide_eq_true ht))
  · intro ht
    have hn : 2≤n := Nat.le_of_not_gt (of_decide_eq_false ht)
    have hc := pvEncoderProgram_relative hn hd hq hδ (hu hn)
    exact pvBypassWithin_of hc

theorem pvBypass_relative (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) (hδ : 0≤δ)
    (hu : 2≤n → pvShort n d (U (n,d,3*q)) δ) (x : VariableInput n d) :
    ‖run (pvBypass U (n,d,q)) (ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)‖ ≤ 2*(δ+1/(q:ℝ)) ∧
    ‖run (dagger (pvBypass U (n,d,q))) (ReachPad (pvBypass_fit B hn hd hq).2 (pvEncoded hd x)) -
      ReachPad (pvBypass_fit B hn hd hq).1 (pvSource hd x)‖ ≤ 2*(δ+1/(q:ℝ)) := by
  obtain ⟨_,_,h⟩ := pvBypassWithin_run (n:=n) hd hq hδ hu
  exact h x

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Carried
section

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
    ∑ i, ‖run C (ReachPad hi (x i)) - ReachPad hi (y i)‖^2 := by
  let err (i : X) := run C (ReachPad hi (x i)) - ReachPad hi (y i)
  have he :
      run (carry t C) (ReachPad (Nat.add_le_add_left hi t) (controlled f x (fun _ => 1))) -
        ReachPad (Nat.add_le_add_left hi t) (controlled f y (fun _ => 1)) =
      controlled f err (fun _ => 1) := by
    simp only [controlled,one_smul,map_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Reach.pad_front hi,Reach.pad_front hi,carry,slot_run]
    simp only [err,map_sub]
  rw [he,TensorCall.controlled_norm f hf]
  simp [err]

theorem carried {ha : 2 ≤ a} {T : Circuit N} (hi : port s a p ≤ N)
    (h : acts s p d ha T ε) (hε : 0 ≤ ε) (o : ℕ) (x : Input l a p d) :
    ‖run (carry (pvSourceSpan l a) T)
      (ReachPad (Nat.add_le_add_left hi _) (separated ha o s (stage o x).val)) -
        ReachPad (Nat.add_le_add_left hi _) (separated ha o s (stage (o+s) x).val)‖ ≤ ε := by
  apply (sq_le_sq₀ (norm_nonneg _) hε).mp
  rw [separated,separated,carried_defect _ (tag_inj ha)]
  have hm : (∑ z : Fiber l a o s, weight2 (slice (stage o x).val z)) = 1 :=
    (slice_mass _).trans (stage o x).property.1
  calc
    _ ≤ ∑ z : Fiber l a o s, ε^2 * weight2 (slice (stage o x).val z) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← next_slice]
      exact weighted hi h _ fun H hH =>
        (stage o x).property.2 H (fun hz => hH (slice_zero hz z))
    _ = _ := by rw [← Finset.mul_sum,hm,mul_one]

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Window
section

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
    ComputesBits (blank hn z m) x y := by
  intro v hx hv i
  have hz := (firstPair_run hv).1
  change v (blankPort n z m i.val) = _
  rw [h,blankPort]
  split
  · exact hz
  exact reads_seq hx i

theorem take_run (hm : 0 < m) (hz : z+m ≤ n) {x : Bits n} {y : Bits m}
    (h : ∀ i, y i = x ⟨z+i.val,by omega⟩) :
    ComputesBits (BinaryMap.slice hm z hz) x y :=
  ComputesBits.wiring _ _ (fun i => (h i).symm)

theorem merge_run (hn : 0 < n) {x y : Bits n} {u : Bits m}
    (h : ∀ i, x i = if select z m i.val then false else y i)
    (h' : ∀ i : Fin n, ∀ j : Fin m, i.val=z+j.val → u j = y i) :
    ComputesBits (merge hn z m) (join x u) y := by
  unfold merge
  refine ComputesBits.wiring _ _ fun i => ?_
  by_cases hv : select z m i.val
  · let j : Fin m := ⟨i.val-z,by unfold select at hv;omega⟩
    have h₁ : i.val=z+j.val := (Nat.add_sub_of_le hv.1).symm
    have hr : ∀ t : Fin (n+m), t.val = mergePort n z m i.val → join x u t = y i := by
      intro t ht
      have he : t = right n m j := Fin.ext (ht.trans (if_pos hv))
      rw [he,join_right]
      exact h' i j h₁
    exact hr _ rfl
  · have hl : ∀ t : Fin (n+m), t.val = mergePort n z m i.val → join x u t = y i := by
      intro t ht
      have he : t = left n m i := Fin.ext (ht.trans (if_neg hv))
      rw [he,join_left,h,if_neg hv]
    exact hl _ rfl

end Segment

end FourierSchur.MainTensor

end
end

-- Main Horner Frame Result
section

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
    MainTensor.shearAction L p d ha (framed ha L C) ε := by
  have hfit : MainShear.visible L a p ≤ frameWidth L a p κ t b :=
    MainTensor.frame_room (n:=innerSpan L a p κ t b) (leftFit L a p κ t b)
  refine ⟨hfit,fun w => ?_⟩
  have hs := exposed_action ha hL C (state ha w.weight w.src) (state ha w.weight w.dst) (hc w)
  rw [exposed_eq,exposed_eq] at hs
  unfold framed frameGate
  unfold layout at hs
  exact hs

end FourierSchur.MainHorner

end
end

-- Small Uniform Chronology Multiset Body
section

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

theorem msCarryIn (n d q : ℕ) : digitLength n d ≤ msCarryWidth n d q := Nat.le_add_right ..
theorem msCarryOut (n d q : ℕ) : packedMiddleWidth n d ≤ msCarryWidth n d q :=
  Nat.add_le_add_left (msOrderFit n q) (digitLength n d)

theorem msCarry_run (hn : 2≤n) (hq : 0<q) (ψ : Row n d) :
    ‖run (msCarry hn d q) (ReachPad (msCarryIn n d q) (msStart ψ)) -
      ReachPad (msCarryOut n d q) (msMiddle ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by
  have h := SchurControl.difference (msOrderFit n q) (msKeys n d) (msKeys_inj n d)
    (fun μ => ψ μ • ket (zeros (W n))) (fun μ => ψ μ • msPerm n) (msOrder hn q)
  rw [msBefore,msAfter,ReachPad_comp] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 1/q*‖ψ‖)).mp
  refine h.trans_le ?_
  rw [mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [← mul_pow,map_smul,map_smul,map_smul,← smul_sub,norm_smul,mul_comm ‖ψ μ‖]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (msOrder_run hn hq) (norm_nonneg _)) 2

abbrev msBodyWidth (n d q : ℕ) := msCarryWidth n d (2*q) + cosetFrontWidth n d (2*q)

def msBody (hn : 2≤n) (d q : ℕ) : Circuit (msBodyWidth n d q) :=
  pvTie (msCarry hn d (2*q)) (dagger (cosetFront n d (2*q)))

theorem msBody_fit (n d q : ℕ) : digitLength n d ≤ msBodyWidth n d q :=
  (msCarryIn n d (2*q)).trans (Nat.le_add_right ..)

theorem msBody_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msBody hn d q) (ReachPad (msBody_fit n d q) (msStart ψ)) -
      ReachPad (msBody_fit n d q) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by
  have hq' : 0<2*q := by omega
  have hu := msCarry_run hn hq' ψ
  have hv := msErase hn hd hq' ψ
  have hh := pvTie_error (msBody_fit n d q) (msBody_fit n d q) hu hv
  refine hh.trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem msBodyWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun j => msBodyWidth (f j) (g j) (h j)) := by
  have hq := nprod (fast_const 2) hh
  exact nplus (nplus (digitLength_fast hf hg) (msOrderWidth_fast hf hq))
    (cosetFrontWidth_fast hf hg hq)

theorem msBody_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msBodyWidth (f j) (g j) (h j))
      (fun j => msBody (hn j) (g j) (h j)) := by
  have hq := nprod (fast_const 2) hh
  exact pvTie_print (carry_uniform (msOrder_print hf hq hn) (digitLength_fast hf hg))
    (cosetFront_reverse_print hf hg hq hn hd)

end FourierSchur.SmallUniform

end
end

-- Main Tensor Relative
section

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
      ((multiplicity l:ℝ)*δ + (4*(1/(q:ℝ))+2*η+ε)) := by
  let e := if l < 2 then 0 else δ
  have hzero : 0 ≤ e := by unfold e; split <;> simp [hδ]
  have ht : 2 ≤ l → pvShort l a (U (l,a,3*q)) e := by
    intro h
    rw [show e = δ from if_neg (not_lt.mpr h)]
    exact hu h
  have he := occupation (δ:=2*(e+1/(q:ℝ))) hη hd hs (by positivity)
    (fun v => (pvBypass_relative (NeZero.pos l) ha hq hzero ht v).1)
  apply acts_mono he
  unfold multiplicity e
  split <;> norm_num <;> linarith

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Window TM
section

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
    Fast (fun q => if select (O q) (S q) (I q) then X q else I q) := by
  have h : (fun q => if select (O q) (S q) (I q) then X q else I q) =
      (fun q => if I q < O q then I q else if I q < O q + S q then X q else I q) := by
    funext q
    unfold select
    split_ifs <;> omega
  rw [h]
  exact A2TM.choose (p:=fun q => I q < O q) (nat_lt.comp (hi.pair hz)) hi
    (A2TM.choose (p:=fun q => I q < O q+S q) (nat_lt.comp (hi.pair (nplus hz hm))) hx hi)

theorem blank_print (hL : Fast L) (hz : Fast O) (hm : Fast S) (hn : ∀ q, 0 < L q) :
    WordPrinted (fun q => blank (hn q) (O q) (S q)) := by
  have hu := TMPair.unpair.fst
  refine ⟨hL,hL,fast_const 2,firstPair_fast,?_⟩
  intro i hi
  exact tap_fast (hz.comp hu) (hm.comp hu) hi (hL.comp hu)

theorem merge_print (hL : Fast L) (hz : Fast O) (hm : Fast S) (hn : ∀ q, 0 < L q) :
    WordPrinted (fun q => merge (hn q) (O q) (S q)) := by
  have hu := TMPair.unpair.fst
  refine ⟨nplus hL hm,hL,fast_const 0,firstPair_fast,?_⟩
  intro i hi
  exact tap_fast (hz.comp hu) (hm.comp hu) hi
    (nplus (hL.comp hu) (nat_sub.comp (hi.pair (hz.comp hu))))

end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset
section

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

theorem msAll_fit (n d q : ℕ) : digitLength n d ≤ msShuffleWidth n d q := by
  by_cases h : n<2
  · simp only [msShuffleWidth,pvSelectWidth,decide_eq_true_eq,if_pos h]
    exact le_rfl
  · simp only [msShuffleWidth,pvSelectWidth,decide_eq_true_eq,if_neg h,max_eq_right (Nat.le_of_not_gt h)]
    exact msBody_fit _ _ _

theorem msShuffle_fit (_hn : 1≤n) (_hd : 2≤d) (q : ℕ) :
    digitLength n d ≤ msShuffleWidth n d q := msAll_fit n d q

theorem msShuffleWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun j => msShuffleWidth (f j) (g j) (h j)) :=
  (nat_lt.comp (hf.pair (fast_const 2))).branch (digitLength_fast hf hg)
    (msBodyWidth_fast (max_fast (fast_const 2) hf) hg hh)

theorem msEmpty_print (hf : Fast f) : Uniform parameters f (fun _ => []) := by
  have h : Poly (fun t : Tape => unsigned (f (TMParse.number t))) :=
    TMPlaceCore.fast_unsigned.comp (hf.comp TMParse.number_fast)
  apply (uniform_iff _ _).mpr
  refine ⟨fun t => unsigned (f t.1),?_,fun t => ⟨[],.nil,by simp⟩⟩
  have ht := h.apply (query_bound parameters (width:=f) (fun _ => []))
  simpa only [query_eq,TMParse.number_unsigned] using ht

theorem msAll_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msShuffleWidth (f j) (g j) (h j))
      (fun j => msAll (f j) (g j) (h j)) :=
  pvSelect_uniform (nat_lt.comp (hf.pair (fast_const 2)))
    (msEmpty_print (digitLength_fast hf hg))
    (msBody_print (max_fast (fast_const 2) hf) hg hh (fun j => le_max_left 2 (f j)) hd)

theorem msShuffle_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 1≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msShuffleWidth (f j) (g j) (h j))
      (fun j => msShuffle (hn j) (hd j) (h j)) := msAll_print hf hg hh hd

theorem msShuffle_reverse_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ j, 1≤f j) (hd : ∀ j, 2≤g j) :
    Uniform parameters (fun j => msShuffleWidth (f j) (g j) (h j))
      (fun j => dagger (msShuffle (hn j) (hd j) (h j))) :=
  TMAdjoint.uniform_dagger (msShuffle_print hf hg hh hn hd)

def msActs (ψ : Row n d) (q : ℕ) (C : Circuit N) :=
  ∃ h : digitLength n d ≤ N, ‖run C (ReachPad h (msStart ψ)) -
    ReachPad h (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖

theorem msActs_select (ψ : Row n d) (q : ℕ) (t : Bool) (A : Circuit k) (D : Circuit m)
    (hA : t=true → msActs ψ q A) (hD : t=false → msActs ψ q D) :
    msActs ψ q (pvSelect t A D) := by
  cases t
  · exact hD rfl
  · exact hA rfl

theorem msAll_acts (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    msActs ψ q (msAll n d q) := by
  refine msActs_select ψ q (decide (n<2)) ([] : Circuit (digitLength n d))
    (msBody (le_max_left 2 n) d q) ?_ ?_
  · intro ht
    refine ⟨le_rfl,?_⟩
    rw [msTiny_eq (Nat.le_of_lt_succ (of_decide_eq_true ht))]
    change ‖ReachPad le_rfl (msFinish ψ) - ReachPad le_rfl (msFinish ψ)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  · intro ht
    have h : ∀ m (hm : 2≤m), m=n → msActs ψ q (msBody hm d q) := by
      rintro m hm rfl
      exact ⟨msBody_fit ..,msBody_run hm hd hq ψ⟩
    exact h _ _ (max_eq_right (Nat.le_of_not_gt (of_decide_eq_false ht)))

theorem msAll_run (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msAll n d q) (ReachPad (msAll_fit n d q) (msStart ψ)) -
      ReachPad (msAll_fit n d q) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by
  obtain ⟨_,h⟩ := msAll_acts hd hq ψ
  exact h

theorem msShuffle_run (hn : 1≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (msShuffle hn hd q) (ReachPad (msShuffle_fit hn hd q) (msStart ψ)) -
      ReachPad (msShuffle_fit hn hd q) (msFinish ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ :=
  msAll_run hd hq ψ

theorem msAll_reverse (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (dagger (msAll n d q)) (ReachPad (msAll_fit n d q) (msFinish ψ)) -
      ReachPad (msAll_fit n d q) (msStart ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ := by
  rw [run_dagger,← (run (msAll n d q)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  exact msAll_run hd hq ψ

theorem msShuffle_reverse (hn : 1≤n) (hd : 2≤d) (hq : 0<q) (ψ : Row n d) :
    ‖run (dagger (msShuffle hn hd q)) (ReachPad (msShuffle_fit hn hd q) (msFinish ψ)) -
      ReachPad (msShuffle_fit hn hd q) (msStart ψ)‖ ≤ 1/(q:ℝ)*‖ψ‖ :=
  msAll_reverse hd hq ψ

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Letters
section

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
    letters ha k x (finProdFinEquiv (i,j)) = code (zeroWord ha k x i) j :=
  pack_bit _ _ _

theorem zero_bit (ha : 2 ≤ a) (j : Fin (bits a)) :
    code (⟨0,by omega⟩ : Fin a) j = false := by
  change (BitVec.ofNat (bits a) 0).getLsbD j.val = false
  simp

theorem pair_index (i : Fin l) (j : Fin w) :
    (finProdFinEquiv (i,j)).val = j.val+w*i.val := rfl

theorem row_lt (i : Fin l) (j : Fin w) (o : ℕ) :
    (finProdFinEquiv (i,j)).val < o*w ↔ i.val < o := by
  rw [pair_index]
  constructor
  · intro h
    by_contra! hl
    have hm := Nat.mul_le_mul_left w hl
    rw [mul_comm o w] at h
    omega
  · intro h
    have hm := Nat.mul_le_mul_left w (show i.val+1 ≤ o from h)
    rw [Nat.mul_succ] at hm
    rw [mul_comm o w]
    omega

theorem selected (i : Fin l) (j : Fin w) :
    select (o*w) (s*w) (finProdFinEquiv (i,j)).val ↔ active o s i := by
  rw [select,← Nat.add_mul,← not_lt,row_lt,row_lt,not_lt]
  rfl

theorem saved (ha : 2 ≤ a) (o s : ℕ) (k : Fin (l+1)) (x : Word k.val a)
    (i : Fin (l*bits a)) :
    letters ha k (fill ha (split o s k.val a x).1) i =
      if select (o*bits a) (s*bits a) i.val then false else letters ha k x i := by
  obtain ⟨⟨j,t⟩,rfl⟩ :=
    (finProdFinEquiv : Fin l × Fin (bits a) ≃ Fin (l*bits a)).surjective i
  rw [letter_at,letter_at,if_congr (selected j t) rfl rfl]
  by_cases hi : j.val < k.val
  · simp only [zeroWord,dif_pos hi,fill]
    by_cases hv : active o s j
    · have hv' : active o s (⟨j.val,hi⟩ : Fin k.val) := hv
      rw [if_pos hv,dif_pos hv']
      exact zero_bit ha t
    · have hv' : ¬active o s (⟨j.val,hi⟩ : Fin k.val) := hv
      rw [if_neg hv,dif_neg hv']
      rfl
  · simp only [zeroWord,dif_neg hi]
    split
    · exact zero_bit ha t
    · rfl

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Maps
section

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
    (openMap hw hi hn hm hz P).count = 2+P.count := by
  change (0+2)+(0+(0+P.count+0)) = _
  omega

theorem shut_fee (hw : 0 < w) (hi : 0 < i) (hn : 0 < n) (hm : 0 < m) (z j : ℕ) :
    (shutMap hw hi hn hm z j).count = 0 := rfl

end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Cost
section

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
    cosetFrontScale n a q ≤ cosetFrontScale n d q := by
  have h : digits a ≤ digits d := Nat.clog_mono_right 2 (Nat.succ_le_succ hd)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n
    (Nat.add_le_add_right (Nat.add_le_add_right h _) _))

theorem msCharge_base (n d q : ℕ) :
    digitLength n d ≤ cosetFrontScale n d q := by
  have h : bits d ≤ digits d := Nat.clog_mono_right 2 (Nat.le_succ d)
  have hh : 1 ≤ (digits n + digits q + 1)^4 :=
    Nat.one_le_pow 4 _ (Nat.succ_pos _)
  change n * bits d ≤ n * (digits d+digits n+1) * (digits n+digits q+1)^4
  exact (Nat.mul_le_mul_left n (show bits d ≤ digits d+digits n+1 by omega)).trans
    (Nat.le_mul_of_pos_right _ hh)

theorem msShift_fee (hn : 2≤n) :
    (msShift hn).length ≤ 12*2 + packedMiddleWidth n 2 + 2*W n :=
  codec_fee (msShiftMap hn) (msPrepend hn)

theorem msBody_bound (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    msBodyWidth n d q + (msBody hn d q).length ≤
      10000000000 * cosetFrontScale n d (2*q) := by
  have ha := cosetFront_bound hn hd (2*q)
  have hb := cosetFront_bound hn (by decide : 2≤2) (2*q)
  have hc := msCharge_mono n (2*q) hd
  have hx := msCharge_base n d (2*q)
  have hs := msShift_fee hn
  have ht := cosetFrontOut n 2 (2*q)
  have hw : W n ≤ packedMiddleWidth n 2 := Nat.le_add_left ..
  have hp := cosetDigit_pos hn hd
  unfold msBody msBodyWidth msCarryWidth msCarry msOrder msOrderWidth msShiftWidth
  rw [pvTie_length,SchurControl.length,pvDagger_length,pvTie_length]
  omega

theorem msAll_bound (n : ℕ) (hd : 2≤d) (q : ℕ) :
    msShuffleWidth n d q + (msAll n d q).length ≤
      10000000000 * cosetFrontScale n d (2*q) := by
  refine pvCostAt_select _ (decide (n<2)) ([] : Circuit (digitLength n d))
    (msBody (le_max_left 2 n) d q) ?_ ?_
  · intro _
    change digitLength n d+0 ≤ _
    have := msCharge_base n d (2*q)
    omega
  · intro ht
    have h : ∀ m (hm : 2≤m), m=n →
        pvCostAt (10000000000*cosetFrontScale n d (2*q)) (msBody hm d q) := by
      rintro m hm rfl
      exact msBody_bound hm hd q
    exact h _ _ (max_eq_right (Nat.le_of_not_gt (of_decide_eq_false ht)))

theorem msShuffle_bound (hn : 1≤n) (hd : 2≤d) (q : ℕ) :
    msShuffleWidth n d q + (msShuffle hn hd q).length ≤
      10000000000 * cosetFrontScale n d (2*q) := msAll_bound n hd q

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Read
section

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

theorem hit (ho : o+s ≤ l) (i : Fin s) : o+i.val < l := by omega

theorem read_letter (ha : 2 ≤ a) (ho : o+s ≤ l) (k : Fin (l+1)) (x : Word k.val a)
    (i : Fin s) :
    zeroWord ha (localLength o s k.val) (split o s k.val a x).2 i =
      zeroWord ha k x ⟨o+i.val,hit ho i⟩ := by
  have hr : i.val < (localLength o s k.val).val ↔ o + i.val < k.val := by
    change i.val < min (k.val-o) s ↔ _
    omega
  by_cases h : i.val < (localLength o s k.val).val
  · rw [zeroWord,zeroWord,dif_pos h,dif_pos (hr.mp h)]
    rfl
  · rw [zeroWord,zeroWord,dif_neg h,dif_neg (mt hr.mpr h)]

theorem read_bits (ha : 2 ≤ a) (ho : o+s ≤ l) (k : Fin (l+1)) (x : Word k.val a)
    (u : Fin (s*bits a)) (v : Fin (l*bits a))
    (hv : v.val=o*bits a+u.val) :
    letters ha (localLength o s k.val) (split o s k.val a x).2 u = letters ha k x v := by
  obtain ⟨⟨i,t⟩,rfl⟩ := (finProdFinEquiv : Fin s × Fin (bits a) ≃ Fin (s*bits a)).surjective u
  have he : v = finProdFinEquiv (⟨o+i.val,hit ho i⟩,t) := by
    apply Fin.ext
    rw [hv,pair_index,pair_index]
    ring
  rw [he,letter_at,letter_at,read_letter ha ho]

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Maps Run
section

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
      (join A (join K X)) (join (join K Y) (join A (join J V))) := by
  have body := ComputesBits.snd (Nat.add_pos_left hi n) A (join K X)
  have key := (ComputesBits.fst hi K X).comp body
  have word := (ComputesBits.snd hn K X).comp body
  exact (key.pair (hb.comp word)).pair
    ((ComputesBits.fst hw A (join K X)).pair ((hp.comp key).pair (hs.comp word)))

theorem shut_run (hx : ComputesBits (merge hn z m) (join Y V) X) :
    ComputesBits (shutMap hw hi hn hm z j)
      (join (join K Y) (join A (join J V))) (join A (join K X)) := by
  have body := ComputesBits.fst (Nat.add_pos_left hi n) (join K Y) (join A (join J V))
  have call := ComputesBits.snd (Nat.add_pos_left hw _) (join K Y) (join A (join J V))
  have key := (ComputesBits.fst hi K Y).comp body
  have word := (ComputesBits.snd hn K Y).comp body
  have mat := (ComputesBits.fst hw A (join J V)).comp call
  have part := (ComputesBits.snd hm J V).comp
    ((ComputesBits.snd (Nat.add_pos_right j hm) A (join J V)).comp call)
  exact mat.pair (key.pair (hx.comp (word.pair part)))

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Maps TM
section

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
    WordPrinted (fun q => openMap (hw q) (hi q) (hn q) (hm q) (hz q) (F q)) := by
  have ha := hf.input
  have body := WordPrinted.snd hp (nplus ha hl) (fun q => Nat.add_pos_left (hi q) _)
  have key := (WordPrinted.fst ha hl hi).comp body
  have word := (WordPrinted.snd ha hl hn).comp body
  have cut : WordPrinted (fun q => BinaryMap.slice (hm q) (O q) (hz q)) :=
    ⟨hl,hs,BinaryPrinted.slice hm hz ho⟩
  exact (key.pair ((blank_print hl ho hs hn).comp word)).pair
    ((WordPrinted.fst hp (nplus ha hl) hw).pair ((hf.comp key).pair (cut.comp word)))

theorem shut_print (hp : Fast P) (ha : Fast A) (hl : Fast L)
    (hs : Fast S) (ho : Fast O) (hr : Fast R) :
    WordPrinted (fun q => shutMap (hw q) (hi q) (hn q) (hm q) (O q) (R q)) := by
  have body := WordPrinted.fst (nplus ha hl) (nplus hp (nplus hr hs))
    (fun q => Nat.add_pos_left (hi q) _)
  have call := WordPrinted.snd (nplus ha hl) (nplus hp (nplus hr hs))
    (fun q => Nat.add_pos_left (hw q) _)
  have key := (WordPrinted.fst ha hl hi).comp body
  have word := (WordPrinted.snd ha hl hn).comp body
  have mat := (WordPrinted.fst hp (nplus hr hs) hw).comp call
  have part := (WordPrinted.snd hr hs hm).comp
    ((WordPrinted.snd hp (nplus hr hs) (fun q => Nat.add_pos_right _ (hm q))).comp call)
  exact mat.pair (key.pair ((merge_print hl ho hs hn).comp (word.pair part)))

end Segment

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Joint
section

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
       (SchurControl.store r (fun i => msFinish (ψ i)))‖ ≤ 1/(q:ℝ)*b := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ)≤1/q*b)).mp
  rw [SchurControl.difference (msAll_fit n d q) r hr,mul_pow]
  calc
    _ ≤ ∑ i, (1/(q:ℝ))^2 * ‖ψ i‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (msAll_run hd hq _) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

theorem msJoint_rows (hd : 2≤d) (hq : 0<q) (r : I → Bits t) (hr : Function.Injective r)
    (ψ : I → Row n d) (hn : ∑ i, ‖ψ i‖^2 ≤ 1) :
    ‖run (carry t (msAll n d q))
      (ReachPad (Nat.add_le_add_left (msAll_fit n d q) t)
        (∑ i, ∑ μ, ψ i μ • ket (join (r i) (msRaw μ.val)))) -
     ReachPad (Nat.add_le_add_left (msAll_fit n d q) t)
        (∑ i, ∑ x, symmetric n (Fin d) (ψ i) x • ket (join (r i) (msRaw x)))‖ ≤ 1/(q:ℝ) := by
  have hh := msJoint hd hq r hr ψ zero_le_one (by simpa only [one_pow] using hn)
  simp only [SchurControl.store,msStart,msFinish,map_sum,map_smul,slot_ket,pack_turn,mul_one] at hh
  simp only [map_sum,map_smul]
  exact hh

end FourierSchur.SmallUniform

end
end
