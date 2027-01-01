import FourierSchur.TensorPowers.Action
import FourierSchur.CircuitAssembly.RowRead
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.TensorPowers.SegmentStage
import FourierSchur.Uniformity.PositiveVariableMiddleTiny
import FourierSchur.Uniformity.PositiveVariableMiddleFigureOrder

-- Main Tensor Segment Route
section

/-! The same reversible codec for every retained matrix and every subword at a prescribed offset. -/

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

variable (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s))

theorem mat_pos (ha : 2 ≤ a) (hp : 0 < p) : 0 < result a p := by
  unfold result
  have : 0 < a := by omega
  positivity

theorem letters_pos (ha : 2 ≤ a) (hs : 0 < s) : 0 < s*bits a :=
  Nat.mul_pos hs (Nat.clog_pos (by decide) ha)

theorem interval (ho : o+s ≤ l) (a : ℕ) : o*bits a+s*bits a ≤ l*bits a := by
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ ho

theorem global_pos (hs : 0 < s) (ho : o+s ≤ l) : 0 < l := by omega

abbrev separate (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s)) :=
  openMap (mat_pos ha hp) (digits_pos (global_pos hs ho))
    (letters_pos ha (global_pos hs ho)) (letters_pos ha hs) (interval ho a) P

abbrev recombine (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l) :=
  shutMap (mat_pos ha hp) (digits_pos (global_pos hs ho))
    (letters_pos ha (global_pos hs ho)) (letters_pos ha hs) (o*bits a) (digits s)

abbrev room (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s)) :=
  bridgeRoom (separate hp ha hs ho P) (recombine hp ha hs ho)

def route (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s)) : Circuit (room hp ha hs ho P) :=
  codec (separate hp ha hs ho P) (recombine hp ha hs ho)

theorem ready_in : port l a p ≤ room hp ha hs ho P :=
  (Nat.le_add_right ..).trans (bridgeSpan _ _)

theorem ready_out : pvSourceSpan l a + port s a p ≤ room hp ha hs ho P :=
  (Nat.le_add_left ..).trans (bridgeSpan _ _)

def clamped (o : ℕ) (P : BinaryMap (digits l) (digits s)) : Prop :=
  ∀ k : Fin (l+1), ComputesBits P (code k) (code (localLength o s k.val))

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset Types
section

/-! # Rows of paired symbols, with a common physical header -/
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
variable {l : ℕ} {f g e h u o : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

open TensorCall (header header_injective)
open TensorPad (T tag)
open TensorBundle (scatter)
open TensorFiber (compress)
open TensorBundle (basis basis_norm)

abbrev mmDestWidth (l a : ℕ) := pvTagWidth l + digitLength l ((a+1)*a)

abbrev mmFirstWidth (l a q : ℕ) :=
  pvTagWidth l + digitLength l a + msShuffleWidth l (a+1) q

abbrev mmLastWidth (l a q : ℕ) :=
  pvTagWidth l + msShuffleWidth l ((a+1)*a) q

def mmFirst (l a q : ℕ) : Circuit (mmFirstWidth l a q) :=
  carry (pvTagWidth l+digitLength l a) (msAll l (a+1) q)

def mmLast (l a q : ℕ) : Circuit (mmLastWidth l a q) :=
  dagger (carry (pvTagWidth l) (msAll l ((a+1)*a) q))

theorem mmFirstFit (l a q : ℕ) : mbInWidth l a ≤ mmFirstWidth l a q := by
  change pvTagWidth l + (digitLength l a + digitLength l (a+1)) ≤ _
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_left (msAll_fit ..) _

theorem mmLastFit (l a q : ℕ) : mmDestWidth l a ≤ mmLastWidth l a q :=
  Nat.add_le_add_left (msAll_fit ..) _

theorem mmRouteIn (l a : ℕ) : mbInWidth l a ≤ pvTagWidth l + mbRouteWidth l a :=
  Nat.add_le_add_left ((Nat.le_add_right ..).trans (mbRoute_fit l a)) _

theorem mmRouteOut (l a : ℕ) : mmDestWidth l a ≤ pvTagWidth l + mbRouteWidth l a :=
  Nat.add_le_add_left ((Nat.le_add_left ..).trans (mbRoute_fit l a)) _

def mmWidth (l a q : ℕ) := mmFirstWidth l a q + (pvTagWidth l + mbRouteWidth l a) + mmLastWidth l a q

def mmCircuit (hl : 0<l) (ha : 2≤a) (q : ℕ) : Circuit (mmWidth l a q) :=
  pvTie (pvTie (mmFirst l a q) (mbWith (pvTagWidth l) hl ha)) (mmLast l a q)

theorem mmIn (_hl : 0<l) (_ha : 2≤a) (q : ℕ) : mbInWidth l a ≤ mmWidth l a q :=
  (mmFirstFit l a q).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem mmOut (_hl : 0<l) (_ha : 2≤a) (q : ℕ) : mmDestWidth l a ≤ mmWidth l a q :=
  (mmLastFit l a q).trans (Nat.le_add_left ..)

variable [NeZero l]

def mmHead (t : T l a) : Bits (pvTagWidth l) := code (header t.val)

def mmKey (z : T l a × TensorBundle.Data l a) : Bits (pvTagWidth l + digitLength l a) :=
  join (mmHead z.1) (msRaw z.2)

theorem mmHead_inj (l a : ℕ) [NeZero l] : Function.Injective (mmHead : T l a → Bits (pvTagWidth l)) :=
  fun _ _ h => Subtype.ext (header_injective (BitCircuit.Encoding.inj h))

theorem mmKey_inj (l a : ℕ) [NeZero l] : Function.Injective (mmKey : T l a × TensorBundle.Data l a → Bits (pvTagWidth l+digitLength l a)) := by
  intro x y e
  apply Prod.ext
  · apply mmHead_inj
    funext i
    exact (NandCompiler.join_left _ (msRaw x.2) i).symm.trans
      ((congrFun e _).trans (NandCompiler.join_left _ (msRaw y.2) i))
  · have he : msRaw x.2 = msRaw y.2 := by
      funext i
      exact (NandCompiler.join_right (mmHead x.1) _ i).symm.trans
        ((congrFun e _).trans (NandCompiler.join_right (mmHead y.1) _ i))
    exact congrArg Packed.data (BitCircuit.Encoding.inj he)

variable [NeZero a]

def mmMiddle (ha : 2≤a) (x : VariableInput l a) : Space (mbInWidth l a) :=
  ∑ t : T l a, ∑ y, ∑ w,
    symmetric l (Fin (a+1)) (basis (tag ha t) (TensorPad.f x t y)) w •
      ket (join (mmHead t) (mbRow y w))

def mmRotated (ha : 2≤a) (x : VariableInput l a) : Space (mmDestWidth l a) :=
  ∑ t : T l a, ∑ y, ∑ w,
    symmetric l (Fin (a+1)) (basis (tag ha t) (TensorPad.f x t y)) w •
      ket (join (mmHead t) (msRaw (scatter y w)))

def mmDest (ha : 2≤a) (x : VariableInput l a) : Space (mmDestWidth l a) :=
  ∑ t : T l a, ∑ μ : TensorPad.Pairs l a, TensorPayload.coeff ha x t μ •
    ket (join (code (header t.val)) (code (Packed.mk μ.val)))

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Route TM
section

/-! Uniform generation and exact wire accounting for each segment, including temporary workspace. -/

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

variable {hp : ∀ z, 0 < P z} {ha : ∀ z, 2 ≤ A z} {hs : ∀ z, 0 < S z}
    {ho : ∀ z, O z+S z ≤ L z}
    {F : ∀ z, BinaryMap (digits (L z)) (digits (S z))}

theorem source_fast (hl : Fast L) (ha : Fast A) :
    Fast (fun z => pvSourceSpan (L z) (A z)) :=
  nplus (digit_function_fast.comp hl) (digitLength_fast hl ha)

theorem port_fast (hl : Fast L) (ha : Fast A) (hp : Fast P) :
    Fast (fun z => port (L z) (A z) (P z)) :=
  nplus (result_fast ha hp) (source_fast hl ha)

theorem route_uniform (hL : Fast L) (hA : Fast A) (hP : Fast P) (hO : Fast O) (hS : Fast S)
    (hf : BinaryPrinted F) :
    let size := fun z => room (hp z) (ha z) (hs z) (ho z) (F z)
    let Q := fun z => route (hp z) (ha z) (hs z) (ho z) (F z)
    Fast size ∧ Uniform parameters size Q := by
  have h₁ := result_fast hA hP
  have h₂ := digit_function_fast.comp hL
  have h₃ := digit_function_fast.comp hS
  have h₄ := digitLength_fast hL hA
  have h₅ := digitLength_fast hS hA
  have h₆ := digitLength_fast hO hA
  have hy : WordPrinted (fun z => separate (hp z) (ha z) (hs z) (ho z) (F z)) :=
    open_print h₁ h₄ h₅ h₆ ⟨h₂,h₃,hf⟩
  have hz : WordPrinted (fun z => recombine (hp z) (ha z) (hs z) (ho z)) :=
    shut_print h₁ h₂ h₄ h₅ h₆ h₃
  exact ⟨bridgeRoom_fast hy.input hy.output hy.printed hz.printed,
    codec_print hy.input hy.output hy.printed hz.printed⟩

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Run
section

/-! The codec is correct on basis packets and coherent superpositions. Its inverse acts on both the initial and the final state. -/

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

variable (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s))

theorem route_ket (hc : clamped o P) (H : Block a p) (k : Fin (l+1)) (x : Word k.val a) :
    run (route hp ha hs ho P) (ReachPad (ready_in hp ha hs ho P) (ket (label ha H k x))) =
      ReachPad (ready_out hp ha hs ho P) (ket (output ha o s H k x)) := by
  have hb := blank_run (letters_pos ha (global_pos hs ho)) (saved ha o s k x)
  have ht := take_run (letters_pos ha hs) (interval ho a) (x:=letters ha k x)
    (y:=letters ha (localLength o s k.val) (split o s k.val a x).2)
    (fun j => read_bits ha ho k x j _ rfl)
  have hm := merge_run (letters_pos ha (global_pos hs ho)) (saved ha o s k x)
    (u:=letters ha (localLength o s k.val) (split o s k.val a x).2)
    (fun i j h => read_bits ha ho k x j i h)
  have hf : ComputesBits (separate hp ha hs ho P) (label ha H k x) (output ha o s H k x) :=
    open_run (hw:=mat_pos ha hp) (hi:=digits_pos (global_pos hs ho)) (A:=matrix H)
      (hc k) hb ht
  have hg : ComputesBits (recombine hp ha hs ho) (output ha o s H k x) (label ha H k x) :=
    shut_run (hw:=mat_pos ha hp) (hi:=digits_pos (global_pos hs ho))
      (hm:=letters_pos ha hs) (A:=matrix H) (K:=code k) (J:=code (localLength o s k.val)) hm
  exact codec_run hf hg

theorem route_packet (hc : clamped o P) (x : Block a p → TensorCall.Raw l a) :
    run (route hp ha hs ho P) (ReachPad (ready_in hp ha hs ho P) (packet ha x)) =
      ReachPad (ready_out hp ha hs ho P) (separated ha o s x) := by
  rw [expanded]
  simp only [packet,map_sum,map_smul,route_ket hp ha hs ho P hc]

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset First
section

/-! # Row-tag shuffle and routing through the unchanged header -/
set_option autoImplicit false
set_option maxHeartbeats 180000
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
variable {l : ℕ} {f g e h u o : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

open TensorCall (header header_injective)
open TensorPad (T tag)
open TensorBundle (scatter)
open TensorFiber (compress)
open TensorBundle (basis basis_norm)

variable [NeZero l] [NeZero a]

theorem mmBasis (ha : 2≤a) (x : VariableInput l a) (t : T l a) (y : TensorBundle.Data l a) :
    (∑ μ : TensorBundle.Tags l a, basis (tag ha t) (TensorPad.f x t y) μ •
      ket (join (mmKey (t,y)) (msRaw μ.val))) =
      TensorPad.f x t y • ket (join (mmKey (t,y)) (msRaw (tag ha t).val)) := by
  rw [Finset.sum_eq_single (tag ha t)]
  · simp [basis]
  · intro i _ hi
    simp [basis,hi]
  · simp

theorem mmFirst_run (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (mmFirst l a q) (ReachPad (mmFirstFit l a q) (mbInitial ha x)) -
      ReachPad (mmFirstFit l a q) (mmMiddle ha x)‖ ≤ 1/(q:ℝ) := by
  have h := msJoint_rows (by omega : 2≤a+1) hq mmKey (mmKey_inj l a)
    (fun z => basis (tag ha z.1) (TensorPad.f x z.1 z.2))
    (by simp only [Fintype.sum_prod_type,basis_norm]; exact (TensorPad.norm_f x).le)
  simp only [Fintype.sum_prod_type] at h
  simp only [mmBasis] at h
  simp only [map_sum,map_smul,← basisPad_eq,mmKey,basisPad_assoc] at h
  simp only [mbInitial,mmMiddle,map_sum,map_smul,← basisPad_eq]
  exact h

theorem mmRoute_run (hl : 0<l) (ha : 2≤a) (x : VariableInput l a) :
    run (mbWith (pvTagWidth l) hl ha) (ReachPad (mmRouteIn l a) (mmMiddle ha x)) =
      ReachPad (mmRouteOut l a) (mmRotated ha x) := by
  simp only [mmMiddle,mmRotated,map_sum,map_smul,← basisPad_eq,mbRow,mbWith_run]
  rfl

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Step
section

/-! One printed call on an interval with its inverse routing, including the joint-state error. -/

set_option autoImplicit false
set_option maxHeartbeats 85000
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

variable (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s))

abbrev stepSpace (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s)) (N : ℕ) :=
  room hp ha hs ho P + (pvSourceSpan l a + N) + room hp ha hs ho P

abbrev step (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s)) (T : Circuit N) :
    Circuit (stepSpace hp ha hs ho P N) :=
  frame (route hp ha hs ho P) (SchurControl.carry (pvSourceSpan l a) T)

theorem step_fit (N : ℕ) : port l a p ≤ stepSpace hp ha hs ho P N :=
  frame_room (ready_in hp ha hs ho P)

theorem step_length (T : Circuit N) :
    (step hp ha hs ho P T).length = 2*(route hp ha hs ho P).length + T.length := by
  rw [step,frame_length,SchurControl.length]

theorem exact_frame {C : Circuit m} {T : Circuit n} {x y : Space i} {r s : Space j}
    {hi : i ≤ m} {ho : j ≤ m} {ht : j ≤ n} (hfit : i ≤ m+n+m)
    (hx : run C (ReachPad hi x) = ReachPad ho r)
    (hy : run C (ReachPad hi y) = ReachPad ho s)
    (hm : ‖run T (ReachPad ht r) - ReachPad ht s‖ ≤ η) :
    ‖run (frame C T) (ReachPad hfit x) - ReachPad hfit y‖ ≤ η := by
  refine (frame_run (δ:=0) (C:=C) (T:=T) (hi:=hi) (ho:=ho) (ht:=ht) hfit ?_ ?_ hm).trans_eq (by ring)
  · rw [hx,sub_self,norm_zero]
  · rw [hy,sub_self,norm_zero]

theorem step_error (hc : clamped o P) {T : Circuit N} (h : acts s p d ha T ε)
    (he : 0 ≤ ε) (x : Input l a p d) :
    ‖run (step hp ha hs ho P T)
      (ReachPad (step_fit hp ha hs ho P N) (packet ha (stage o x).val)) -
        ReachPad (step_fit hp ha hs ho P N) (packet ha (stage (o+s) x).val)‖ ≤ ε := by
  unfold step stepSpace
  have hi : port s a p ≤ N := h.choose
  have hr₁ := route_packet hp ha hs ho P hc (stage o x).val
  have hr₂ := route_packet hp ha hs ho P hc (stage (o+s) x).val
  have he' := carried (p:=p) (s:=s) (T:=T) hi h he o x
  have hsub := exact_frame (m:=room hp ha hs ho P) (n:=pvSourceSpan l a+N)
    (i:=port l a p) (j:=pvSourceSpan l a + port s a p) (η:=ε)
    (x:=packet ha (stage o x).val) (y:=packet ha (stage (o+s) x).val)
    (r:=separated ha o s (stage o x).val) (s:=separated ha o s (stage (o+s) x).val)
    (C:=route hp ha hs ho P) (T:=SchurControl.carry (pvSourceSpan l a) T)
    (hi:=ready_in hp ha hs ho P) (ho:=ready_out hp ha hs ho P)
    (ht:=Nat.add_le_add_left hi _) (step_fit hp ha hs ho P N) hr₁ hr₂ he'
  exact hsub

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset Last
section

/-! # Paired-symbol inverse and full coherent two-shuffle estimates -/
set_option autoImplicit false
set_option maxHeartbeats 350000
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
variable {l : ℕ} {f g e h u o : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

open TensorCall (header header_injective)
open TensorPad (T tag)
open TensorBundle (scatter)
open TensorFiber (compress)
open TensorBundle (basis basis_norm)

variable [NeZero l] [NeZero a]

theorem mmLast_run (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (mmLast l a q) (ReachPad (mmLastFit l a q) (mmRotated ha x)) -
      ReachPad (mmLastFit l a q) (mmDest ha x)‖ ≤ 1/(q:ℝ) := by
  have h := msJoint_rows (by nlinarith : 2≤(a+1)*a) hq mmHead (mmHead_inj l a)
    (fun t => compress TensorBundle.row TensorBundle.val (tag ha t) (TensorPad.f x t))
    (by simp only [TensorBundle.mass (TensorPad.fixed ha x _)]; exact (TensorPad.norm_f x).le)
  simp only [← Equiv.sum_comp (TensorBundle.layout l a),Fintype.sum_prod_type,TensorBundle.layout,
    Equiv.coe_fn_mk,TensorBundle.amplitude (TensorPad.fixed ha x _)] at h
  rw [mmLast,run_dagger,← (run (carry (pvTagWidth l) (msAll l ((a+1)*a) q))).norm_map,
    map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

theorem mmCircuit_run (hl : 0<l) (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (mmCircuit hl ha q) (ReachPad (mmIn hl ha q) (mbInitial ha x)) -
      ReachPad (mmOut hl ha q) (mmDest ha x)‖ ≤ 2*(1/(q:ℝ)) := by
  have he : ‖run (mbWith (pvTagWidth l) hl ha) (ReachPad (mmRouteIn l a) (mmMiddle ha x)) -
      ReachPad (mmRouteOut l a) (mmRotated ha x)‖ ≤ (0:ℝ) := by
    rw [mmRoute_run,sub_self,norm_zero]
  have hu := pvTie_error ((mmFirstFit l a q).trans (Nat.le_add_right ..))
    ((mmRouteOut l a).trans (Nat.le_add_left ..)) (mmFirst_run ha hq x) he
  have hv := pvTie_error (mmIn hl ha q) (mmOut hl ha q) hu (mmLast_run ha hq x)
  rw [add_zero,← two_mul] at hv
  exact hv

theorem mmCircuit_reverse (hl : 0<l) (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (dagger (mmCircuit hl ha q)) (ReachPad (mmOut hl ha q) (mmDest ha x)) -
      ReachPad (mmIn hl ha q) (mbInitial ha x)‖ ≤ 2*(1/(q:ℝ)) := by
  rw [run_dagger,← (run (mmCircuit hl ha q)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  exact mmCircuit_run hl ha hq x

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Slab
section

/-! Explicit clipped header, local action and all routing fees. -/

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

variable (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s))

theorem route_cost :
    room hp ha hs ho P + (route hp ha hs ho P).length ≤
      8*port l a p + 13*P.count + 29 := by
  have h₁ : room hp ha hs ho P = port l a p + (pvSourceSpan l a + port s a p) +
      (2 + P.count) + 0 + 3 := by
    unfold room bridgeRoom separate recombine
    rw [open_fee,shut_fee]
  have h₂ : (route hp ha hs ho P).length ≤ 12*(2+P.count+0) + port l a p +
      2*(pvSourceSpan l a + port s a p) := by
    have h := codec_fee (separate hp ha hs ho P) (recombine hp ha hs ho)
    unfold separate recombine at h
    rw [open_fee,shut_fee] at h
    exact h
  have h₃ : pvSourceSpan s a ≤ pvSourceSpan l a :=
    Nat.add_le_add (pvSliceLe ho) (Nat.mul_le_mul_right (bits a) (by omega : s≤l))
  unfold port at h₁ h₂ ⊢
  omega

theorem route_pos : 0 < (route hp ha hs ho P).length := by
  unfold route codec
  rw [bridge_length _ (recombine hp ha hs ho).pos]
  exact Nat.add_pos_right _ (separate hp ha hs ho P).pos

def rent (l a p : ℕ) := 17*port l a p + 1092*(digits l+1) + 58

abbrev slabSpace (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (N : ℕ) := stepSpace hp ha hs ho (pvSlice l o s hs ho) N

def slab (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (T : Circuit N) : Circuit (slabSpace hp ha hs ho N) :=
  step hp ha hs ho (pvSlice l o s hs ho) T

theorem slab_pos (T : Circuit N) : 0 < (slab hp ha hs ho T).length := by
  rw [slab,step_length]
  exact Nat.add_pos_left (Nat.mul_pos (by decide) (route_pos hp ha hs ho _)) _

theorem slab_cost (T : Circuit N) :
    slabSpace hp ha hs ho N + (slab hp ha hs ho T).length ≤
      N + T.length + rent l a p := by
  rw [slab,step_length]
  have h := route_cost hp ha hs ho (pvSlice l o s hs ho)
  have h₀ := pvSlice_bound l o s hs ho
  unfold slabSpace stepSpace rent
  have h₁ : pvSourceSpan l a ≤ port l a p := Nat.le_add_left ..
  omega

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset
section

/-! # One printed program for all positive lengths and both directions -/
set_option autoImplicit false
set_option maxHeartbeats 350000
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
variable {l : ℕ} {f g e h u o : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

open TensorCall (header header_injective)
open TensorPad (T tag)
open TensorBundle (scatter)
open TensorFiber (compress)
open TensorBundle (basis basis_norm)

theorem mmDestWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun i => mmDestWidth (f i) (g i)) :=
  nplus (pvTagWidth_fast hf) (mbOutput_fast hf hg)

theorem mmWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun i => mmWidth (f i) (g i) (h i)) := by
  have hx := pvTagWidth_fast hf
  have hy := digitLength_fast hf hg
  have ha := nplus hg (fast_const 1)
  have hp := nprod ha hg
  exact nplus (nplus (nplus (nplus hx hy) (msShuffleWidth_fast hf ha hh))
    (nplus hx (mbRouteWidth_fast hf hg))) (nplus hx (msShuffleWidth_fast hf hp hh))

theorem mmCircuit_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mmWidth (f i) (g i) (h i))
      (fun i => mmCircuit (hl i) (ha i) (h i)) := by
  have hx := pvTagWidth_fast hf
  have hy := digitLength_fast hf hg
  have ht := nplus hg (fast_const 1)
  have hp := nprod ht hg
  have hu := msAll_print hf ht hh (fun i => (ha i).trans (Nat.le_succ _))
  have hv := msAll_print hf hp hh (fun i => by
    change 2≤(g i+1)*g i
    have := ha i
    nlinarith)
  exact pvTie_print (pvTie_print (carry_uniform hu (nplus hx hy))
    (mbWith_print hx hf hg hl ha)) (TMAdjoint.uniform_dagger (carry_uniform hv hx))

theorem mmCircuit_reverse_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mmWidth (f i) (g i) (h i))
      (fun i => dagger (mmCircuit (hl i) (ha i) (h i))) :=
  TMAdjoint.uniform_dagger (mmCircuit_print hf hg hh hl ha)

def mmScale (l a q : ℕ) := l*(bits a+digits q+1)^5

theorem mmScale_base (l a q : ℕ) : l*(bits a+1)^3 ≤ mmScale l a q := by
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (show bits a+1 ≤ bits a+digits q+1 by omega) 3).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem mmTag_bound (hl : 0<l) (h : l≤a^2) (q : ℕ) :
    pvTagWidth l + digitLength l a ≤ 11*mmScale l a q := by
  have he := mbBits_length h
  have hi : bits l ≤ bits (l+1) := Nat.clog_mono_right _ (Nat.le_succ l)
  have hb : digits l ≤ l * bits (l+1) := Nat.le_mul_of_pos_left _ hl
  have hc : bits (l+1)+(bits l+bits l)+(bits l+bits l)+bits a ≤ 11*(bits a+1) := by omega
  have hd := Nat.mul_le_mul_left l hc
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at hd
  have hy := (Nat.mul_le_mul_left l (show bits a+1 ≤ (bits a+1)^3 from
    le_self_pow₀ (by omega) (by decide))).trans (mmScale_base l a q)
  rw [show l * (11*(bits a+1)) = 11*(l*(bits a+1)) by ring] at hd
  unfold pvTagWidth VariableBack.loc digitLength
  omega

theorem mmScale_charge (h : l≤a^2) (hd : bits d ≤ 2*(bits a+1)) (q : ℕ) :
    cosetFrontScale l d (2*q) ≤ 1536*mmScale l a q := by
  have hl : digits l ≤ 2*(bits a+1) := mbBits_length h
  have hd' : digits d ≤ bits d+1 := mbBits_tag d
  have hq : digits (2*q) ≤ 1+digits q := cosetAccuracy_bits 1 q
  have hx : digits d + digits l + 1 ≤ 6*(bits a+digits q+1) := by omega
  have hy : digits l + digits (2*q) + 1 ≤ 4*(bits a+digits q+1) := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left l hx) (Nat.pow_le_pow_left hy 4)).trans_eq
    (by unfold mmScale;ring)

theorem mmCircuit_bound (hl : 0<l) (ha : 2≤a) (h : l≤a^2) (q : ℕ) :
    mmWidth l a q + (mmCircuit hl ha q).length ≤ 100000000000000*mmScale l a q := by
  have h₁ := msAll_bound l (by omega : 2≤a+1) q
  have h₂ := msAll_bound l (by nlinarith : 2≤(a+1)*a) q
  have h₃ := mmScale_charge h ((mbBits_tag a).trans (by omega : bits a+1≤2*(bits a+1))) q
  have h₄ := mmScale_charge h (mbBits_pair a) q
  have h₅ := mbWith_bound (pvTagWidth l) hl ha h
  have h₆ := mmScale_base l a q
  have h₇ := mmTag_bound hl h q
  rw [Nat.mul_assoc] at h₅
  unfold mmWidth mmCircuit mmFirstWidth mmLastWidth mmFirst mmLast
  rw [pvTie_length,pvTie_length,pvDagger_length,SchurControl.length,SchurControl.length]
  omega

end FourierSchur.SmallUniform

end
end

-- Main Payload Assembly
section

/-! Section 8. One physical occupation encoder and its adjoint for all
coherent lengths, including zero and the full input length. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

open SchurFront (VariableInput)
variable {q : ℕ}
def widthFor (l a q : ℕ) := mbStartWidth l a + mmWidth l a q + wires l a
def encode (hl : 0<l) (ha : 2≤a) (q : ℕ) : Circuit (widthFor l a q) :=
  pvTie (pvTie (mbStart hl ha) (mmCircuit hl ha q)) (convert hl ha)

theorem input_fits (l a q : ℕ) : pvEncodedWidth l a ≤ widthFor l a q :=
  (mbStartIn l a).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem output_fits (l a q : ℕ) : countSpan l a ≤ widthFor l a q :=
  (last l a).trans (Nat.le_add_left ..)

attribute [local irreducible] convert mmCircuit mbStart

variable [NeZero l] [NeZero a]
theorem before (hl : 0<l) (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (pvTie (mbStart hl ha) (mmCircuit hl ha q))
      (ReachPad ((mbStartIn l a).trans (Nat.le_add_right ..)) (pvEncoded ha x)) -
        ReachPad ((mmOut hl ha q).trans (Nat.le_add_left ..)) (mmDest ha x)‖ ≤ 2*(1/(q:ℝ)) := by
  have hi : ‖run (mbStart hl ha) (ReachPad (mbStartIn l a) (pvEncoded ha x)) -
      ReachPad (mbStartOut l a) (mbInitial ha x)‖ ≤ (0:ℝ) := by
    rw [mbStart_run hl ha x,sub_self,norm_zero]
  simpa only [zero_add] using pvTie_error ((mbStartIn l a).trans (Nat.le_add_right ..))
    ((mmOut hl ha q).trans (Nat.le_add_left ..)) hi (mmCircuit_run hl ha hq x)

theorem encode_run (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (hq : 0<q) (x : VariableInput l a) :
    ‖run (encode hl ha q) (ReachPad (input_fits l a q) (pvEncoded ha x)) -
      ReachPad (output_fits l a q) (counts ha x)‖ ≤ 2*(1/(q:ℝ)) := by
  have he : run (convert hl ha) (ReachPad (first l a) (mmDest ha x)) =
      ReachPad (last l a) (counts ha x) := exact_forward hl ha hlt x
  have hc : ‖run (convert hl ha) (ReachPad (first l a) (mmDest ha x)) -
      ReachPad (last l a) (counts ha x)‖ ≤ (0:ℝ) := by rw [he,sub_self,norm_zero]
  have h := pvTie_error (input_fits l a q) (output_fits l a q) (before hl ha hq x) hc
  rw [add_zero] at h
  exact h

theorem encode_reverse (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (hq : 0<q) (x : VariableInput l a) :
    ‖run (dagger (encode hl ha q)) (ReachPad (output_fits l a q) (counts ha x)) -
      ReachPad (input_fits l a q) (pvEncoded ha x)‖ ≤ 2*(1/(q:ℝ)) := by
  rw [run_dagger,← (run (encode hl ha q)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  exact encode_run hl ha hlt hq x

theorem encode_ok (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (hq : 0<q) :
    countAction l ha (encode hl ha q) (2*(1/(q:ℝ))) :=
  ⟨input_fits l a q,output_fits l a q,encode_run hl ha hlt hq⟩

end FourierSchur.MainTensor.Payload

end
end

-- Main Tensor Segment Slab TM
section

/-! Uniform under binary substitutions, without computing the recursive child's width. -/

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

variable {hp : ∀ z, 0 < P z} {ha : ∀ z, 2 ≤ A z} {hs : ∀ z, 0 < S z}
    {ho : ∀ z, O z+S z ≤ L z}

theorem slab_uniform {T : ∀ z, Circuit (f z)}
    (hL : Fast L) (hA : Fast A) (hP : Fast P) (hO : Fast O) (hS : Fast S)
    (ht : Uniform parameters f T) :
    let size := fun z => slabSpace (hp z) (ha z) (hs z) (ho z) (f z)
    let Q := fun z => slab (hp z) (ha z) (hs z) (ho z) (T z)
    Uniform parameters size Q :=
  frame_uniform
    (route_uniform (hp:=hp) (ha:=ha) (hs:=hs) (ho:=ho) hL hA hP hO hS
      (pvSlice_print hL hO hS hs ho)).2
    (carry_uniform ht (source_fast hL hA))

theorem slab_fast (hL : Fast L) (hA : Fast A) (hP : Fast P) (hO : Fast O) (hS : Fast S)
    (hf : Fast f) :
    Fast (fun z => slabSpace (hp z) (ha z) (hs z) (ho z) (f z)) := by
  have h := (route_uniform (hp:=hp) (ha:=ha) (hs:=hs) (ho:=ho) hL hA hP hO hS
    (pvSlice_print hL hO hS hs ho)).1
  exact nplus (nplus h (nplus (source_fast hL hA) hf)) h

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Walk
section

/-! Telescoping the actual circuit on the common packet, closing both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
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

def Walk (l p d : ℕ) (ha : 2 ≤ a) (i j : ℕ) (T : Circuit N) (ε : ℝ) : Prop :=
  ∃ hi : port l a p ≤ N, ∀ x : Input l a p d,
    ‖run T (ReachPad hi (packet ha (stage i x).val)) -
      ReachPad hi (packet ha (stage j x).val)‖ ≤ ε

variable {ha : 2 ≤ a} {T : Circuit N}

theorem Walk.tie {C : Circuit n} (h : Walk l p d ha i j T δ) (h' : Walk l p d ha j k C η) :
    Walk l p d ha i k (pvTie T C) (δ+η) := by
  obtain ⟨hi,h⟩ := h
  obtain ⟨hj,h'⟩ := h'
  exact ⟨hi.trans (Nat.le_add_right ..),fun x =>
    pvTie_error _ _ (h x) (h' x)⟩

theorem Walk.append {C : Circuit N} (h : Walk l p d ha i j T δ) (h' : Walk l p d ha j k C η) :
    Walk l p d ha i k (T ++ C) (δ+η) := by
  obtain ⟨hi,h⟩ := h
  obtain ⟨_,h'⟩ := h'
  refine ⟨hi,fun x => ?_⟩
  rw [run_append]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (run C (ReachPad hi (packet ha (stage j x).val))) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add (h x) (h' x)

theorem Walk.complete (h : Walk l p d ha 0 l T ε) : acts l p d ha T ε := by
  obtain ⟨hi,h⟩ := h
  have hx (x : Input l a p d) :
      ‖run T (ReachPad hi (view l a p (exactInput ha x))) -
        ReachPad hi (view l a p (exactOutput ha x))‖ ≤ ε := by
    rw [← stage_last ha x]
    unfold exactInput
    rw [view_packet,view_packet]
    simpa only [stage_start] using h x
  exact ⟨hi,fun x => ⟨hx x,reverse_error _ (hx x)⟩⟩

theorem Walk.range {C : ℕ → Circuit N} (hi : port l a p ≤ N)
    (h : ∀ i, i < t → Walk l p d ha (i*s) (i*s+s) (C i) ε) :
    Walk l p d ha 0 (t*s) ((List.range t).flatMap C) (t*ε) := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,List.range_zero,List.flatMap_nil]
    refine ⟨hi,fun x => ?_⟩
    change ‖ReachPad hi (packet ha (stage 0 x).val) - ReachPad hi (packet ha (stage 0 x).val)‖ ≤ 0
    rw [sub_self,norm_zero]
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.succ_mul,Nat.cast_succ,
      add_mul,one_mul]
    exact (ih fun i he => h i (by omega)).append (h t (by omega))

theorem walk_step (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s)) (hc : clamped o P)
    (h : acts s p d ha T ε) (he : 0 ≤ ε) :
    Walk l p d ha o (o+s) (step hp ha hs ho P T) ε :=
  ⟨step_fit hp ha hs ho P N,step_error hp ha hs ho P hc h he⟩

theorem walk_slab (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (h : acts s p d ha T ε) (he : 0 ≤ ε) :
    Walk l p d ha o (o+s) (slab hp ha hs ho T) ε := by
  have hc : clamped o (pvSlice l o s hs ho) := pvSlice_run l o s hs ho
  unfold slab slabSpace
  exact walk_step hp ha hs ho (pvSlice l o s hs ho) hc h he

end Segment

end FourierSchur.MainTensor

end
end

-- Main Payload Result
section

/-! End-to-end resource theorem and the two uniform generators of the
symmetric-word conversion in the tensor-power reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

open Model.Generation

theorem widthFor_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun i => widthFor (f i) (g i) (e i)) :=
  nplus (nplus (mbStartWidth_fast hf hg) (mmWidth_fast hf hg he)) (wires_fast hf hg)

theorem encode_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => widthFor (f i) (g i) (e i))
      (fun i => encode (hl i) (ha i) (e i)) :=
  pvTie_print (pvTie_print (mbStart_print hf hg hl ha) (mmCircuit_print hf hg he hl ha))
    (convert_print hf hg hl ha)

theorem encode_reverse_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => widthFor (f i) (g i) (e i))
      (fun i => dagger (encode (hl i) (ha i) (e i))) :=
  TMAdjoint.uniform_dagger (encode_print hf hg he hl ha)

theorem encode_bill (hl : 0<l) (ha : 2≤a) (q : ℕ) :
    widthFor l a q + (encode hl ha q).length =
      mbStartWidth l a + (mbStart hl ha).length +
      (mmWidth l a q + (mmCircuit hl ha q).length) +
      (wires l a + (convert hl ha).length) := by
  have h : (encode hl ha q).length = (pvTie (mbStart hl ha) (mmCircuit hl ha q)).length +
      (convert hl ha).length :=
    pvTie_length (pvTie (mbStart hl ha) (mmCircuit hl ha q)) (convert hl ha)
  rw [h,pvTie_length]
  change mbStartWidth l a + mmWidth l a q + wires l a + _ = _
  omega

theorem encode_bound (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (q : ℕ) :
    widthFor l a q + (encode hl ha q).length ≤
      10^15 * (a*a) * (SmallValid.bits a + LabelConversion.digits q + 1)^5 := by
  rw [encode_bill,Nat.mul_assoc]
  have hm := mmCircuit_bound hl ha hlt q
  have hc := billed hl ha hlt
  have hb := mbStart_bound hl ha hlt
  rw [Nat.mul_assoc] at hb
  have hh : mmScale l a q ≤ mmScale (a*a) a q :=
    Nat.mul_le_mul_right _ (by simpa only [sq] using hlt)
  have ht : units a ≤ mmScale (a*a) a q := mmScale_base _ _ _
  have h₀ : l*(SmallValid.bits a+1) ≤ mmScale l a q :=
    (Nat.mul_le_mul_left l (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans (mmScale_base l a q)
  change _ ≤ 10^15 * mmScale (a*a) a q
  omega

end FourierSchur.MainTensor.Payload

end
end

-- Main Tensor Segment Repack
section

/-! The computed offset does not change the number of wires. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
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

def repack (h : n = m) (T : Circuit n) : Circuit m := h ▸ T

theorem repack_length (h : n = m) (T : Circuit n) :
    (repack h T).length = T.length := by
  subst m
  rfl

theorem repack_walk (h : n = m) {ha : 2 ≤ a} {T : Circuit n}
    (hT : Walk l p d ha i j T ε) : Walk l p d ha i j (repack h T) ε := by
  subst m
  exact hT

theorem repack_uniform (h : ∀ i, f i = g i) {T : ∀ i, Circuit (f i)}
    (hT : Uniform parameters f T) :
    Uniform parameters g (fun i => repack (h i) (T i)) := by
  have he : f = g := funext h
  subst g
  exact hT

theorem slice_fee (hs : 0 < s) (ho : o+s ≤ l) :
    (pvSlice l o s hs ho).count =
      2+(1+7*digits l)+(2+(2+(1+7*digits l)+(2+diffFee (digits l)+2)+4*digits s))+
        4*digits s := rfl

theorem slab_same (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s)
    (ho : o+s ≤ l) (hr : r+s ≤ l) (N : ℕ) :
    slabSpace hp ha hs ho N = slabSpace hp ha hs hr N := by

  unfold slabSpace stepSpace room bridgeRoom separate recombine
  simp only [open_fee,shut_fee,slice_fee]

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Body
section

/-! Four recursive invocations and the physical occupation encoder on the same matrix register. -/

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

abbrev bodySpan (B : pvParameter → ℕ) (l a p q N : ℕ) :=
  wires B l a p q (Payload.widthFor l a q) N

def body (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (hl : 0 < l) (ha : 2 ≤ a) (p q : ℕ) (S : Circuit N) :
    Circuit (bodySpan B l a p q N) :=
  program U l a p q (Payload.encode hl ha q) S

theorem body_uniform {hl : ∀ z, 0 < L z} {ha : ∀ z, 2 ≤ H z} {S : ∀ z, Circuit (f z)}
    (hL : Fast L) (hA : Fast H) (hP : Fast P) (hQ : Fast Q)
    (hu : Uniform params (fun x => W x.1+B x) U) (hs : Uniform parameters f S) :
    Uniform parameters (fun z => bodySpan B (L z) (H z) (P z) (Q z) (f z))
      (fun z => body U (hl z) (ha z) (P z) (Q z) (S z)) :=
  (program_uniform hL hA hP hQ hu (Payload.encode_print hL hA hQ hl ha) hs).1

theorem body_fast (hL : Fast L) (hA : Fast H) (hP : Fast P) (hQ : Fast Q)
    (hb : Fast (fun z => B (pvOpen z))) (hf : Fast f) :
    Fast (fun z => bodySpan B (L z) (H z) (P z) (Q z) (f z)) :=
  wires_fast hL hA hP hQ hb (Payload.widthFor_fast hL hA hQ) hf

def bodyCharge (l a p q : ℕ) :=
  4*result a p + 2*pvBypassCharge l a q +
    2*(10^15 * (a*a) * (SmallValid.bits a + LabelConversion.digits q + 1)^5)

theorem body_charge (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (hl : 0 < l)
    (ha : 2 ≤ a) (p : ℕ) (hlt : l ≤ a^2) (hq : 10 ≤ q) (S : Circuit N) :
    bodySpan B l a p q N + (body U hl ha p q S).length ≤
      multiplicity l * (B (l,a,3*q)+(U (l,a,3*q)).length) + bodyCharge l a p q +
      (N+S.length) := by
  apply (space_bound U p hl ha hq (Payload.encode hl ha q) S).trans
  unfold bodyCharge
  have h := Nat.mul_le_mul_left 2 (Payload.encode_bound hl ha hlt q)
  omega

theorem body_action [NeZero l] (hl : 0 < l) (ha : 2 ≤ a) (hlt : l ≤ a^2)
    (hq : 10 ≤ q) (hδ : 0 ≤ δ) (hu : 2 ≤ l → pvShort l a (U (l,a,3*q)) δ)
    {S : Circuit N} (hs : shearAction l p d ha S ε) :
    acts l p d ha (body U hl ha p q S)
      ((multiplicity l:ℝ)*δ + (8*(1/(q:ℝ))+ε)) := by
  let _ : NeZero a := ⟨by omega⟩
  have hd := Payload.encode_ok hl ha hlt (show 0 < q by omega)
  exact acts_mono (program_relative hq (by positivity) hδ hu hd hs) (by linarith)

end FourierSchur.MainTensor

end
end
