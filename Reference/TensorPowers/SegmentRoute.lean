import Reference.TensorPowers.Action
import Reference.CircuitAssembly.RowRead
import Reference.Encodings.RectCreateRoute
import Reference.TensorPowers.SegmentStage
import Reference.Uniformity.PositiveVariableMiddleTiny
import Reference.Uniformity.PositiveVariableMiddleFigureOrder

-- Main Tensor Segment Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem mat_pos (ha : 2 ≤ a) (hp : 0 < p) : 0 < result a p := by sorry

theorem letters_pos (ha : 2 ≤ a) (hs : 0 < s) : 0 < s*bits a := by sorry

theorem interval (ho : o+s ≤ l) (a : ℕ) : o*bits a+s*bits a ≤ l*bits a := by sorry

theorem global_pos (hs : 0 < s) (ho : o+s ≤ l) : 0 < l := by sorry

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

theorem ready_in : port l a p ≤ room hp ha hs ho P := by sorry

theorem ready_out : pvSourceSpan l a + port s a p ≤ room hp ha hs ho P := by sorry

def clamped (o : ℕ) (P : BinaryMap (digits l) (digits s)) : Prop :=
  ∀ k : Fin (l+1), ComputesBits P (code k) (code (localLength o s k.val))

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem mmFirstFit (l a q : ℕ) : mbInWidth l a ≤ mmFirstWidth l a q := by sorry

theorem mmLastFit (l a q : ℕ) : mmDestWidth l a ≤ mmLastWidth l a q := by sorry

theorem mmRouteIn (l a : ℕ) : mbInWidth l a ≤ pvTagWidth l + mbRouteWidth l a := by sorry

theorem mmRouteOut (l a : ℕ) : mmDestWidth l a ≤ pvTagWidth l + mbRouteWidth l a := by sorry

def mmWidth (l a q : ℕ) := mmFirstWidth l a q + (pvTagWidth l + mbRouteWidth l a) + mmLastWidth l a q

def mmCircuit (hl : 0<l) (ha : 2≤a) (q : ℕ) : Circuit (mmWidth l a q) :=
  pvTie (pvTie (mmFirst l a q) (mbWith (pvTagWidth l) hl ha)) (mmLast l a q)

theorem mmIn (_hl : 0<l) (_ha : 2≤a) (q : ℕ) : mbInWidth l a ≤ mmWidth l a q := by sorry

theorem mmOut (_hl : 0<l) (_ha : 2≤a) (q : ℕ) : mmDestWidth l a ≤ mmWidth l a q := by sorry

variable [NeZero l]

def mmHead (t : T l a) : Bits (pvTagWidth l) := code (header t.val)

def mmKey (z : T l a × TensorBundle.Data l a) : Bits (pvTagWidth l + digitLength l a) :=
  join (mmHead z.1) (msRaw z.2)

theorem mmHead_inj (l a : ℕ) [NeZero l] : Function.Injective (mmHead : T l a → Bits (pvTagWidth l)) := by sorry

theorem mmKey_inj (l a : ℕ) [NeZero l] : Function.Injective (mmKey : T l a × TensorBundle.Data l a → Bits (pvTagWidth l+digitLength l a)) := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => pvSourceSpan (L z) (A z)) := by sorry

theorem port_fast (hl : Fast L) (ha : Fast A) (hp : Fast P) :
    Fast (fun z => port (L z) (A z) (P z)) := by sorry

theorem route_uniform (hL : Fast L) (hA : Fast A) (hP : Fast P) (hO : Fast O) (hS : Fast S)
    (hf : BinaryPrinted F) :
    let size := fun z => room (hp z) (ha z) (hs z) (ho z) (F z)
    let Q := fun z => route (hp z) (ha z) (hs z) (ho z) (F z)
    Fast size ∧ Uniform parameters size Q := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (ready_out hp ha hs ho P) (ket (output ha o s H k x)) := by sorry

theorem route_packet (hc : clamped o P) (x : Block a p → TensorCall.Raw l a) :
    run (route hp ha hs ho P) (ReachPad (ready_in hp ha hs ho P) (packet ha x)) =
      ReachPad (ready_out hp ha hs ho P) (separated ha o s x) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset First
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      TensorPad.f x t y • ket (join (mmKey (t,y)) (msRaw (tag ha t).val)) := by sorry

theorem mmFirst_run (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (mmFirst l a q) (ReachPad (mmFirstFit l a q) (mbInitial ha x)) -
      ReachPad (mmFirstFit l a q) (mmMiddle ha x)‖ ≤ 1/(q:ℝ) := by sorry

theorem mmRoute_run (hl : 0<l) (ha : 2≤a) (x : VariableInput l a) :
    run (mbWith (pvTagWidth l) hl ha) (ReachPad (mmRouteIn l a) (mmMiddle ha x)) =
      ReachPad (mmRouteOut l a) (mmRotated ha x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem step_fit (N : ℕ) : port l a p ≤ stepSpace hp ha hs ho P N := by sorry

theorem step_length (T : Circuit N) :
    (step hp ha hs ho P T).length = 2*(route hp ha hs ho P).length + T.length := by sorry

theorem exact_frame {C : Circuit m} {T : Circuit n} {x y : Space i} {r s : Space j}
    {hi : i ≤ m} {ho : j ≤ m} {ht : j ≤ n} (hfit : i ≤ m+n+m)
    (hx : run C (ReachPad hi x) = ReachPad ho r)
    (hy : run C (ReachPad hi y) = ReachPad ho s)
    (hm : ‖run T (ReachPad ht r) - ReachPad ht s‖ ≤ η) :
    ‖run (frame C T) (ReachPad hfit x) - ReachPad hfit y‖ ≤ η := by sorry

theorem step_error (hc : clamped o P) {T : Circuit N} (h : acts s p d ha T ε)
    (he : 0 ≤ ε) (x : Input l a p d) :
    ‖run (step hp ha hs ho P T)
      (ReachPad (step_fit hp ha hs ho P N) (packet ha (stage o x).val)) -
        ReachPad (step_fit hp ha hs ho P N) (packet ha (stage (o+s) x).val)‖ ≤ ε := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset Last
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (mmLastFit l a q) (mmDest ha x)‖ ≤ 1/(q:ℝ) := by sorry

theorem mmCircuit_run (hl : 0<l) (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (mmCircuit hl ha q) (ReachPad (mmIn hl ha q) (mbInitial ha x)) -
      ReachPad (mmOut hl ha q) (mmDest ha x)‖ ≤ 2*(1/(q:ℝ)) := by sorry

theorem mmCircuit_reverse (hl : 0<l) (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (dagger (mmCircuit hl ha q)) (ReachPad (mmOut hl ha q) (mmDest ha x)) -
      ReachPad (mmIn hl ha q) (mbInitial ha x)‖ ≤ 2*(1/(q:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Slab
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      8*port l a p + 13*P.count + 29 := by sorry

theorem route_pos : 0 < (route hp ha hs ho P).length := by sorry

def rent (l a p : ℕ) := 17*port l a p + 1092*(digits l+1) + 58

abbrev slabSpace (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (N : ℕ) := stepSpace hp ha hs ho (pvSlice l o s hs ho) N

def slab (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (T : Circuit N) : Circuit (slabSpace hp ha hs ho N) :=
  step hp ha hs ho (pvSlice l o s hs ho) T

theorem slab_pos (T : Circuit N) : 0 < (slab hp ha hs ho T).length := by sorry

theorem slab_cost (T : Circuit N) :
    slabSpace hp ha hs ho N + (slab hp ha hs ho T).length ≤
      N + T.length + rent l a p := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Multiset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => mmDestWidth (f i) (g i)) := by sorry

theorem mmWidth_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun i => mmWidth (f i) (g i) (h i)) := by sorry

theorem mmCircuit_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mmWidth (f i) (g i) (h i))
      (fun i => mmCircuit (hl i) (ha i) (h i)) := by sorry

theorem mmCircuit_reverse_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => mmWidth (f i) (g i) (h i))
      (fun i => dagger (mmCircuit (hl i) (ha i) (h i))) := by sorry

def mmScale (l a q : ℕ) := l*(bits a+digits q+1)^5

theorem mmScale_base (l a q : ℕ) : l*(bits a+1)^3 ≤ mmScale l a q := by sorry

theorem mmTag_bound (hl : 0<l) (h : l≤a^2) (q : ℕ) :
    pvTagWidth l + digitLength l a ≤ 11*mmScale l a q := by sorry

theorem mmScale_charge (h : l≤a^2) (hd : bits d ≤ 2*(bits a+1)) (q : ℕ) :
    cosetFrontScale l d (2*q) ≤ 1536*mmScale l a q := by sorry

theorem mmCircuit_bound (hl : 0<l) (ha : 2≤a) (h : l≤a^2) (q : ℕ) :
    mmWidth l a q + (mmCircuit hl ha q).length ≤ 100000000000000*mmScale l a q := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Payload Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem input_fits (l a q : ℕ) : pvEncodedWidth l a ≤ widthFor l a q := by sorry

theorem output_fits (l a q : ℕ) : countSpan l a ≤ widthFor l a q := by sorry

attribute [local irreducible] convert mmCircuit mbStart

variable [NeZero l] [NeZero a]
theorem before (hl : 0<l) (ha : 2≤a) (hq : 0<q) (x : VariableInput l a) :
    ‖run (pvTie (mbStart hl ha) (mmCircuit hl ha q))
      (ReachPad ((mbStartIn l a).trans (Nat.le_add_right ..)) (pvEncoded ha x)) -
        ReachPad ((mmOut hl ha q).trans (Nat.le_add_left ..)) (mmDest ha x)‖ ≤ 2*(1/(q:ℝ)) := by sorry

theorem encode_run (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (hq : 0<q) (x : VariableInput l a) :
    ‖run (encode hl ha q) (ReachPad (input_fits l a q) (pvEncoded ha x)) -
      ReachPad (output_fits l a q) (counts ha x)‖ ≤ 2*(1/(q:ℝ)) := by sorry

theorem encode_reverse (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (hq : 0<q) (x : VariableInput l a) :
    ‖run (dagger (encode hl ha q)) (ReachPad (output_fits l a q) (counts ha x)) -
      ReachPad (input_fits l a q) (pvEncoded ha x)‖ ≤ 2*(1/(q:ℝ)) := by sorry

theorem encode_ok (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (hq : 0<q) :
    countAction l ha (encode hl ha q) (2*(1/(q:ℝ))) := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Tensor Segment Slab TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters size Q := by sorry

theorem slab_fast (hL : Fast L) (hA : Fast A) (hP : Fast P) (hO : Fast O) (hS : Fast S)
    (hf : Fast f) :
    Fast (fun z => slabSpace (hp z) (ha z) (hs z) (ho z) (f z)) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Walk l p d ha i k (pvTie T C) (δ+η) := by sorry

theorem Walk.append {C : Circuit N} (h : Walk l p d ha i j T δ) (h' : Walk l p d ha j k C η) :
    Walk l p d ha i k (T ++ C) (δ+η) := by sorry

theorem Walk.complete (h : Walk l p d ha 0 l T ε) : acts l p d ha T ε := by sorry

theorem Walk.range {C : ℕ → Circuit N} (hi : port l a p ≤ N)
    (h : ∀ i, i < t → Walk l p d ha (i*s) (i*s+s) (C i) ε) :
    Walk l p d ha 0 (t*s) ((List.range t).flatMap C) (t*ε) := by sorry

theorem walk_step (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (P : BinaryMap (digits l) (digits s)) (hc : clamped o P)
    (h : acts s p d ha T ε) (he : 0 ≤ ε) :
    Walk l p d ha o (o+s) (step hp ha hs ho P T) ε := by sorry

theorem walk_slab (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (ho : o+s ≤ l)
    (h : acts s p d ha T ε) (he : 0 ≤ ε) :
    Walk l p d ha o (o+s) (slab hp ha hs ho T) ε := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Payload Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => widthFor (f i) (g i) (e i)) := by sorry

theorem encode_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => widthFor (f i) (g i) (e i))
      (fun i => encode (hl i) (ha i) (e i)) := by sorry

theorem encode_reverse_print (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => widthFor (f i) (g i) (e i))
      (fun i => dagger (encode (hl i) (ha i) (e i))) := by sorry

theorem encode_bill (hl : 0<l) (ha : 2≤a) (q : ℕ) :
    widthFor l a q + (encode hl ha q).length =
      mbStartWidth l a + (mbStart hl ha).length +
      (mmWidth l a q + (mmCircuit hl ha q).length) +
      (wires l a + (convert hl ha).length) := by sorry

theorem encode_bound (hl : 0<l) (ha : 2≤a) (hlt : l ≤ a^2) (q : ℕ) :
    widthFor l a q + (encode hl ha q).length ≤
      10^15 * (a*a) * (SmallValid.bits a + LabelConversion.digits q + 1)^5 := by sorry

end FourierSchur.MainTensor.Payload

end
end

-- Main Tensor Segment Repack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (repack h T).length = T.length := by sorry

theorem repack_walk (h : n = m) {ha : 2 ≤ a} {T : Circuit n}
    (hT : Walk l p d ha i j T ε) : Walk l p d ha i j (repack h T) ε := by sorry

theorem repack_uniform (h : ∀ i, f i = g i) {T : ∀ i, Circuit (f i)}
    (hT : Uniform parameters f T) :
    Uniform parameters g (fun i => repack (h i) (T i)) := by sorry

theorem slice_fee (hs : 0 < s) (ho : o+s ≤ l) :
    (pvSlice l o s hs ho).count =
      2+(1+7*digits l)+(2+(2+(1+7*digits l)+(2+diffFee (digits l)+2)+4*digits s))+
        4*digits s := by sorry

theorem slab_same (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s)
    (ho : o+s ≤ l) (hr : r+s ≤ l) (N : ℕ) :
    slabSpace hp ha hs ho N = slabSpace hp ha hs hr N := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Body
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun z => body U (hl z) (ha z) (P z) (Q z) (S z)) := by sorry

theorem body_fast (hL : Fast L) (hA : Fast H) (hP : Fast P) (hQ : Fast Q)
    (hb : Fast (fun z => B (pvOpen z))) (hf : Fast f) :
    Fast (fun z => bodySpan B (L z) (H z) (P z) (Q z) (f z)) := by sorry

def bodyCharge (l a p q : ℕ) :=
  4*result a p + 2*pvBypassCharge l a q +
    2*(10^15 * (a*a) * (SmallValid.bits a + LabelConversion.digits q + 1)^5)

theorem body_charge (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (hl : 0 < l)
    (ha : 2 ≤ a) (p : ℕ) (hlt : l ≤ a^2) (hq : 10 ≤ q) (S : Circuit N) :
    bodySpan B l a p q N + (body U hl ha p q S).length ≤
      multiplicity l * (B (l,a,3*q)+(U (l,a,3*q)).length) + bodyCharge l a p q +
      (N+S.length) := by sorry

theorem body_action [NeZero l] (hl : 0 < l) (ha : 2 ≤ a) (hlt : l ≤ a^2)
    (hq : 10 ≤ q) (hδ : 0 ≤ δ) (hu : 2 ≤ l → pvShort l a (U (l,a,3*q)) δ)
    {S : Circuit N} (hs : shearAction l p d ha S ε) :
    acts l p d ha (body U hl ha p q S)
      ((multiplicity l:ℝ)*δ + (8*(1/(q:ℝ))+ε)) := by sorry

end FourierSchur.MainTensor

end
end
