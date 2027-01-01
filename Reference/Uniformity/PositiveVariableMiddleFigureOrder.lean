import Reference.CircuitAssembly.RowRead
import Reference.PulseGeneration.PathAccept
import Reference.AlphabetCircuits.CoherentBound
import Reference.CircuitPrimitives.SmallPrepareCircuit

-- Small Uniform Chronology Positive Variable Middle Figure Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical interpretation of the complete bypass from the capacity-word state -/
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

open VariableBack (loc cell page span frontMap gridMap pathMap locPos pathPos spanPos
  frontMap_print gridMap_print pathMap_print loc_fast span_fast cell_fast
  frontMap_run gridMap_run pathMap_run)
open TensorCall (Key tableauState InputWidth Header fixedSrc fixedDst)
open SchurFront (variableSource)
open PulseRoutePlace (transport transport_ket)

def pvEncodedOrder (n d : ℕ) :
    Fin (pvEncodedWidth n d) ≃ Fin (width (Header n)+InputWidth n d) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin (width (Header n)))) (pvOrder n d)).trans finSumFinEquiv)

def pvEncodedView (n d : ℕ) := transport (pvEncodedOrder n d).symm

theorem pvEncodedView_word (hd : 2≤d) (b : Bits (width (Header n)))
    (k : Fin (n+1)) (y : Word k.val d) :
    join b (SchurFront.variableWord hd k y) ∘ pvEncodedOrder n d = join b (pvWord hd k y) := by sorry

variable [NeZero n]

theorem pvEncoded_order (hd : 2≤d) (x : VariableInput n d) :
    pvEncodedView n d (TensorCall.encoded hd x) = pvEncoded hd x := by sorry

theorem pvEncoding_order {hn : 2≤n} {hd : 2≤d} {A : Circuit N}
    (he : pvEncodingAction hn hd ε A) (hi : pvSourceSpan n d ≤ N) (ho : pvEncodedWidth n d ≤ N)
    (x : VariableInput n d) :
    ‖run A (ReachPad hi (pvOrdered n d (variableSource hd x))) -
      ReachPad ho (pvEncodedView n d (TensorCall.encoded hd x))‖ ≤ ε ∧
    ‖run (dagger A) (ReachPad ho (pvEncodedView n d (TensorCall.encoded hd x))) -
      ReachPad hi (pvOrdered n d (variableSource hd x))‖ ≤ ε := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two exact uniformly generated tensor routing stages -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

open TensorCall (Key Header header)
open TensorPad (T tag)
open VariableBack (loc loc_fast)
open SchurFront (VariableInput)

theorem mbTag_bound (hl : 0<l) (h : l≤a^2) :
    pvTagWidth l ≤ 10*l*(bits a+1) := by sorry

theorem mbHeader_lengths (hl : 0<l) (h : l≤a^2) :
    pvEncodedWidth l a ≤ 13*l*(bits a+1) ∧
    mbInWidth l a ≤ 12*l*(bits a+1) ∧
    mbCellFee l a*l ≤ 21*l*(bits a+1) := by sorry

theorem mbStart_bound (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    mbStartWidth l a + (mbStart hl ha).length ≤ 500*l*(bits a+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Arbitrary joint matrix and word amplitudes, including the zero length component and all blank wires. -/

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

variable {E : Circuit m} {D : Circuit n} {S : Circuit N}

def acts (l p d : ℕ) (ha : 2 ≤ a) (T : Circuit N) (ε : ℝ) : Prop :=
  ∃ h : port l a p ≤ N, ∀ x : Input l a p d,
    ‖run T (ReachPad h (view l a p (exactInput ha x))) -
      ReachPad h (view l a p (exactOutput ha x))‖ ≤ ε ∧
    ‖run (dagger T) (ReachPad h (view l a p (exactOutput ha x))) -
      ReachPad h (view l a p (exactInput ha x))‖ ≤ ε

variable [NeZero l]

theorem joint (ha : 2 ≤ a) (z : VariableInput l a → Space k)
    {hi : pvSourceSpan l a ≤ m} {ho : pvEncodedWidth l a ≤ m}
    {hd : pvEncodedWidth l a ≤ n} {hc : k ≤ n} {hs : result a p + k ≤ N}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (he : ∀ v, ‖run E (ReachPad hi (pvSource ha v)) - ReachPad ho (pvEncoded ha v)‖ ≤ δ)
    (hp : ∀ v, ‖run D (ReachPad hd (pvEncoded ha v)) - ReachPad hc (z v)‖ ≤ η)
    (hm : ∀ w : Sample l a p d,
      ‖run S (ReachPad hs (controlled matrix (z ∘ w.src) w.weight)) -
        ReachPad hs (controlled matrix (z ∘ w.dst) w.weight)‖ ≤ ε) :
    acts l p d ha (assemble a p E D S) (2*δ+(2*η+ε)) := by sorry

omit [NeZero l] in
theorem acts_mono {ha : 2 ≤ a} {T : Circuit N} (h : acts l p d ha T δ) (he : δ ≤ ε) :
    acts l p d ha T ε := by sorry

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A binary choice of printers with unrelated work registers and gate counts -/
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

def pvChoice (t : Bool) (A : Circuit n) (D : Circuit m) : Σ k, Circuit k :=
  if t then ⟨n,A⟩ else ⟨m,D⟩

theorem pvChoice_uniform {A : ∀ i, Circuit (f i)} {D : ∀ i, Circuit (g i)}
    (ht : Fast v) (ha : Uniform parameters f A) (hd : Uniform parameters g D) :
    Uniform parameters (fun i => (pvChoice (v i) (A i) (D i)).1)
      (fun i => (pvChoice (v i) (A i) (D i)).2) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Axes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The selected interval within the actual word and the complementary positions. -/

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

def count (o s k : ℕ) := min (k-o) s

def active (o s : ℕ) (i : Fin k) : Prop := o ≤ i.val ∧ i.val < o+s

abbrev Outside (o s k : ℕ) := {i : Fin k // ¬ active o s i}
abbrev Rest (o s k a : ℕ) := Outside o s k → Fin a

def position (o s k : ℕ) (i : Fin (count o s k)) : Fin k :=
  ⟨o+i.val,by have hi : i.val < min (k-o) s := i.isLt; omega⟩

theorem inside (i : Fin (count o s k)) : active o s (position o s k i) := by sorry

theorem offsets (i : Fin k) (h : active o s i) : i.val-o < count o s k := by sorry

def address (o s k : ℕ) : Outside o s k ⊕ Fin (count o s k) ≃ Fin k :=
  Equiv.ofBijective (Sum.elim Subtype.val (position o s k)) <| by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · have he : x.val = position o s k y := h
        exact False.elim (x.property (he.symm ▸ inside y))
      · have he : y.val = position o s k x := h.symm
        exact False.elim (y.property (he.symm ▸ inside x))
      · apply congrArg Sum.inr
        apply Fin.ext
        exact Nat.add_left_cancel (congrArg Fin.val h : o + x.val = o + y.val)
    · intro i
      by_cases hi : active o s i
      · refine ⟨Sum.inr ⟨i.val-o,offsets i hi⟩,?_⟩
        apply Fin.ext
        exact Nat.add_sub_of_le hi.1
      · exact ⟨Sum.inl ⟨i,hi⟩,rfl⟩

def split (o s k a : ℕ) : Word k a ≃ Rest o s k a × Word (count o s k) a :=
  (Equiv.arrowCongr (address o s k).symm (Equiv.refl (Fin a))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem split_rest (x : Word k a) (i : Outside o s k) :
    (split o s k a x).1 i = x i.val := by sorry

theorem split_here (x : Word k a) (i : Fin (count o s k)) :
    (split o s k a x).2 i = x (position o s k i) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Valid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual packet order is exactly the one required by the grouped pulse. No permutation gates are assumed for abstract matrix encodings. -/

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

open DigitalPulse.Edge.Binary.Order (letterOrder letters direct outSize letters_width
  matrixOrder tensorOrder interpreted)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseRoutePlace (transport)
open OriginalAlphabet.RowMove (combine)

theorem cast_pair {e : Fin i ≃ Fin j} (eq : n = m) (f : Fin m ≃ Fin k)
    (hn : i+n ≤ N) (hm : i+m ≤ N) (x : Space (j+k)) :
    ReachPad hn (transport (combine e ((finCongr eq).trans f)).symm x) =
    ReachPad hm (transport (combine e f).symm x) := by sorry

theorem tensor_pad (h : port (a^2) a p ≤ N) (h' : outSize a p ≤ N)
    (x : Space (BitCircuit.width (Block a p) + TensorCall.InputWidth (a^2) a)) :
    ReachPad h' (transport (tensorOrder a p).symm x) = ReachPad h (view (a^2) a p x) := by sorry

theorem valid {ha : 2 ≤ a} {T : Circuit N}
    (h : acts (a^2) (fractionAt d+3) (fractionAt d) ha T ε) :
    Valid ha d T ε := by sorry

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Type
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One bypass family including physical capacity one -/
set_option autoImplicit false
set_option maxHeartbeats 160000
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

def pvSelectWidth (t : Bool) (n m : ℕ) := if t then n else m

def pvSelect (t : Bool) (A : Circuit n) (D : Circuit m) : Circuit (pvSelectWidth t n m) :=
  match t with
  | true => A
  | false => D

theorem pvSelect_uniform {A : ∀ i, Circuit (f i)} {D : ∀ i, Circuit (g i)}
    (ht : Fast v) (ha : Uniform parameters f A) (hd : Uniform parameters g D) :
    Uniform parameters (fun i => pvSelectWidth (v i) (f i) (g i))
      (fun i => pvSelect (v i) (A i) (D i)) := by sorry

def pvIsTiny (x : pvParameter) := decide (x.1<2)

theorem pvIsTiny_fast : Fast (fun j => pvIsTiny (pvOpen j)) := by sorry

def pvBypassSpace (B : pvParameter → ℕ) (x : pvParameter) :=
  pvSelectWidth (pvIsTiny x) (pvTinyEncoderWidth (max 2 x.2.1)) (pvEncoderSpace B x)

def pvBypass (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (x : pvParameter) :
    Circuit (pvBypassSpace B x) :=
  pvSelect (pvIsTiny x) (pvTinyEncoder (le_max_left 2 x.2.1)) (pvEncoderProgram U x)

theorem pvBypass_uniform (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvBypassSpace B) (pvBypass U) := by sorry

theorem pvBypass_reverse_uniform (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (pvBypassSpace B) (fun x => dagger (pvBypass U x)) := by sorry

theorem pvEncode_fast (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Fast (fun z => pvEncode (f z,g z,h z)) := by sorry

theorem pvBypassSpace_fast (hb : Fast (fun z => B (pvOpen z))) :
    Fast (fun z => pvBypassSpace B (pvOpen z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary packet as an explicit sum over retained Hamiltonians, lengths and words. -/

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
open TensorCall (Raw transform)
open PulseRoutePlace (transport_ket)
open OriginalAlphabet.RowMove (join_order tagged_ket)
open DigitalPulse.Edge.Binary.Order (matrix_read)
open SmallCycleControl (tagged)

def label (ha : 2 ≤ a) (H : Block a p) (k : Fin (l+1)) (y : Word k.val a) : Bits (port l a p) :=
  join (matrix H) (pvWord ha k y)

def packet (ha : 2 ≤ a) (x : Block a p → Raw l a) : Space (port l a p) :=
  ∑ H, ∑ k, ∑ y, x H k y • ket (label ha H k y)

theorem view_basis (ha : 2 ≤ a) (H : Block a p) (k : Fin (l+1)) (y : Word k.val a) :
    view l a p (tagged (BitCircuit.code H) (ket (SchurFront.variableWord ha k y))) =
      ket (label ha H k y) := by sorry

theorem view_packet (ha : 2 ≤ a) (x : Block a p → Raw l a) :
    view l a p (TensorCall.physical ha BitCircuit.code x) = packet ha x := by sorry

theorem packet_smul (ha : 2 ≤ a) (z : ℂ) (x : Block a p → Raw l a) :
    packet ha (z • x) = z • packet ha x := by sorry

theorem packet_zero (ha : 2 ≤ a) : packet ha (0 : Block a p → Raw l a) = 0 := by sorry

theorem transform_smul (z : ℂ) (x : Block a p → Raw l a) :
    transform (target d) (z • x) = z • transform (target d) x := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Piece
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A contiguous subword is a genuine tensor-power input even when its active length is zero. -/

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

def piece (o s k : ℕ) (A : TensorCall.Mat a) : Table k a :=
  fun i => if active o s i then A else 1

theorem left_factor (A : TensorCall.Mat a) (x y : Word k a) :
    (∏ i : Outside o s k, piece o s k A i.val (x i.val) (y i.val)) =
      if (split o s k a x).1 = (split o s k a y).1 then 1 else 0 := by sorry

theorem kernel (o s : ℕ) (A : TensorCall.Mat a) (x y : Word k a) :
    tensor (piece o s k A) x y =
      if (split o s k a x).1 = (split o s k a y).1 then
        HighestWeight.powerMatrix (count o s k) A (split o s k a x).2 (split o s k a y).2
      else 0 := by sorry

def fetch (v : Word k a → ℂ) (z : Rest o s k a) (u : Word (count o s k) a) :=
  v ((split o s k a).symm (z,u))

theorem extract (A : TensorCall.Mat a) (v : Word k a → ℂ) (z : Rest o s k a) :
    fetch (act (piece o s k A) v) z = SlotBlocks.tensor (count o s k) A (fetch v z) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary composition of all four recursive invocations with the two directions of the occupation converter and one shear. -/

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

abbrev wires (B : pvParameter → ℕ) (l a p q n N : ℕ) :=
  span a p (pvBypassSpace B (l,a,q)) n N

def program (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (l a p q : ℕ) (D : Circuit n) (S : Circuit N) : Circuit (wires B l a p q n N) :=
  assemble a p (pvBypass U (l,a,q)) D S

theorem program_uniform {D : ∀ z, Circuit (g z)} {S : ∀ z, Circuit (h z)}
    (hl : Fast L) (ha : Fast H) (hp : Fast P) (hq : Fast Q)
    (hu : Uniform params (fun x => W x.1+B x) U)
    (hd : Uniform parameters g D) (hs : Uniform parameters h S) :
    let size := fun z => wires B (L z) (H z) (P z) (Q z) (g z) (h z)
    let prog := fun z => program U (L z) (H z) (P z) (Q z) (D z) (S z)
    Uniform parameters size prog ∧ Uniform parameters size (fun z => dagger (prog z)) := by sorry

theorem wires_fast (hl : Fast L) (ha : Fast H) (hp : Fast P) (hq : Fast Q)
    (hb : Fast (fun z => B (pvOpen z))) (hd : Fast g) (hs : Fast h) :
    Fast (fun z => wires B (L z) (H z) (P z) (Q z) (g z) (h z)) := by sorry

end FourierSchur.MainTensor

end
end

-- Small Uniform Chronology Multiset Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4 on consecutive little-endian word registers -/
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

def msRaw (x : Word n d) : Bits (digitLength n d) := code (Packed.mk x)

theorem msWord_fit (n d : ℕ) : digitLength n d ≤ SchurCode.wires n d := by sorry

def msStart (ψ : Row n d) : Space (digitLength n d) :=
  ∑ μ : Contents n d, ψ μ • ket (msRaw μ.val)

def msFinish (ψ : Row n d) : Space (digitLength n d) :=
  ∑ x : Word n d, symmetric n (Fin d) ψ x • ket (msRaw x)

def msMiddle (ψ : Row n d) : Space (packedMiddleWidth n d) :=
  ∑ μ : Contents n d, ψ μ • amp (Perm n) •
    ∑ g : Perm n, ket (cosetRecord μ g)

theorem msStart_norm (ψ : Row n d) : ‖msStart ψ‖ = ‖ψ‖ := by sorry

theorem msFinish_norm (ψ : Row n d) : ‖msFinish ψ‖ = ‖ψ‖ := by sorry

theorem msTiny_eq (hn : n≤1) (ψ : Row n d) : msStart ψ = msFinish ψ := by sorry

theorem msFinish_scale (ψ : Row n d) (z : ℂ) : msFinish (z • ψ) = z • msFinish ψ := by sorry

theorem msMiddle_scale (ψ : Row n d) (z : ℂ) : msMiddle (z • ψ) = z • msMiddle ψ := by sorry

def msUnit (ψ : Row n d) (hψ : ‖ψ‖=1) : UnitInput n d :=
  ⟨fun x => symmetric n (Fin d) ψ x,by
    have hu := (symmetric n (Fin d)).norm_map ψ
    rw [hψ] at hu
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [SchurCode.load_norm_sq,← EuclideanSpace.norm_sq_eq (symmetric n (Fin d) ψ),hu,one_pow]⟩

theorem msMiddle_eq (ψ : Row n d) (hψ : ‖ψ‖=1) :
    packedMiddleInput (msUnit ψ hψ) = msMiddle ψ := by sorry

theorem msWord_eq (x : Word n d) :
    ReachPad (msWord_fit n d) (ket (msRaw x)) = ket (SchurCode.input x) := by sorry

theorem msFinish_eq (ψ : Row n d) (hψ : ‖ψ‖=1) :
    ReachPad (msWord_fit n d) (msFinish ψ) =
      GateBounds.load (SchurCode.code n d).input (msUnit ψ hψ).val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Bypass Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical spans and costs of the joint capacity family -/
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

theorem pvBypass_fit (B : pvParameter → ℕ) (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) :
    pvSourceSpan n d ≤ pvBypassSpace B (n,d,q) ∧
    pvEncodedWidth n d ≤ pvBypassSpace B (n,d,q) := by sorry

def pvBypassCharge (n d q : ℕ) := 3*pvCost n d q+16*GateBounds.bits d

def pvCostAt (limit : ℕ) (C : Circuit N) := N+C.length ≤ limit

theorem pvCostAt_select (u : ℕ) (t : Bool) (A : Circuit n) (D : Circuit m)
    (hA : t=true → pvCostAt u A) (hD : t=false → pvCostAt u D) :
    pvCostAt u (pvSelect t A D) := by sorry

theorem pvBypass_cost (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) :
    pvBypassSpace B (n,d,q)+(pvBypass U (n,d,q)).length ≤
      2*B (n,d,3*q)+2*(U (n,d,3*q)).length+pvBypassCharge n d q := by sorry

theorem pvLengthAt_select (u : ℕ) (t : Bool) (A : Circuit n) (D : Circuit m)
    (hA : t=true → A.length≤u) (hD : t=false → D.length≤u) :
    (pvSelect t A D).length ≤ u := by sorry

theorem pvBypass_length (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    (hn : 1≤n) (hd : 2≤d) (hq : 10≤q) :
    (pvBypass U (n,d,q)).length ≤ 2*(U (n,d,3*q)).length+pvBypassCharge n d q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Slice Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Direct comparison and truncated subtraction on variable-length headers -/
set_option autoImplicit false
set_option maxHeartbeats 250000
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

def pvSliceLess (w j : ℕ) : BinaryMap w 1 :=
  ⟨2+(1+7*w),concatAt 2 firstPair (compareRows (w+2) id (fixedWord w j)),
    (fun _ => w+2+7*w),Nat.succ_pos _,concat_safe (firstPair_safe _)
      (compare_safe (fun _ hi => hi.trans_le (Nat.le_add_right ..)) (fixedWord_safe _ _ _)),
    by intro _ _; dsimp; omega⟩

def pvSliceDiff (w j : ℕ) (ht : 0<t) (h : t≤w) : BinaryMap w t :=
  ⟨2+diffFee w,concatAt 2 firstPair (diffRows (w+2) w w id (fixedWord w j)),diffWord (w+2) w,
    ht,concat_safe (firstPair_safe _)
      (diff_safe le_rfl (fun _ hi => hi.trans_le (Nat.le_add_right ..)) (fixedWord_safe _ _ _)),
    by rw [← Nat.add_assoc]; intro i hi; exact diff_before _ _ _ (hi.trans_le h)⟩

theorem pvSliceLess_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun i => pvSliceLess (f i) (g i)) := by sorry

theorem pvSliceDiff_print (hf : Fast f) (hg : Fast g)
    (ht : ∀ i, 0<h i) (he : ∀ i, h i ≤ f i) :
    BinaryPrinted (fun i => pvSliceDiff (f i) (g i) (ht i) (he i)) := by sorry

theorem pvSliceNat (k : Fin (m+1)) : k.val < 2^digits m := by sorry

theorem pvSliceRead (k : Fin (m+1)) {v : ℕ → Bool} (hv : AtBits v 0 (code k)) :
    Encodes v (digits m) id k.val := by sorry

theorem pvSliceLess_run (k : Fin (m+1)) (hj : j≤m) :
    ComputesBits (pvSliceLess (digits m) j) (code k) (positiveBool (decide (k.val < j))) := by sorry

def pvSliceValue (w t x y : ℕ) : Bits t :=
  fun i => (BitVec.ofNat w x - BitVec.ofNat w y).toNat.testBit i.val

theorem pvSliceDiff_raw (ht : 0<t) (h : t≤digits m) (k : Fin (m+1)) (j : ℕ) :
    ComputesBits (pvSliceDiff (digits m) j ht h) (code k)
      (pvSliceValue (digits m) t k.val j) := by sorry

theorem pvSliceValue_eq {s : ℕ} (k : Fin (m+1)) (hj : j≤m) (hk : j≤k.val) (hz : k.val-j≤s) :
    pvSliceValue (digits m) (digits s) k.val j =
      code (⟨k.val-j,by omega⟩ : Fin (s+1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Tensor Segment Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The tensor contract is homogeneous on each fixed value of the spectator. This formulation allows zero-amplitude fibers. -/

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

open TensorCall (Raw transform)

def weight2 (x : Block a p → Raw l a) := ∑ H, ∑ k, ∑ y, ‖x H k y‖^2

theorem weight2_nonneg (x : Block a p → Raw l a) : 0 ≤ weight2 x := by sorry

theorem weight2_smul (z : ℂ) (x : Block a p → Raw l a) :
    weight2 (z • x) = ‖z‖^2 * weight2 x := by sorry

theorem weight2_zero (x : Block a p → Raw l a) (h : weight2 x = 0) : x = 0 := by sorry

theorem weighted {ha : 2 ≤ a} {T : Circuit N} (hi : port l a p ≤ N)
    (h : acts l p d ha T ε) (x : Block a p → Raw l a)
    (hv : ∀ H, x H ≠ 0 → IsSelfAdjoint (decode d H) ∧ ‖decode d H‖ ≤ 1) :
    ‖run T (ReachPad hi (packet ha x)) -
      ReachPad hi (packet ha (transform (target d) x))‖^2 ≤ ε^2 * weight2 x := by sorry

end Segment

end FourierSchur.MainTensor

end
end
