import Reference.Uniformity.PositiveVariableMiddlePrepare
import Reference.Uniformity.PositiveCostJoinLog
import Reference.CircuitAssembly.ConstantFactor
import Reference.RowOperations.RowCircuitGeneratorInput

-- Small Uniform Chronology Positive Variable Middle Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One literal sublist in both directions, including the short adjoint -/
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

theorem pvAfter_dagger (m : ℕ) (A : Circuit n) :
    dagger (pvAfter m A) = pvAfter m (dagger A) := by sorry

theorem pvBefore_dagger (m : ℕ) (A : Circuit n) :
    dagger (pvBefore m A) = pvBefore m (dagger A) := by sorry

theorem pvMiddle_dagger (d : ℕ) (c : Circuit (W n+b)) :
    dagger (pvMiddle d c) = pvMiddle d (dagger c) := by sorry

theorem pvOne_dagger (d q N : ℕ) (c : Circuit (W n+b)) :
    dagger (pvOne d q N c) = pvOne d q N (dagger c) := by sorry

abbrev pvPre (hn : 2≤n) (hd : 2≤d) (q b : ℕ) :=
  pvPrelude hn hd (6*q) b (psDecoderWidth n (d+n) (6*q))

abbrev pvPost (hn : 2≤n) (hd : 2≤d) (q b : ℕ) :=
  pvEpilogue hn hd (6*q) b (psDecoder hn (pvFits hd n) (6*q))

abbrev pvQuery (d q : ℕ) (c : Circuit (W n+b)) :=
  pvOne d (6*q) (psDecoderWidth n (d+n) (6*q)) c

def pvSplit (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (A : Circuit N) : Prop :=
  HEq A (pvPre hn hd q b ++ (pvQuery d q c ++ pvPost hn hd q b)) ∧
  HEq (dagger A) (dagger (pvPost hn hd q b) ++ pvQuery d q (dagger c) ++
    dagger (pvPre hn hd q b))

theorem pvSchur_split (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) :
    pvSplit hn hd q c (pvSchur hn hd q c) := by sorry

theorem pvSplit_transfer {c : Circuit (W n+b)} {D : Circuit m} {A : Circuit N}
    {hn : 2≤n} {hd : 2≤d} (hm : m=N) (he : HEq D A) (hA : pvSplit hn hd q c A) :
    pvSplit hn hd q c D := by sorry

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvProgram_split (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    pvSplit hn hd q (U (n,d,3*q)) (pvProgram U (n,d,q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed-length height-restricted call suffices for the Schur circuit -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open NandCompiler (zeros)
open SchurCode (pack)

open SchurSlice (W Sorted src dst block)
open Tableaux GateBounds
variable {n d q a : ℕ} {δ : ℝ} {F : Circuit (W n+a)}

theorem cosetMiddle_fixed (hf : psFixedCall d F δ) (hδ : 0≤δ) :
    JoinerMiddleAction d F δ := by sorry

theorem joiner_fixed {N : ℕ} {R : BlockFlow N} {C : Circuit N} {η : ℝ}
    (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hf : psFixedCall d F δ) (hδ : 0≤δ) :
    CleanImplements (joiner n d q F C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) := by sorry

theorem psSchur_fixed (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (hf : psFixedCall d F δ) (hδ : 0≤δ) :
    CleanImplements (psSchur hn hd q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Short Generated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform signed transposition for every nonnegative radius exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShort
open SmallUniform Model Model.Generation Transpose SignSortTrace
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
variable {n m k b d L w t N : ℕ}

open Recursion (weight radius radius_one)
open GateBounds (narrow short)
open FourierSchur.Uniform (Instance params)
variable {p c C : ℝ}

theorem budget (hp : 0 ≤ p) (hC : 0 < C) (hn : 2 ≤ n) (hw : 1 ≤ w) (hq : 10 ≤ t)
    {g : ℝ} (hg : g ≤ weight p n w * (C * Real.log (2 * (n:ℝ) * t)^c)) :
    g + SignComplete.cost n ≤ weight p n w * ((C+1) * Real.log (2 * (n:ℝ) * t)^(max c 43)) := by sorry

theorem generated (hp : 0 ≤ p) (hC : 0 < C)
    (h : FourierSchur.Uniform.generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v)
      (weight p) C c) :
    FourierSchur.Uniform.generated (short Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v)
      (weight p) (C+1) (max c 43) := by sorry

end FourierSchur.MainShort

end
end

-- Small Uniform Chronology Positive Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Height restriction to Schur transformation preserving binary generation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

theorem psOracle_error (hq : 10≤q) :
    1/((6*q:ℕ):ℝ) + 1/((3*q:ℕ):ℝ) + 1/((6*q:ℕ):ℝ) ≤ 1/(q:ℝ) := by sorry

theorem psProgram_fit (B : Instance → ℕ) (x : Instance) :
    SchurCode.wires x.1 x.2.1≤psProgramWidth B x := by sorry

abbrev psCompiledExtra (B : Instance → ℕ) := psInstanceExtra (psProgram_fit B)
abbrev psCompiled (U : ∀ x : Instance, Circuit (W x.1+B x)) :=
  psInstance (psProgram_fit B) (psProgram U)

theorem psCompiled_uniform (h : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (fun x => SchurCode.wires x.1 x.2.1 + psCompiledExtra B x) (psCompiled U) := by sorry

theorem psCompiled_length (hn : 2≤n) (hd : 2≤d) (U : ∀ x : Instance, Circuit (W x.1+B x)) (q : ℕ) :
    (psCompiled U (n,d,q)).length = (U (n,d,3*q)).length+psOutside hn hd (6*q) := by sorry

theorem psCompiled_task (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hf : psRestricted d (U (n,d,3*q)) (1/((3*q:ℕ):ℝ))) :
    ∀ s t : Space (SchurCode.wires n d), (GateBounds.schur Main.data n d).valid s t → ‖s‖=1 →
      ‖run (psInstance (psProgram_fit B) (psProgram U) (n,d,q)) (clean _ (psInstanceExtra (psProgram_fit B) (n,d,q)) s) -
        clean _ (psInstanceExtra (psProgram_fit B) (n,d,q)) t‖ ≤ 1/(q:ℝ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Query-independent costs, uniform printing and coherent action for the same list -/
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

theorem pvDagger_length (C : Circuit N) : (dagger C).length = C.length := by sorry

def pvResult (hn : 2≤n) (hd : 2≤d) (q : ℕ) (ε cost : ℝ)
    (c : Circuit (W n+b)) (D : Circuit N) : Prop :=
  pvSplit hn hd q c D ∧
  (pvQuery d q c).length = c.length ∧
  (pvPre hn hd q b).length + (pvPost hn hd q b).length = pvOutside hn hd q ∧
  D.length = c.length + pvOutside hn hd q ∧
  (dagger D).length = c.length + pvOutside hn hd q ∧
  (pvOutside hn hd q:ℝ) ≤ cost ∧ (N:ℝ) + pvOutside hn hd q ≤ b + cost ∧
  pvAction hn hd ε D

theorem pvWorkspace (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    pvProgramWidth B (n,d,q)+pvOutside hn hd q ≤ B (n,d,3*q)+pvCost n d q := by sorry

theorem pvProgram_result {cost : ℝ} (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hc : pvShort n d (U (n,d,3*q)) δ) (hδ : 0≤δ) (hε : δ≤ε/3)
    (he : 1/(q:ℝ)≤ε) (hcost : (pvCost n d q:ℝ) ≤ cost) :
    pvResult hn hd q ε cost (U (n,d,3*q)) (pvProgram U (n,d,q)) := by sorry

def pvGenerated (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :=
  Uniform params (pvProgramWidth B) (pvProgram U) ∧
  Uniform params (pvProgramWidth B) (fun x => dagger (pvProgram U x))

theorem pvGenerated_of (hu : Uniform params (fun x => W x.1+B x) U) : pvGenerated U := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Weighted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform Schur generation from the identical height weight plus alphabet reading -/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

theorem psGenerated_emit {F : ℕ → ℕ → ℝ}
    {A : Instance → ℕ} {Z : ∀ x : Instance, Circuit (SchurCode.wires x.1 x.2.1 + A x)}
    (h : Uniform params (fun x => SchurCode.wires x.1 x.2.1+A x) Z)
    (hc : ∀ (n d q : ℕ), 2≤n → 2≤d → 10≤q →
      ((Z (n,d,q)).length:ℝ) ≤ F n d * (C₀ * Real.log (2*(n:ℝ)*q)^c₀))
    (hv : ∀ (n d q : ℕ), 2≤n → 2≤d → 10≤q →
      ∀ s t : Space (SchurCode.wires n d), (schur Main.data n d).valid s t → ‖s‖=1 →
        ‖run (Z (n,d,q)) (clean _ (A (n,d,q)) s) - clean _ (A (n,d,q)) t‖ ≤ 1/(q:ℝ)) :
    generated (schur Main.data) (fun n d => 2≤n ∧ 2≤d) F C₀ c₀ := by sorry

theorem psOutside_binary :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ (hn : 2≤n) (hd : 2≤d), 10≤q →
      (psOutside hn hd (6*q):ℝ) ≤ K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by sorry

theorem psGenerated_from_short (hC : 0<C₀) (hc : 0<c₀) (hK : 0<K)
    (he : ∀ n d q : ℕ, ∀ (hn : 2≤n) (hd : 2≤d), 10≤q →
      (psOutside hn hd (6*q):ℝ) ≤ K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s)
    (hw : ∀ n d, 0≤T₀ n d)
    (hg : generated (short Main.data) (fun n v => 2≤n ∧ 1≤v) T₀ C₀ c₀) :
    generated (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
      (fun n d => (n:ℝ)*GateBounds.bits d + T₀ n d) (psCostConstant C₀ c₀ K) (c₀+(s:ℝ)) := by sorry

/-- Once the height-restricted family has the weighted estimate, the
same bound propagates to Schur with one additive alphabet term. -/
theorem psWeighted (τ : ℝ) (hC : 0<C₀) (hc : 0<c₀)
    (hg : generated (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (τ-2)) C₀ c₀) :
    ∃ C' c' : ℝ, 0<C' ∧ 0<c' ∧
    generated (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
      (fun n d => (n:ℝ)*GateBounds.bits d+weight (τ-2) n d) C' c' := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1 and Algorithm 4.1 on the coherent direct sum of all lengths -/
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

theorem pvAlgorithm41 :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (B : pvParameter → ℕ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)),
        Uniform params (fun x => W x.1+B x) U →
        pvGenerated U ∧
        ∀ n d : ℕ, ∀ (hn : 2≤n) (hd : 2≤d) (ε : ℝ), 0<ε → ε≤1/10 →
          pvShort n d (U (n,d,3*⌈1/ε⌉₊)) (ε/3) →
          pvResult hn hd ⌈1/ε⌉₊ ε (K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s)
            (U (n,d,3*⌈1/ε⌉₊)) (pvProgram U (n,d,⌈1/ε⌉₊)) := by sorry

theorem pvLemma31 :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (B : pvParameter → ℕ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)),
        Uniform params (fun x => W x.1+B x) U → pvOracle U →
        pvGenerated U ∧
        ∀ n d : ℕ, ∀ (hn : 2≤n) (hd : 2≤d) (ε : ℝ), 0<ε → ε≤1/10 →
          pvResult hn hd ⌈1/ε⌉₊ ε (K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s)
            (U (n,d,3*⌈1/ε⌉₊)) (pvProgram U (n,d,⌈1/ε⌉₊)) := by sorry

theorem pvLemma31_binary :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (B : pvParameter → ℕ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)),
        Uniform params (fun x => W x.1+B x) U → pvOracle U →
        pvGenerated U ∧
        ∀ n d q : ℕ, ∀ (hn : 2≤n) (hd : 2≤d), 10≤q →
          pvResult hn hd q (1/(q:ℝ)) (K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s)
            (U (n,d,3*q)) (pvProgram U (n,d,q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Statement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Common constants for the final four uniform estimates -/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

theorem psCompleteStatement (τ : ℝ) (hC : 0<C₀) (hc : 0<c₀)
    (hf : generated (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
      (fun n _ => (n:ℝ)^((2+(τ-2))/2)) C₀ c₀)
    (hn : generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (τ-2)) C₀ c₀)
    (hs : generated (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (τ-2)) C₀ c₀) :
    statement Main.data τ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tiny Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Schur amplitudes at zero and one letter are positive unit entries -/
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

open CanonicalGT (amplitude)
variable {s : Shape k}

theorem pvTiny_eq (hk : k≤1) (i j : Fin k) : i=j := by sorry

theorem pvTiny_refines (hk : k≤1) (G : SSYT s d) (P : SYT s) : Refines G P := by sorry

theorem pvTiny_off (hk : k≤1) (G : SSYT s d) (P : SYT s)
    {x : Word k d} (hx : x ≠ letters G) : amplitude G P x = 0 := by sorry

theorem pvTiny_unit (hk : k≤1) (G : SSYT s d) (P : SYT s) :
    amplitude G P (letters G)=1 := by sorry

theorem pvTiny_basis (hk : k≤1) (l : SchurLabel k d) (x : Word k d) :
    Canonical.basis l x = if x=letters l.2.1 then 1 else 0 := by sorry

theorem pvTiny_sum (hk : k≤1) (f : Word k d → ℂ) (X : Word k d → Space N) :
    (∑ x, f x • X x) =
      ∑ l : SchurLabel k d, Canonical.transform f l • X (letters l.2.1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Swap Final
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One common pair of constants for the unrestricted, width, height and
Schur bounds, including the transfer with exponent two. All four forward
and reverse machines are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.MainSwap
open GateBounds Recursion
open FourierSchur.Uniform (generated statement)
variable {p C c C' c' : ℝ}

theorem finish (hC : 0<C) (hc : 0<c) (hC' : 0<C') (_hc' : 0<c')
    (hn : generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (p-2)) C c)
    (hs : generated (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (p-2)) C' c') :
    statement Main.data p := by sorry

end FourierSchur.MainSwap

end
end

-- Small Uniform Chronology Positive Capacity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bound all exterior workspace and all exterior gates independently of the oracle -/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

theorem psFront_budget (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    cosetFrontWidth n d q+(cosetFront n d q).length ≤
      n*(bits d+1)*(163000000*(psClock n q)^5) := by sorry

theorem psWidth_eq (n d q a : ℕ) :
    psSchurWidth n d q a = SchurCode.wires n d +
      (cosetFrontWidth n d q + (packedMiddleWidth n d+a) + psDecoderWidth n d q) := by sorry

theorem psCapacity_bound {A E X Y M W₀ B₀ D : ℕ}
    (hx : X+A≤B₀) (hy : Y+E≤D) (hm : M≤X) (hw : W₀≤X) (a : ℕ) :
    W₀+(X+(M+a)+Y)+(A+E) ≤ a+3*(B₀+D) := by sorry

def psWorkspaceFee (L : ℕ) := 3*psOutsideFee L

theorem psWorkspaceFee_poly : IsPolynomial psWorkspaceFee := by sorry

theorem psCapacity (hn : 2≤n) (hd : 2≤d) (q a : ℕ) :
    psSchurWidth n d q a + psOutside hn hd q ≤ a+n*(bits d+1)*psWorkspaceFee (psClock n q) := by sorry

theorem psOutside_scale (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psOutside hn hd q ≤ n*(bits d+1)*psWorkspaceFee (psClock n q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tiny Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The one-cell record has no physical position fields -/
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

open NandCompiler (left right join_left join_right bits_ext)

def pvTinySame (x : Bits i) (y : Bits j) := i=j ∧ HEq x y

theorem pvTiny_trans {x : Bits i} {y : Bits j} {z : Bits k}
    (h : pvTinySame x y) (h' : pvTinySame y z) : pvTinySame x z := by sorry

theorem pvTiny_left (x : Bits i) (y : Bits j) (h : i=0) : pvTinySame (join x y) y := by sorry

theorem pvTiny_right (x : Bits i) (y : Bits j) (h : j=0) : pvTinySame (join x y) x := by sorry

theorem pvTiny_join (x : Bits i) {y : Bits j} {z : Bits k}
    (h : pvTinySame y z) : pvTinySame (join x y) (join x z) := by sorry

theorem pvTiny_pack {x : Fin n → Bits i} {y : Fin n → Bits j} (hn : 0<n)
    (h : ∀ t, pvTinySame (x t) (y t)) : pvTinySame (SchurCode.pack x) (SchurCode.pack y) := by sorry

theorem pvTiny_pad {x : Bits i} {y : Bits j} (h : pvTinySame x y) (hi : i≤N) (hj : j≤N) :
    ReachPad hi (ket x) = ReachPad hj (ket y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Swap Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The uniform width-restricted family suffices for the complete
four-family assertion. This also holds at the linear endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.MainSwap
open GateBounds Recursion
open FourierSchur.Uniform (generated statement Instance)
variable {p C c : ℝ}

theorem all_generated (hp : 2 ≤ p) (hC : 0 < C) (hc : 0 < c)
    (hn : generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (p-2)) C c) :
    statement Main.data p := by sorry

theorem from_width (hp : 2 ≤ p) (hC : 0 < C) (hc : 0 < c)
    (hn : generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n) (weight (p-2)) C c) :
    statement Main.data p := by sorry

theorem width_iff (hp : 2 ≤ p) :
    statement Main.data p ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n) (weight (p-2)) C c := by sorry

theorem linear (hC : 0 < C) (hc : 0 < c)
    (hn : generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n)
      (fun n _ => (n:ℝ)) C c) :
    statement Main.data 2 := by sorry

theorem main_iff :
    Main.Theorem_1_1 ↔ ∀ p : ℝ, Rank.omega < p →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n) (weight (p-2)) C c := by sorry

end FourierSchur.MainSwap

end
end

-- Small Uniform Chronology Positive Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An actual uniform height-restricted oracle for fixed and coherent lengths -/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

def psRootExtra (x : Instance) := rootWidth x - W x.1

theorem psRootWidth (x : Instance) : rootWidth x=W x.1+psRootExtra x := by sorry

def psRoot (x : Instance) : Circuit (W x.1+psRootExtra x) :=
  cast (congrArg Circuit (psRootWidth x)) (rootQFT x)

theorem psRoot_uniform : Uniform params (fun x => W x.1+psRootExtra x) psRoot := by sorry

theorem psCast_restricted {N : ℕ} (h : W n≤N) (e : N=W n+a)
    {G : Circuit N} (hh : PacketBoth h G ε δ) (d : ℕ) :
    psRestricted d (cast (congrArg Circuit e) G) δ := by sorry

theorem psRoot_at (hn : 2≤n) (d : ℕ) (hq : 10≤q) :
    psRestricted d (psRoot (n,d,q)) (1/(q:ℝ)) := by sorry

theorem psRestricted.variable (hf : psRestricted d F δ) : pvShort n d F δ := by sorry

theorem psRestricted.mono (hf : psRestricted d F δ) (h : δ≤ε) : psRestricted d F ε := by sorry

theorem psRoot_oracle : pvOracle psRoot := by sorry

theorem psRoot_short (hn : 2≤n) (d : ℕ) (he : 0<ε) (hu : ε≤1/10) :
    psRestricted d (psRoot (n,d,3*⌈1/ε⌉₊)) (ε/3) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tiny Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # At capacity one the padded word is already the full output code -/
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

open SchurTrim (records positions out)
open SchurFront (zeroWord)
open LabelConversion (tableau)
variable [NeZero d]

theorem pvTiny_record (hd : 2≤d) (k : Fin 2) (l : SchurLabel k.val d) (i : Fin 1) :
    (SchurTrim.records (n:=1) (d:=d) ⟨k,l⟩ i).2 = zeroWord hd k (letters l.2.1) i := by sorry

theorem pvTiny_cell (hd : 2≤d) (k : Fin 2) (l : SchurLabel k.val d) (i : Fin 1) :
    pvTinySame (code (SchurTrim.records (n:=1) (d:=d) ⟨k,l⟩ i)) (code (zeroWord hd k (letters l.2.1) i)) := by sorry

theorem pvTiny_word (hd : 2≤d) (k : Fin 2) (l : SchurLabel k.val d) :
    pvTinySame (code (out (n:=1) ⟨k,l⟩)) (pvWord (n:=1) hd k (letters l.2.1)) := by sorry

theorem pvTiny_sector (hd : 2≤d) (k : Fin 2) (f : Word k.val d → ℂ)
    (hi : pvSourceSpan 1 d ≤ N) (ho : pvDestSpan 1 d ≤ N) :
    (∑ x, f x • ReachPad hi (ket (pvWord (n:=1) hd k x))) =
      ∑ l : SchurLabel k.val d, Canonical.transform f l •
        ReachPad ho (ket (code (out (n:=1) ⟨k,l⟩))) := by sorry

theorem pvTiny_action (hd : 2≤d) (a : VariableInput 1 d)
    (hi : pvSourceSpan 1 d ≤ N) (ho : pvDestSpan 1 d ≤ N) :
    ReachPad hi (pvSource hd a) = ReachPad ho (SchurPadBack.dst a) := by sorry

end FourierSchur.SmallUniform

end
end
