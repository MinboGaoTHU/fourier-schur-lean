import FourierSchur.Uniformity.PositiveVariableMiddlePrepare
import FourierSchur.Uniformity.PositiveCostJoinLog
import FourierSchur.CircuitAssembly.ConstantFactor
import FourierSchur.RowOperations.RowCircuitGeneratorInput

-- Small Uniform Chronology Positive Variable Middle Split
section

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
    dagger (pvAfter m A) = pvAfter m (dagger A) := by
  simp only [pvAfter,widen,place,dagger,← List.map_reverse,List.map_map]
  rfl

theorem pvBefore_dagger (m : ℕ) (A : Circuit n) :
    dagger (pvBefore m A) = pvBefore m (dagger A) := by
  simp only [pvBefore,widen,place,dagger,← List.map_reverse,List.map_map]
  rfl

theorem pvMiddle_dagger (d : ℕ) (c : Circuit (W n+b)) :
    dagger (pvMiddle d c) = pvMiddle d (dagger c) := by
  simp only [pvMiddle,carry,place,dagger,← List.map_reverse,List.map_map]
  rfl

theorem pvOne_dagger (d q N : ℕ) (c : Circuit (W n+b)) :
    dagger (pvOne d q N c) = pvOne d q N (dagger c) := by
  rw [pvOne,pvBefore_dagger,pvAfter_dagger,pvAfter_dagger,pvAfter_dagger,pvMiddle_dagger]
  rfl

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
    pvSplit hn hd q c (pvSchur hn hd q c) := by
  have hx := pvWhole_split hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))
  have hy := pvWhole_split_reverse hn hd (6*q) c (psDecoder hn (pvFits hd n) (6*q))
  rw [pvOne_dagger] at hy
  exact ⟨heq_of_eq hx, heq_of_eq hy⟩

theorem pvSplit_transfer {c : Circuit (W n+b)} {D : Circuit m} {A : Circuit N}
    {hn : 2≤n} {hd : 2≤d} (hm : m=N) (he : HEq D A) (hA : pvSplit hn hd q c A) :
    pvSplit hn hd q c D := by
  subst m
  rw [eq_of_heq he]
  exact hA

open FourierSchur.Uniform (params)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

theorem pvProgram_split (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :
    pvSplit hn hd q (U (n,d,3*q)) (pvProgram U (n,d,q)) :=
  pvSplit_transfer (pvProgramWidth_eq hn hd hq B) (pvProgram_eq hn hd hq U)
    (pvSchur_split hn hd q (U (n,d,3*q)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Call
section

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
    JoinerMiddleAction d F δ :=
  fun v => cosetMiddle_slices hδ v (hf.on_slice v.val)

theorem joiner_fixed {N : ℕ} {R : BlockFlow N} {C : Circuit N} {η : ℝ}
    (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hf : psFixedCall d F δ) (hδ : 0≤δ) :
    CleanImplements (joiner n d q F C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) :=
  joiner_clean hn hd hq ha hb hc he (cosetMiddle_fixed hf hδ)

theorem psSchur_fixed (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (hf : psFixedCall d F δ) (hδ : 0≤δ) :
    CleanImplements (psSchur hn hd q F) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+1/(q:ℝ)) := by
  obtain ⟨R,hr,hs⟩ := psDecoder_action hn hd hq
  obtain ⟨ha,hb⟩ := psDecoder_fit n d q
  exact joiner_fixed hn hd hq hb ha hr hs hf hδ

end FourierSchur.SmallUniform

end
end

-- Main Short Generated
section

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
    g + SignComplete.cost n ≤ weight p n w * ((C+1) * Real.log (2 * (n:ℝ) * t)^(max c 43)) := by
  have hq' : (10:ℝ) ≤ t := by exact_mod_cast hq
  have he : 0 < 1 / (t:ℝ) := by positivity
  have he' : 1 / (t:ℝ) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) hq'
  have hL := (HeightBudget.scale hn he he').1
  have hf := HeightBudget.budget hn he he' (le_max_right c 43)
  rw [one_div,div_inv_eq_mul] at hL hf
  let L := Real.log (2*(n:ℝ)*t)
  have hL' : 1 ≤ L := le_trans (by norm_num : (1:ℝ) ≤ 2) hL
  have hw' : (n:ℝ) ≤ weight p n w := by
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (radius_one (by omega) hw) hp)
  have hW : 0 ≤ weight p n w := le_trans (by positivity) hw'
  have hL₀ : 0 ≤ L := zero_le_one.trans hL'
  have hc : L^c ≤ L^max c 43 :=
    Real.rpow_le_rpow_of_exponent_le hL' (le_max_left _ _)
  calc
    _ ≤ weight p n w * (C * L^max c 43) + weight p n w * L^max c 43 :=
      add_le_add (hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hC.le) hW))
        (hf.trans (mul_le_mul_of_nonneg_right hw' (Real.rpow_nonneg hL₀ _)))
    _ = weight p n w * ((C+1) * L^max c 43) := by ring

theorem generated (hp : 0 ≤ p) (hC : 0 < C)
    (h : FourierSchur.Uniform.generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v)
      (weight p) C c) :
    FourierSchur.Uniform.generated (short Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v)
      (weight p) (C+1) (max c 43) := by
  obtain ⟨a,U,hu,_,ht⟩ := h
  change ∀ x : Instance, Circuit ((F x.1).wires + a x) at U
  refine ⟨fun x => extra x.1 (a x),fun x => compiled x.1 (U x),
    compiled_print (a:=a) (U:=U) hu,compiled_reverse_print (a:=a) (U:=U) hu,?_⟩
  intro x hx hq
  obtain ⟨hg,he⟩ := ht x hx hq
  refine ⟨?_,compiled_action (n:=x.1) (w:=x.2.1) (U x) he⟩
  have hl := compiled_length hx.1 (U x)
  exact (show ((compiled x.1 (U x)).length:ℝ) ≤ (U x).length + (SignComplete.cost x.1:ℝ)
    by exact_mod_cast hl).trans (budget hp hC hx.1 hx.2 hq hg)

end FourierSchur.MainShort

end
end

-- Small Uniform Chronology Positive Compile
section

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
    1/((6*q:ℕ):ℝ) + 1/((3*q:ℕ):ℝ) + 1/((6*q:ℕ):ℝ) ≤ 1/(q:ℝ) := by
  have hq' : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  norm_num

theorem psProgram_fit (B : Instance → ℕ) (x : Instance) :
    SchurCode.wires x.1 x.2.1≤psProgramWidth B x :=
  psWire_mono.trans (Nat.le_add_right (SchurCode.wires (max 2 x.1) (max 2 x.2.1))
    (psSchurExtra (max 2 x.1) (max 2 x.2.1) (6*x.2.2) (B (psOracleKey x))))

abbrev psCompiledExtra (B : Instance → ℕ) := psInstanceExtra (psProgram_fit B)
abbrev psCompiled (U : ∀ x : Instance, Circuit (W x.1+B x)) :=
  psInstance (psProgram_fit B) (psProgram U)

theorem psCompiled_uniform (h : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (fun x => SchurCode.wires x.1 x.2.1 + psCompiledExtra B x) (psCompiled U) :=
  psInstance_uniform (psProgram_fit B) (psProgram_uniform h)

theorem psCompiled_length (hn : 2≤n) (hd : 2≤d) (U : ∀ x : Instance, Circuit (W x.1+B x)) (q : ℕ) :
    (psCompiled U (n,d,q)).length = (U (n,d,3*q)).length+psOutside hn hd (6*q) :=
  (psInstance_length (psProgram_fit B) (psProgram U) (n,d,q)).trans (psProgram_length hn hd U q)

theorem psCompiled_task (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hf : psRestricted d (U (n,d,3*q)) (1/((3*q:ℕ):ℝ))) :
    ∀ s t : Space (SchurCode.wires n d), (GateBounds.schur Main.data n d).valid s t → ‖s‖=1 →
      ‖run (psInstance (psProgram_fit B) (psProgram U) (n,d,q)) (clean _ (psInstanceExtra (psProgram_fit B) (n,d,q)) s) -
        clean _ (psInstanceExtra (psProgram_fit B) (n,d,q)) t‖ ≤ 1/(q:ℝ) := by
  have hq₀ : 0<6*q := by omega
  have hδ : 0≤1/((3*q:ℕ):ℝ) := by positivity
  have h := psSchur_run (F:=U (n,d,3*q)) hn hd hq₀ hf hδ
  have he : CleanImplements (psSchur hn hd (6*q) (U (n,d,3*q))) (Physical.Source n d)
      (Bridge.ideal n d) (1/(q:ℝ)) := fun x hx => (h x hx).trans (psOracle_error hq)
  have hs := psInstance_task (w:=psProgramWidth B) (δ:=1/(q:ℝ)) (psProgram_fit B) (psProgram U) (n,d,q)
    (psSchurExtra n d (6*q) (B (n,d,3*q))) (psProgramWidth_eq hn hd B q)
    (D:=psSchur hn hd (6*q) (U (n,d,3*q))) (psProgram_eq hn hd U q) he
  exact hs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Result
section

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

theorem pvDagger_length (C : Circuit N) : (dagger C).length = C.length := by
  rw [dagger,List.length_map,List.length_reverse]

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
    pvProgramWidth B (n,d,q)+pvOutside hn hd q ≤ B (n,d,3*q)+pvCost n d q := by
  have h := pvProgram_cost hn hd hq U
  rw [pvProgram_length hn hd hq] at h
  omega

theorem pvProgram_result {cost : ℝ} (hn : 2≤n) (hd : 2≤d) (hq : 10≤q)
    (hc : pvShort n d (U (n,d,3*q)) δ) (hδ : 0≤δ) (hε : δ≤ε/3)
    (he : 1/(q:ℝ)≤ε) (hcost : (pvCost n d q:ℝ) ≤ cost) :
    pvResult hn hd q ε cost (U (n,d,3*q)) (pvProgram U (n,d,q)) := by
  have h₁ := pvProgram_length hn hd hq U
  have h₂ := (pvDagger_length _).trans h₁
  have h₃ := (Nat.cast_le.mpr (pvOutside_bound hn hd q)).trans hcost
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (pvWorkspace hn hd hq U)
  rw [Nat.cast_add,Nat.cast_add] at h₄
  have h₅ := h₄.trans (add_le_add_right hcost _)
  have h₆ := pvProgram_action hn hd hq hc hδ hε he
  exact ⟨pvProgram_split hn hd hq U, pvOne_length d (6*q) (psDecoderWidth n (d+n) (6*q))
    (U (n,d,3*q)), pvOutside_eq hn hd q (B (n,d,3*q)), h₁, h₂, h₃, h₅, h₆⟩

def pvGenerated (U : ∀ x : pvParameter, Circuit (W x.1+B x)) :=
  Uniform params (pvProgramWidth B) (pvProgram U) ∧
  Uniform params (pvProgramWidth B) (fun x => dagger (pvProgram U x))

theorem pvGenerated_of (hu : Uniform params (fun x => W x.1+B x) U) : pvGenerated U :=
  ⟨pvProgram_uniform hu, pvProgram_reverse_uniform hu⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Weighted
section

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
    generated (schur Main.data) (fun n d => 2≤n ∧ 2≤d) F C₀ c₀ :=
  ⟨A,Z,h,TMAdjoint.uniform_dagger h,fun x hx hq =>
    ⟨hc _ _ _ hx.1 hx.2 hq,hv _ _ _ hx.1 hx.2 hq⟩⟩

theorem psOutside_binary :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ (hn : 2≤n) (hd : 2≤d), 10≤q →
      (psOutside hn hd (6*q):ℝ) ≤ K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_schur_binary psOutsideFee_poly
  exact ⟨s,K,hK,fun n d q hn hd hq =>
    (Nat.cast_le.mpr (psOutside_bound hn hd (6*q))).trans (h n d q hn hd hq)⟩

theorem psGenerated_from_short (hC : 0<C₀) (hc : 0<c₀) (hK : 0<K)
    (he : ∀ n d q : ℕ, ∀ (hn : 2≤n) (hd : 2≤d), 10≤q →
      (psOutside hn hd (6*q):ℝ) ≤ K*n*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s)
    (hw : ∀ n d, 0≤T₀ n d)
    (hg : generated (short Main.data) (fun n v => 2≤n ∧ 1≤v) T₀ C₀ c₀) :
    generated (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
      (fun n d => (n:ℝ)*GateBounds.bits d + T₀ n d) (psCostConstant C₀ c₀ K) (c₀+(s:ℝ)) := by

  obtain ⟨B,U,hu,_,hs⟩ := hg
  change ∀ x : Instance, Circuit (W x.1+B x) at U
  change Uniform params (fun x => W x.1+B x) U at hu
  have hm := psInstance_uniform (psProgram_fit B) (psProgram_uniform hu)
  refine psGenerated_emit (A:=psInstanceExtra (psProgram_fit B))
    (Z:=psInstance (psProgram_fit B) (psProgram U)) hm ?_ ?_
  · intro n d q hn hd hq
    have hx := (hs (n,d,3*q) ⟨hn,Nat.one_le_of_lt hd⟩ (show 10≤3*q by omega)).1
    rw [psInstance_length,psProgram_length hn hd U q,Nat.cast_add]
    exact psCostJoin_bound hC hc hK hn hq (hw n d) hx (he n d q hn hd hq)
  · intro n d q hn hd hq
    have hf := (hs (n,d,3*q) ⟨hn,Nat.one_le_of_lt hd⟩ (show 10≤3*q by omega)).2
    exact psCompiled_task (U:=U) hn hd hq hf

/-- Once the height-restricted family has the weighted estimate, the
same bound propagates to Schur with one additive alphabet term. -/
theorem psWeighted (τ : ℝ) (hC : 0<C₀) (hc : 0<c₀)
    (hg : generated (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (τ-2)) C₀ c₀) :
    ∃ C' c' : ℝ, 0<C' ∧ 0<c' ∧
    generated (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
      (fun n d => (n:ℝ)*GateBounds.bits d+weight (τ-2) n d) C' c' := by
  obtain ⟨s,K,hK,h⟩ := psOutside_binary
  have hw (n d : ℕ) : 0≤weight (τ-2) n d :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Recursion.radius_nonneg n d) _)
  exact ⟨_,_,psCostConstant_pos hC hc hK,add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg s),
    psGenerated_from_short hC hc hK h hw hg⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle
section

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
            (U (n,d,3*⌈1/ε⌉₊)) (pvProgram U (n,d,⌈1/ε⌉₊)) := by
  obtain ⟨s,K,hK,h⟩ := pvCost_real
  refine ⟨s,K,hK,fun B U hu => ⟨pvGenerated_of hu,fun n d hn hd ε he he' hc => ?_⟩⟩
  obtain ⟨hq,hε⟩ := pvAccuracy he he'
  exact pvProgram_result hn hd hq hc (by positivity) le_rfl hε
    (h n d _ ε hn hd he he' rfl)

theorem pvLemma31 :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (B : pvParameter → ℕ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)),
        Uniform params (fun x => W x.1+B x) U → pvOracle U →
        pvGenerated U ∧
        ∀ n d : ℕ, ∀ (hn : 2≤n) (hd : 2≤d) (ε : ℝ), 0<ε → ε≤1/10 →
          pvResult hn hd ⌈1/ε⌉₊ ε (K*(n:ℝ)*GateBounds.bits d*Real.log (n/ε)^s)
            (U (n,d,3*⌈1/ε⌉₊)) (pvProgram U (n,d,⌈1/ε⌉₊)) := by
  obtain ⟨s,K,hK,h⟩ := pvCost_real
  refine ⟨s,K,hK,fun B U hu ho => ⟨pvGenerated_of hu,fun n d hn hd ε he he' => ?_⟩⟩
  obtain ⟨hq,hε⟩ := pvAccuracy he he'
  have hc := ho n d (3*⌈1/ε⌉₊) hn hd (by omega)
  exact pvProgram_result hn hd hq hc (by positivity) (pvThird hq hε) hε
    (h n d _ ε hn hd he he' rfl)

theorem pvLemma31_binary :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (B : pvParameter → ℕ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)),
        Uniform params (fun x => W x.1+B x) U → pvOracle U →
        pvGenerated U ∧
        ∀ n d q : ℕ, ∀ (hn : 2≤n) (hd : 2≤d), 10≤q →
          pvResult hn hd q (1/(q:ℝ)) (K*(n:ℝ)*GateBounds.bits d*Real.log (2*(n:ℝ)*q)^s)
            (U (n,d,3*q)) (pvProgram U (n,d,q)) := by
  obtain ⟨s,K,hK,h⟩ := pvCost_binary
  refine ⟨s,K,hK,fun B U hu ho => ⟨pvGenerated_of hu,fun n d q hn hd hq => ?_⟩⟩
  have hc := ho n d (3*q) hn hd (by omega)
  exact pvProgram_result hn hd hq hc (by positivity) (pvThird hq le_rfl) le_rfl
    (h n d q hn hd hq)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Statement
section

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
    statement Main.data τ := by
  obtain ⟨s,K,hK,h⟩ := psOutside_binary
  have hw (n d : ℕ) : 0≤weight (τ-2) n d :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Recursion.radius_nonneg n d) _)
  have ha : ∀ n v : ℕ, 2≤n ∧ v=0 → 2≤n := fun _ _ hu => hu.1
  have hb : ∀ n v : ℕ, 2≤n ∧ 1≤v → 2≤n := fun _ _ hu => hu.1
  exact ⟨_,_,psCostConstant_pos hC hc hK,add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg s),
    psGenerated_join hC hc hK s ha hf,psGenerated_join hC hc hK s hb hn,
    psGenerated_join hC hc hK s hb hs,psGenerated_from_short hC hc hK h hw hs⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tiny Letters
section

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

theorem pvTiny_eq (hk : k≤1) (i j : Fin k) : i=j := by omega

theorem pvTiny_refines (hk : k≤1) (G : SSYT s d) (P : SYT s) : Refines G P := by
  have hP : P=Tableaux.standardize G :=
    Subtype.ext (Equiv.ext (fun _ => pvTiny_eq hk _ _))
  rw [hP]
  exact Tableaux.standardize_refines G

theorem pvTiny_off (hk : k≤1) (G : SSYT s d) (P : SYT s)
    {x : Word k d} (hx : x ≠ letters G) : amplitude G P x = 0 := by
  by_contra he
  have hm : Monotone (id ∘ x) := fun i j _ => le_of_eq (congrArg x (pvTiny_eq hk i j))
  have hh := CanonicalGT.amplitude_support G P x id monotone_id hm he
  apply hx
  funext i
  obtain ⟨c,rfl⟩ := P.val.surjective i
  exact (hh c).symm.trans (pvTiny_refines hk G P c).symm

theorem pvTiny_unit (hk : k≤1) (G : SSYT s d) (P : SYT s) :
    amplitude G P (letters G)=1 := by
  have hp := CanonicalGT.amplitude_pos G P (pvTiny_refines hk G P)
  have hh := amplitude_product P G G
  rw [if_pos rfl,Finset.sum_eq_single_of_mem (letters G) (Finset.mem_univ _)
    (fun x _ hx => by rw [pvTiny_off hk G P hx,zero_mul])] at hh
  nlinarith

theorem pvTiny_basis (hk : k≤1) (l : SchurLabel k d) (x : Word k d) :
    Canonical.basis l x = if x=letters l.2.1 then 1 else 0 := by
  rcases l with ⟨s,G,P⟩
  rw [real_basis_value]
  change _ = if x=letters G then _ else _
  split
  next he => rw [he,pvTiny_unit hk,Complex.ofReal_one]
  next he => rw [pvTiny_off hk G P he,Complex.ofReal_zero]

theorem pvTiny_sum (hk : k≤1) (f : Word k d → ℂ) (X : Word k d → Space N) :
    (∑ x, f x • X x) =
      ∑ l : SchurLabel k d, Canonical.transform f l • X (letters l.2.1) := by
  conv_lhs => rw [← Canonical.inversion f]
  simp only [Finset.sum_apply,Pi.smul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [pvTiny_basis hk,smul_eq_mul]

end FourierSchur.SmallUniform

end
end

-- Main Swap Final
section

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
    statement Main.data p := by
  have ht : ∀ n v : ℕ, 2≤n ∧ 1≤v → 2≤n := fun _ _ h => h.1
  have hw (n d : ℕ) (_ : 2≤n ∧ 1≤d) : 0≤weight (p-2) n d :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (radius_nonneg n d) _)
  obtain ⟨h₁,h₂⟩ := SmallUniform.psGenerated_pair hC hC' ht ht hw hw hn hs
  exact SmallUniform.psCompleteStatement p (hC.trans_le (le_max_left _ _))
    (hc.trans_le (le_max_left _ _)) (unrestricted h₁) h₁ h₂

end FourierSchur.MainSwap

end
end

-- Small Uniform Chronology Positive Capacity
section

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
      n*(bits d+1)*(163000000*(psClock n q)^5) := by
  have hh := Nat.pow_le_pow_left (psClock_dominates n q) 5
  exact (cosetFront_sharp hn hd q).trans ((Nat.mul_le_mul_left _ hh).trans_eq (by ring))

theorem psWidth_eq (n d q a : ℕ) :
    psSchurWidth n d q a = SchurCode.wires n d +
      (cosetFrontWidth n d q + (packedMiddleWidth n d+a) + psDecoderWidth n d q) := by
  unfold packedMiddleWidth psSchurWidth psSchurExtra joinerExtra cosetMiddleWidth
  rw [Nat.add_assoc (digitLength n d) (W n) a]

theorem psCapacity_bound {A E X Y M W₀ B₀ D : ℕ}
    (hx : X+A≤B₀) (hy : Y+E≤D) (hm : M≤X) (hw : W₀≤X) (a : ℕ) :
    W₀+(X+(M+a)+Y)+(A+E) ≤ a+3*(B₀+D) := by omega

def psWorkspaceFee (L : ℕ) := 3*psOutsideFee L

theorem psWorkspaceFee_poly : IsPolynomial psWorkspaceFee := (const 3).mul psOutsideFee_poly

theorem psCapacity (hn : 2≤n) (hd : 2≤d) (q a : ℕ) :
    psSchurWidth n d q a + psOutside hn hd q ≤ a+n*(bits d+1)*psWorkspaceFee (psClock n q) := by
  rw [psWidth_eq,psOutside,psWorkspaceFee,psOutsideFee,← Nat.mul_assoc (n*(bits d+1)),Nat.mul_comm _ 3,
    Nat.mul_assoc 3,Nat.mul_add (n*(bits d+1))]

  exact psCapacity_bound (psFront_budget hn hd q) (psDecoder_bound hn hd q)
    (cosetFrontOut n d q) (cosetFrontIn n d q) a

theorem psOutside_scale (hn : 2≤n) (hd : 2≤d) (q : ℕ) :
    psOutside hn hd q ≤ n*(bits d+1)*psWorkspaceFee (psClock n q) :=
  (psOutside_bound hn hd q).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _
    (by decide : 0<3)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tiny Bits
section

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
    (h : pvTinySame x y) (h' : pvTinySame y z) : pvTinySame x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem pvTiny_left (x : Bits i) (y : Bits j) (h : i=0) : pvTinySame (join x y) y := by
  subst i
  have ht : 0+j=j := Nat.zero_add _
  refine ⟨ht,?_⟩
  suffices ∀ (u : ℕ) (v : Bits u), (0+j)=u → (∀ (a : Fin (0+j)) (b : Fin u), a.val=b.val → join x y a = v b) →
      HEq (join x y) v by
    refine this j y ht ?_
    intro a b hab
    have he : a=right 0 j b := Fin.ext (by change a.val=0+b.val; omega)
    rw [he,join_right]
  rintro _ v rfl hv
  exact heq_of_eq (funext fun i => hv i i rfl)

theorem pvTiny_right (x : Bits i) (y : Bits j) (h : j=0) : pvTinySame (join x y) x := by
  subst j
  refine ⟨rfl,heq_of_eq ?_⟩
  funext a
  have he : a=left i 0 a := rfl
  exact join_left x y a

theorem pvTiny_join (x : Bits i) {y : Bits j} {z : Bits k}
    (h : pvTinySame y z) : pvTinySame (join x y) (join x z) := by
  rcases h with ⟨rfl,he⟩
  rw [eq_of_heq he]
  exact ⟨rfl,HEq.rfl⟩

theorem pvTiny_pack {x : Fin n → Bits i} {y : Fin n → Bits j} (hn : 0<n)
    (h : ∀ t, pvTinySame (x t) (y t)) : pvTinySame (SchurCode.pack x) (SchurCode.pack y) := by
  have hw := (h ⟨0,hn⟩).1
  subst j
  rw [show x=y from funext fun t => eq_of_heq (h t).2]
  exact ⟨rfl,HEq.rfl⟩

theorem pvTiny_pad {x : Bits i} {y : Bits j} (h : pvTinySame x y) (hi : i≤N) (hj : j≤N) :
    ReachPad hi (ket x) = ReachPad hj (ket y) := by
  rcases h with ⟨rfl,he⟩
  rw [eq_of_heq he]

end FourierSchur.SmallUniform

end
end

-- Main Swap Width
section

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
    statement Main.data p :=
  finish hC hc (add_pos hC zero_lt_one) (hc.trans_le (le_max_left _ _)) hn
    (MainShort.generated (sub_nonneg.mpr hp) hC hn)

theorem from_width (hp : 2 ≤ p) (hC : 0 < C) (hc : 0 < c)
    (hn : generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n) (weight (p-2)) C c) :
    statement Main.data p :=
  all_generated hp hC hc (uncapped hn)

theorem width_iff (hp : 2 ≤ p) :
    statement Main.data p ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n) (weight (p-2)) C c := by
  constructor
  · rintro ⟨C,c,hC,hc,_,⟨a,V,hv,hi,h⟩,_⟩
    exact ⟨C,c,hC,hc,a,V,hv,hi,fun x hx => h x ⟨hx.1,hx.2.1⟩⟩
  · rintro ⟨C,c,hC,hc,h⟩
    exact from_width hp hC hc h

theorem linear (hC : 0 < C) (hc : 0 < c)
    (hn : generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n)
      (fun n _ => (n:ℝ)) C c) :
    statement Main.data 2 := by
  apply from_width le_rfl hC hc
  have he : weight ((2:ℝ)-2) = (fun n _ : ℕ => (n:ℝ)) := by
    funext n w
    exact Transfer.weight_linear n w
  rwa [he]

theorem main_iff :
    Main.Theorem_1_1 ↔ ∀ p : ℝ, Rank.omega < p →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        generated (narrow Main.data) (fun n v => 2≤n ∧ 1≤v ∧ v≤n) (weight (p-2)) C c :=
  forall_congr' fun _ => forall_congr' fun hp => width_iff (Rank.two_le_omega.trans hp.le)

end FourierSchur.MainSwap

end
end

-- Small Uniform Chronology Positive Root
section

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

theorem psRootWidth (x : Instance) : rootWidth x=W x.1+psRootExtra x :=
  (Nat.add_sub_of_le (rootFit x)).symm

def psRoot (x : Instance) : Circuit (W x.1+psRootExtra x) :=
  cast (congrArg Circuit (psRootWidth x)) (rootQFT x)

theorem psRoot_uniform : Uniform params (fun x => W x.1+psRootExtra x) psRoot :=
  psUniform_cast psRootWidth rootQFT_print

theorem psCast_restricted {N : ℕ} (h : W n≤N) (e : N=W n+a)
    {G : Circuit N} (hh : PacketBoth h G ε δ) (d : ℕ) :
    psRestricted d (cast (congrArg Circuit e) G) δ := by
  subst N
  intro s t hs ht
  have h' := (hh.2 (fun L => Tableaux.height L.2.1 ≤ d) s t hs ht).1
  rw [ReachPad_add] at h'
  exact h'

theorem psRoot_at (hn : 2≤n) (d : ℕ) (hq : 10≤q) :
    psRestricted d (psRoot (n,d,q)) (1/(q:ℝ)) := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := uniform_root_bounds
  exact psCast_restricted (rootFit _) (psRootWidth _) (h (n,d,q) hn hq) d

theorem psRestricted.variable (hf : psRestricted d F δ) : pvShort n d F δ := hf

theorem psRestricted.mono (hf : psRestricted d F δ) (h : δ≤ε) : psRestricted d F ε :=
  fun s t hs ht => (hf s t hs ht).trans h

theorem psRoot_oracle : pvOracle psRoot :=
  fun _ d _ hn _ hq => (psRoot_at hn d hq).variable

theorem psRoot_short (hn : 2≤n) (d : ℕ) (he : 0<ε) (hu : ε≤1/10) :
    psRestricted d (psRoot (n,d,3*⌈1/ε⌉₊)) (ε/3) := by
  obtain ⟨hq,hε⟩ := pvAccuracy he hu
  exact (psRoot_at hn d (q:=3*⌈1/ε⌉₊) (by omega)).mono (pvThird hq hε)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tiny Code
section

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
    (SchurTrim.records (n:=1) (d:=d) ⟨k,l⟩ i).2 = zeroWord hd k (letters l.2.1) i := by
  have hk : k.val ≤ 1 := Nat.le_of_lt_succ k.isLt
  by_cases hi : i.val<k.val
  · simp only [SchurTrim.records,zeroWord,dif_pos hi]
    let c := SchurCode.rowMajor l.1 ⟨i.val,hi⟩
    change l.2.1.val c = letters l.2.1 ⟨i.val,hi⟩
    rw [← pvTiny_eq hk (l.2.2.val c) ⟨i.val,hi⟩]
    exact (pvTiny_refines hk l.2.1 l.2.2 c).symm
  · simp only [SchurTrim.records,zeroWord,dif_neg hi]
    rfl

theorem pvTiny_cell (hd : 2≤d) (k : Fin 2) (l : SchurLabel k.val d) (i : Fin 1) :
    pvTinySame (code (SchurTrim.records (n:=1) (d:=d) ⟨k,l⟩ i)) (code (zeroWord hd k (letters l.2.1) i)) := by
  rw [← pvTiny_record hd k l i]
  let r := SchurTrim.records (n:=1) (d:=d) ⟨k,l⟩ i
  change pvTinySame (code (r.1,r.2)) (code r.2)
  rw [pair_join]
  exact pvTiny_left _ _ (by decide)

theorem pvTiny_word (hd : 2≤d) (k : Fin 2) (l : SchurLabel k.val d) :
    pvTinySame (code (out (n:=1) ⟨k,l⟩)) (pvWord (n:=1) hd k (letters l.2.1)) := by
  rw [out,pair_join,pair_join,pvWord]
  apply pvTiny_join
  refine pvTiny_trans (pvTiny_right _ _ (by decide)) ?_
  exact pvTiny_pack (n:=1) (x:=fun i => code (SchurTrim.records (n:=1) (d:=d) ⟨k,l⟩ i))
    (y:=fun i => code (zeroWord hd k (letters l.2.1) i)) (by decide) (pvTiny_cell hd k l)

theorem pvTiny_sector (hd : 2≤d) (k : Fin 2) (f : Word k.val d → ℂ)
    (hi : pvSourceSpan 1 d ≤ N) (ho : pvDestSpan 1 d ≤ N) :
    (∑ x, f x • ReachPad hi (ket (pvWord (n:=1) hd k x))) =
      ∑ l : SchurLabel k.val d, Canonical.transform f l •
        ReachPad ho (ket (code (out (n:=1) ⟨k,l⟩))) := by
  rw [pvTiny_sum (Nat.le_of_lt_succ k.isLt)]
  exact Finset.sum_congr rfl fun l _ =>
    congrArg ((Canonical.transform f l) • ·) (pvTiny_pad (pvTiny_word hd k l) ho hi).symm

theorem pvTiny_action (hd : 2≤d) (a : VariableInput 1 d)
    (hi : pvSourceSpan 1 d ≤ N) (ho : pvDestSpan 1 d ≤ N) :
    ReachPad hi (pvSource hd a) = ReachPad ho (SchurPadBack.dst a) := by
  simp only [pvSource,SchurPadBack.dst,map_sum,map_smul]
  exact Finset.sum_congr rfl fun k _ => pvTiny_sector hd k (a.val k) hi ho

end FourierSchur.SmallUniform

end
end
