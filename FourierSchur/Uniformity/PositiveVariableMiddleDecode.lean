import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.Uniformity.StageIOBounds
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Uniformity.GridOffset
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Interactions.ApproximateDesigns

-- Small Uniform Chronology Positive Variable Middle Decode
section

/-! # One coherent decoder at capacity n with the retained length as a spectator -/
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

abbrev pvPlainSpan (n d : ℕ) := SchurPadBack.T n + (SchurCode.code n (d+n)).wires
abbrev pvDecodeWidth (n N : ℕ) := digits n+N

theorem pvDecodeIn (hu : decodeSrcSpan n (d+n) ≤ N) : pvSpan n d ≤ pvDecodeWidth n N :=
  Nat.add_le_add_left hu _

theorem pvDecodeOut (hv : SchurCode.wires n (d+n) ≤ N) :
    pvPlainSpan n d ≤ pvDecodeWidth n N :=
  Nat.add_le_add_left hv _

def pvDecode (n : ℕ) (C : Circuit N) : Circuit (pvDecodeWidth n N) :=
  dagger (carry (digits n) C)

def pvDecoderColumns (n d : ℕ) (F : BlockFlow N) : Prop :=
  ∀ l : SchurLabel n (d+n), F.step (basisPad N (SchurCode.output l))
    (∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
      basisPad N (decodeSrcBit l T))

theorem pvDecode_step (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (a : VariableInput n d) :
    (F.beside (digits n)).step
      (ReachPad (pvDecodeOut hv) (plain a)) (ReachPad (pvDecodeIn hu) (pvCoreGoal a)) := by
  simp only [plain,pvCoreGoal,map_sum,map_smul]
  apply BlockFlow.weighted
  intro x
  have he := BlockFlow.beside_step (reg x) (hf (padded x))
  simp only [map_sum,map_smul,BlockFlow.slot_pad] at he
  simp only [pvColumn,map_sum,map_smul]
  have hy : SchurPadBack.T n + decodeSrcSpan n (d+n) ≤ SchurPadBack.T n + N :=
    pvDecodeIn hu
  have hx : SchurPadBack.T n + SchurCode.wires n (d+n) ≤ SchurPadBack.T n + N :=
    pvDecodeOut hv
  simp only [basisPad_eq hy,basisPad_eq hx] at he
  exact he

theorem pvPlain_norm (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (a : VariableInput n d) :
    ‖plain a‖ = 1 := by
  have he := (F.beside (digits n)).norm (pvDecode_step hu hv hf a)
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,pvCoreGoal_norm] at he
  exact he.symm

theorem pvDecode_run (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hc : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvDecode n C) (ReachPad (pvDecodeIn hu) (pvCoreGoal a)) -
      ReachPad (pvDecodeOut hv) (plain a)‖ ≤ η := by
  have he := hc.beside hη (digits n) _ _ (pvDecode_step hu hv hf a)
  rw [LinearIsometry.norm_map,pvPlain_norm hu hv hf,mul_one] at he
  rw [pvDecode,run_dagger,← (run (carry (digits n) C)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

theorem pvDecodeWidth_fast (hn : Fast f) (ht : Fast g) :
    Fast (fun q => pvDecodeWidth (f q) (g q)) :=
  nplus (pvDigits_fast hn) ht

theorem pvDecode_print {c : ∀ q, Circuit (g q)}
    (hn : Fast f) (hc : Uniform parameters g c) :
    Uniform parameters (fun q => pvDecodeWidth (f q) (g q)) (fun q => pvDecode (f q) (c q)) :=
  TMAdjoint.uniform_dagger (carry_uniform hc (pvDigits_fast hn))

theorem pvDecode_length (n : ℕ) (C : Circuit N) : (pvDecode n C).length = C.length := by
  rw [pvDecode,dagger_cost,SchurControl.length]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Join
section

/-! # Combining the middle call with the decoder at a shared width -/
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

theorem pvWiden_error {x : Space i} {y : Space j} {A : Circuit m}
    (hp : m≤N) (hx : i≤m) (hy : j≤m) (hx' : i≤N) (hy' : j≤N)
    (he : ‖run A (ReachPad hx x) - ReachPad hy y‖ ≤ δ) :
    ‖run (widen hp A) (ReachPad hx' x) - ReachPad hy' y‖ ≤ δ := by
  rw [← ReachPad_comp hx hp,widen_run,← ReachPad_comp hy hp,← map_sub,LinearIsometry.norm_map]
  exact he

theorem pvJoined_error {x : Space i} {y : Space j} {u : Space k}
    {A : Circuit m} {B : Circuit t}
    (hp : m≤N) (hq : t≤N) (hx : i≤m) (hy : j≤m) (hy' : j≤t) (hu : k≤t)
    (hx' : i≤N) (hu' : k≤N)
    (he : ‖run A (ReachPad hx x) - ReachPad hy y‖ ≤ δ)
    (hf : ‖run B (ReachPad hy' y) - ReachPad hu u‖ ≤ η) :
    ‖run (widen hp A ++ widen hq B) (ReachPad hx' x) - ReachPad hu' u‖ ≤ δ+η := by
  rw [run_append]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (run (widen hq B) (ReachPad (hy.trans hp) y)) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add (pvWiden_error hp hx hy hx' _ he) (pvWiden_error hq hy' hu _ hu' hf)

abbrev pvJointWidth (n d b N : ℕ) := pvCoreWidth n d b + pvDecodeWidth n N

theorem pvJointIn (n d b N : ℕ) : pvSpan n d ≤ pvJointWidth n d b N :=
  (pvCoreFit _ _ _).trans (Nat.le_add_right ..)

theorem pvJointOut (b : ℕ) (hv : SchurCode.wires n (d+n) ≤ N) :
    pvPlainSpan n d ≤ pvJointWidth n d b N :=
  (pvDecodeOut hv).trans (Nat.le_add_left ..)

def pvJoint (d : ℕ) (c : Circuit (W n+b)) (C : Circuit N) : Circuit (pvJointWidth n d b N) :=
  widen (Nat.le_add_right ..) (pvCore d c) ++ widen (Nat.le_add_left ..) (pvDecode n C)

theorem pvJoint_run {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvJoint d c C) (ReachPad (pvJointIn n d b N) (pvImages a)) -
      ReachPad (pvJointOut b hv) (plain a)‖ ≤ δ+η :=
  pvJoined_error (Nat.le_add_right ..) (Nat.le_add_left ..) _ _ _ _ _ _
    (pvCore_run hc hδ a) (pvDecode_run hu hv hf hC hη a)

theorem pvJointWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) (hw : Fast l) :
    Fast (fun q => pvJointWidth (f q) (g q) (h q) (l q)) :=
  nplus (pvCoreWidth_fast hn hd hb) (pvDecodeWidth_fast hn hw)

theorem pvJoint_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hn : Fast f) (hd : Fast g) (hb : Fast h) (hw : Fast l)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvJointWidth (f q) (g q) (h q) (l q))
      (fun q => pvJoint (g q) (c q) (D q)) := by
  have hu := pvJointWidth_fast hn hd hb hw
  exact TMAdjoint.uniform_append
    (widen_uniform (pvCore_print hn hd hb hc) hu (fun _ => Nat.le_add_right ..))
    (widen_uniform (pvDecode_print hn hD) hu (fun _ => Nat.le_add_left ..))

theorem pvJoint_bound (hn : 0<n) (d : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    pvJointWidth n d b N+(pvJoint d c C).length ≤
      (W n+b)+c.length + N+C.length + 2110*n*(digits n+bits (d+n)+1) := by
  have hv := pvCore_bound hn d c
  have hh : (pvJoint d c C).length = (pvCore d c).length+C.length := by
    rw [pvJoint,List.length_append,widen_length,widen_length,pvDecode_length]
  rw [hh]
  change pvCoreWidth n d b + (digits n + N) + _ ≤ _
  have hw : digits n ≤ n*digits n := Nat.le_mul_of_pos_left _ hn
  nlinarith only [hv,hw,hn,Nat.zero_le (n*bits (d+n)),Nat.zero_le (digits n)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tie
section

/-! # Combining two printed widths without a separate time bound on either width -/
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

theorem pvHeading (h : m≤N) (g : Gate m) :
    EffectiveLibraryOutput.heading (placeGate (widenLayout h) g) =
      EffectiveLibraryOutput.heading g := by
  have hw := rewired (widenLayout h) id (fun _ => rfl) g
  rcases g.arity with h'|h'
  · rw [(TMParse.one_heading (placeGate (widenLayout h) g) h').1,(TMParse.one_heading g h').1,
      hw 0 (by omega)]
    rfl
  · rw [TMParse.two_heading (placeGate (widenLayout h) g) h',TMParse.two_heading g h',
      hw 0 (by omega),hw 1 (by omega)]
    rfl

theorem pvWidenDescriptions (h : m≤N) {c : Circuit m} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) c rows) :
    List.Forall₂ (Describes p) (widen h c) rows := by
  induction hr with
  | nil => exact .nil
  | @cons g y gs ys he _ ih =>
    refine .cons ?_ ih
    obtain ⟨A,hA,rfl⟩ := he
    refine ⟨A,hA,?_⟩
    rw [TMMatrix.record_eq g A,TMMatrix.record_eq (placeGate (widenLayout h) g) A,pvHeading]
    rfl

def pvTie (A : Circuit n) (B : Circuit m) : Circuit (n+m) :=
  widen (Nat.le_add_right ..) A ++ widen (Nat.le_add_left ..) B

theorem pvTie_length (A : Circuit n) (B : Circuit m) :
    (pvTie A B).length = A.length + B.length := by
  rw [pvTie,List.length_append,widen_length,widen_length]

theorem pvTie_print {A : ∀ q, Circuit (f q)} {B : ∀ q, Circuit (g q)}
    (ha : Uniform parameters f A) (hb : Uniform parameters g B) :
    Uniform parameters (fun q => f q+g q) (fun q => pvTie (A q) (B q)) := by
  obtain ⟨y,hy,h₁⟩ := (uniform_iff parameters A).mp ha
  obtain ⟨z,hz,h₂⟩ := (uniform_iff parameters B).mp hb
  let D := fun q => pvTie (A q) (B q)
  apply (uniform_iff parameters D).mpr
  have hc : Writes (charge parameters D) (query parameters) y := by
    refine hy.reindex id Polynomial.X ?_
    intro t
    simp only [Polynomial.eval_X,id,charge,D,pvTie_length]
    omega
  have hd : Writes (charge parameters D) (query parameters) z := by
    refine hz.reindex id Polynomial.X ?_
    intro t
    simp only [Polynomial.eval_X,id,charge,D,pvTie_length]
    omega
  let a := fun i : ℕ × ℕ => TMParse.number (y i)
  let b := fun i : ℕ × ℕ => TMParse.number (z i)
  have ht := EffectiveLibraryInteger.tuple (f:=a) (g:=b)
    (TMParse.number_fast.apply (u:=y) hc) (TMParse.number_fast.apply (u:=z) hd)
  have hu := (TMPlaceCore.fast_unsigned.comp nat_add).apply
    (u:=fun i => (a i,b i)) ht
  have hy' := TMParse.rest_fast.apply (u:=y) hc
  have hz' := TMParse.rest_fast.apply (u:=z) hd
  refine ⟨_,hu.append (hy'.append hz'),?_⟩
  intro t
  obtain ⟨s,hs,es⟩ := h₁ t
  obtain ⟨r,hr,er⟩ := h₂ t
  refine ⟨s ++ r,List.rel_append
    (pvWidenDescriptions (Nat.le_add_right ..) hs)
    (pvWidenDescriptions (Nat.le_add_left ..) hr),?_⟩
  simp only [a,b,es,er,TMParse.number_unsigned,TMParse.rest_unsigned,
    List.flatten_append]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Types
section

/-! # Explicit row-major registers for the two directional slot scans -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

abbrev positiveCodes (L : ℕ) := (L+1)*3+1
abbrev positiveDegrees (L : ℕ) := 100*L+1
abbrev positivePowerWidth (L : ℕ) := 500*L^2+2
abbrev positiveSiteWidth (L : ℕ) := L+2 + positiveDegrees L * positivePowerWidth L
abbrev positiveSlotWidth (L : ℕ) := 1 + positiveSiteWidth L
abbrev positiveStateWidth (L : ℕ) := positiveCodes L * positiveSlotWidth L
abbrev positiveRouteWidth (L : ℕ) := positiveCodes L * positiveCodes L
abbrev positiveHalfWidth (L : ℕ) :=
  positiveSiteWidth L + positiveStateWidth L + positiveRouteWidth L
abbrev positiveContextWidth (L : ℕ) := positiveHalfWidth L + positiveHalfWidth L
abbrev positiveRawWidth (L : ℕ) := ((L+2)+(L+2))+(1+1)

/-- Dyadic level first, then displacement. The distinguished slot comes last. -/
def positiveIndex (s : Code L) : Fin (positiveCodes L) :=
  match s with
  | none => ⟨(L+1)*3, Nat.lt_succ_self _⟩
  | some (e,a) => ⟨3*e.val+a.val, by unfold positiveCodes; omega⟩

def positiveCode (i : Fin (positiveCodes L)) : Code L :=
  if hi : i.val < (L+1)*3 then
    some (⟨i.val/3, by omega⟩,⟨i.val%3, Nat.mod_lt _ (by decide)⟩)
  else none

theorem positiveCode_index (s : Code L) : positiveCode (positiveIndex s) = s := by
  rcases s with _|⟨e,a⟩
  · simp [positiveCode,positiveIndex]
  rw [positiveCode,dif_pos (show (positiveIndex (some (e,a))).val < (L+1)*3 by
    simp only [positiveIndex]; omega)]
  simp only [positiveIndex,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem positiveIndex_code (i : Fin (positiveCodes L)) : positiveIndex (positiveCode i) = i := by
  apply Fin.ext
  have h := i.isLt
  unfold positiveCodes at h
  unfold positiveCode
  split <;> simp only [positiveIndex] <;> omega

def positiveEnum (L : ℕ) : Fin (positiveCodes L) ≃ Code L :=
  ⟨positiveCode,positiveIndex,positiveIndex_code,positiveCode_index⟩

def positiveSiteBits (z : SiteInfo L) : Bits (positiveSiteWidth L) :=
  join (code z.1) (pack (fun a : Deg L => code (z.2 a)))

def positiveSlotBits (q : Bool × SiteInfo L) : Bits (positiveSlotWidth L) :=
  join (fun _ : Fin 1 => q.1) (positiveSiteBits q.2)

def positiveStateBits (q : SlotState L) : Bits (positiveStateWidth L) :=
  pack (fun i : Fin (positiveCodes L) => positiveSlotBits (q (positiveCode i)))

def positiveRouteBits (r : Code L → Code L → Bool) : Bits (positiveRouteWidth L) :=
  pack (fun i : Fin (positiveCodes L) => fun j : Fin (positiveCodes L) =>
    r (positiveCode i) (positiveCode j))

def positiveHalfBits (x : Half L) : Bits (positiveHalfWidth L) :=
  join (join (positiveSiteBits x.1.1) (positiveStateBits x.1.2)) (positiveRouteBits x.2)

def positiveContextBits (x : Context L) : Bits (positiveContextWidth L) :=
  join (positiveHalfBits (x false)) (positiveHalfBits (x true))

def positiveRawBits (x : (Bool → Tick L) × (Bool → Bool)) : Bits (positiveRawWidth L) :=
  join (join (code (x.1 false)) (code (x.1 true)))
    (join (fun _ : Fin 1 => x.2 false) (fun _ : Fin 1 => x.2 true))

def positiveInputBits (x : RawInput m L) : Bits (m*positiveRawWidth L) :=
  pack (fun i => positiveRawBits (x i))

def positiveContextsBits (x : Fin m → Context L) : Bits (m*positiveContextWidth L) :=
  pack (fun i => positiveContextBits (x i))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Level
section

/-! # Local dyadic tests for level selection and the truncated endpoint -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

open Interpolation (level eligible level_eligible level_le)

theorem positiveEligible_step {x y i : ℕ} (h : eligible x y (i+1)) : eligible x y i := by
  rcases h with h|h
  · omega
  right
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at h
  omega

theorem positiveEligible_down {x y i j : ℕ} (h : eligible x y j) (hij : i≤j) :
    eligible x y i := by
  induction j with
  | zero => simp [eligible,show i=0 by omega]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl|hl
    · exact h
    exact ih (positiveEligible_step h) (by omega)

theorem positiveBelow (L x y i : ℕ) : i < Interpolation.level L x y ↔
    i < L ∧ y/2^(i+1)+1 < x/2^(i+1) := by
  constructor
  · intro h
    obtain he|he := positiveEligible_down (level_eligible L x y) (show i+1 ≤ _ from h)
    · omega
    exact ⟨h.trans_le (level_le L x y),he⟩
  rintro ⟨h₁,h₂⟩
  exact Nat.le_findGreatest (P:=eligible x y) h₁ (Or.inr h₂)

theorem positiveAbove (L x y i : ℕ) (hi : i≤L) :
    i ≤ Interpolation.level L x y ↔ ¬(0 < i ∧ ¬y/2^i+1 < x/2^i) := by
  constructor
  · intro h
    have h' := positiveEligible_down (level_eligible L x y) h
    unfold eligible at h'
    omega
  intro h
  exact Nat.le_findGreatest (P:=eligible x y) hi (by unfold eligible; omega)

def positiveGate (L x y i : ℕ) := ¬(i<L ∧ y/2^(i+1)+1 < x/2^(i+1))
def positiveFind (L x y i a : ℕ) :=
  positiveGate L x y i ∧ (i≤L ∧
    (¬(0 < i ∧ ¬y/2^i+1 < x/2^i) ∧ x/2^i=y/2^i+(a+1)))

theorem positiveFind_iff (L x y i a : ℕ) :
    positiveFind L x y i a ↔ i=Interpolation.level L x y ∧ x/2^i=y/2^i+(a+1) := by
  unfold positiveFind positiveGate
  rw [← positiveBelow]
  by_cases hi : i≤L
  · rw [← positiveAbove _ _ _ _ hi]
    omega
  have := level_le L x y
  omega

theorem positiveBase_bit (x y : Tick L) (hi : i<L+2) :
    (CBuildCell.base L (x,y)).getLsbD i = true ↔
      positiveGate L x.toNat y.toNat i ∧ y.getLsbD i = true := by
  simp only [CBuildCell.base,CBuildCell.lower,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,decide_eq_true hi,Bool.true_and,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,positiveGate,← positiveBelow]
  apply and_congr_right
  intro h
  rw [Nat.add_sub_of_le (le_of_not_gt h)]

theorem positiveTile_bit (x y : Tick L) (i : Fin (positiveCodes L)) :
    CBuildScan.tile L (x,y) (positiveCode i) = true ↔
      positiveFind L x.toNat y.toNat (i.val/3) (i.val%3) := by
  rw [positiveFind_iff,positiveCode]
  split
  · simp only [CBuildScan.tile,Bool.and_eq_true,decide_eq_true_eq]
  next hi =>
    have := level_le L x.toNat y.toNat
    rw [CBuildScan.tile]
    simp [show i.val/3 ≠ Interpolation.level L x.toNat y.toNat by omega]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Expr
section

/-! # Signed-word tests for individual bits of the selected dyadic endpoint -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

inductive PositiveArg where
  | cx | cy | nx | ny | place | bound | amount | low

def positiveValue (x y : Tick L) (i a : ℕ) : PositiveArg → ℕ
  | .cx => x.toNat / 2^i
  | .cy => y.toNat / 2^i
  | .nx => x.toNat / 2^(i+1)
  | .ny => y.toNat / 2^(i+1)
  | .place => i
  | .bound => L
  | .amount => a+1
  | .low => (y.getLsbD i).toNat

def positiveArgs (x y : Tick L) (i a : ℕ) (r : PositiveArg) :=
  BitVec.ofNat (L+6) (positiveValue x y i a r)

def positiveGuard : WordExpr PositiveArg :=
  eNot (eAnd (eLess (.var .place) (.var .bound)) (eLess (.var .ny + 1) (.var .nx)))

def positiveBaseExpr : WordExpr PositiveArg := eAnd positiveGuard (.var .low)

def positiveHotExpr : WordExpr PositiveArg :=
  eAnd positiveGuard (eAnd (eLe (.var .place) (.var .bound))
    (eAnd (eNot (eAnd (eLess 0 (.var .place)) (eNot (eLess (.var .cy + 1) (.var .cx)))))
      (eEq (.var .cx) (.var .cy + .var .amount))))

theorem positiveVar (x y : Tick L) (i a : ℕ) (r : PositiveArg) :
    ExprVal (positiveArgs x y i a) (.var r) (positiveValue x y i a r:ℤ) :=
  (BitVec.ofInt_natCast _ _).symm

theorem positiveLimit (x : Tick L) (i : ℕ) :
    x.toNat / 2^i+3 < 2^(L+6-1) := by
  have hu := (Nat.div_le_self x.toNat (2^i)).trans_lt x.isLt
  rw [show L+6-1=L+2+3 by omega,pow_add]
  have hp : 0 < (2:ℕ)^(L+2) := by positivity
  rw [show (2:ℕ)^3=8 by decide]
  omega

theorem positiveLevelLimit (L : ℕ) : L+2 < 2^(L+6-1) :=
  (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem positiveGuard_val (x y : Tick L) (hi : i<L+2) (a : ℕ) :
    ExprFlag (positiveArgs x y i a) positiveGuard (positiveGate L x.toNat y.toNat i) := by
  have hc := positiveVar x y i a
  have hw : 0<L+6 := Nat.succ_pos _
  have hx := positiveLimit x (i+1)
  have hy := positiveLimit y (i+1)
  have hr := positiveLevelLimit L
  have he : ExprVal (positiveArgs x y i a) (.var .ny + 1)
      ((y.toNat / 2^(i+1)+1:ℕ):ℤ) := by
    rw [Int.natCast_add,Int.natCast_one]
    exact eAdd (hc .ny) (eOne _)
  convert eNot_val (eAnd_val (eNat_lt (I:=i) (J:=L) hw (hc .place) (hc .bound)
    (by omega) (by omega)) (eNat_lt (J:=x.toNat / 2^(i+1)) hw he (hc .nx)
      (by omega) (by omega))) using 1 <;> rfl

theorem positiveBaseExpr_val (x y : Tick L) (hi : i<L+2) (a : ℕ) :
    ExprFlag (positiveArgs x y i a) positiveBaseExpr
      ((CBuildCell.base L (x,y)).getLsbD i = true) := by
  have he : ExprFlag (positiveArgs x y i a) (.var .low) (y.getLsbD i = true) := by
    have hp := positiveVar x y i a .low
    unfold ExprFlag
    convert hp using 1
    simp only [positiveValue]
    cases y.getLsbD i <;> simp
  simpa only [positiveBaseExpr,positiveBase_bit x y hi] using eAnd_val (positiveGuard_val x y hi a) he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Hot
section

/-! # The same cell test produces the route predicate and the lower endpoint -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

theorem positiveHotExpr_val (x y : Tick L) (i : Fin (positiveCodes L)) :
    ExprFlag (positiveArgs x y (i.val/3) (i.val%3)) positiveHotExpr
      (CBuildScan.tile L (x,y) (positiveCode i) = true) := by
  let j := i.val/3
  let a := i.val%3
  let U := positiveArgs x y j a
  have hc := positiveVar x y j a
  have hw : 0<L+6 := Nat.succ_pos _
  have hx := positiveLimit x j
  have hy := positiveLimit y j
  have hr := positiveLevelLimit L
  have hj : j<L+2 := by
    have := i.isLt
    unfold positiveCodes at this
    unfold j
    omega
  have ha : a<3 := Nat.mod_lt _ (by decide)
  have he : ExprVal U (.var .cy + 1) ((y.toNat / 2^j+1:ℕ):ℤ) := by
    rw [Int.natCast_add,Int.natCast_one]
    exact eAdd (hc .cy) (eOne _)
  have hf : ExprVal U (.var .cy + .var .amount) ((y.toNat / 2^j+(a+1):ℕ):ℤ) := by
    rw [Int.natCast_add]
    exact eAdd (hc .cy) (hc .amount)
  have h₁ := eNat_le (I:=j) (J:=L) hw (hc .place) (hc .bound) (by omega) (by omega)
  have h₂ := eNat_lt (I:=0) (J:=j) hw (eZero U) (hc .place) (by omega) (by omega)
  have h₃ := eNat_lt (J:=x.toNat/2^j) hw he (hc .cx) (by omega) (by omega)
  have h₄ := eNat_eq (I:=x.toNat/2^j) hw (hc .cx) hf (by omega) (by omega)
  have hu := eAnd_val (positiveGuard_val x y hj a)
    (eAnd_val h₁ (eAnd_val (eNot_val (eAnd_val h₂ (eNot_val h₃))) h₄))
  convert hu using 1
  · rfl
  exact positiveTile_bit x y i

def positiveCellSize (L : ℕ) (hot : Bool) :=
  if hot then positiveCodes L else L+2

def positiveCellPlace (hot : Bool) (j : ℕ) := if hot then j/3 else j

def positiveCellExpr (hot : Bool) := if hot then positiveHotExpr else positiveBaseExpr

def positiveCellBits (x y : Tick L) : (hot : Bool) → Bits (positiveCellSize L hot)
  | false => code (CBuildCell.base L (x,y))
  | true => fun i => CBuildScan.tile L (x,y) (positiveCode i)

theorem positiveCell_val (x y : Tick L) (hot : Bool) (i : Fin (positiveCellSize L hot)) :
    ExprFlag (positiveArgs x y (positiveCellPlace hot i.val) (i.val%3)) (positiveCellExpr hot)
      (positiveCellBits x y hot i = true) := by
  cases hot
  · exact positiveBaseExpr_val x y i.isLt _
  exact positiveHotExpr_val x y i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Ports
section

/-! # Bit wiring for dynamic coordinates and static dyadic scales -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def positiveShift (z w : ℕ) (X : ℕ → ℕ) (i : ℕ) := beyond i (zeroHigh z w X)

theorem positiveShift_safe (hz : z<N) (hx : Accepts N w X) (i u : ℕ) :
    Accepts N u (positiveShift z w X i) :=
  beyond_safe (zeroHigh_safe hz hx (i+u)) le_rfl

theorem positiveShift_read {x : BitVec w} (hz : FixedPair v z) (hx : Stores v X x) (i u : ℕ) :
    Stores v (positiveShift z w X i) (BitVec.ofNat u (x.toNat / 2^i)) := by
  intro j hj
  rw [BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and,← Nat.shiftRight_eq_div_pow,
    Nat.testBit_shiftRight,BitVec.testBit_toNat]
  rw [positiveShift,beyond,zeroHigh]
  split
  · exact hx _ ‹_›
  rw [hz.1,BitVec.getLsbD_of_ge _ _ (by omega)]

theorem positiveLow_read {x : BitVec w} (hz : FixedPair v z) (hx : Stores v X x) (i u : ℕ) :
    Stores v (zeroHigh z 1 (positiveShift z w X i)) (BitVec.ofNat u (x.getLsbD i).toNat) := by
  intro j hj
  rw [zeroHigh,BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and]
  split
  · have he := positiveShift_read hz hx i 1 0 (by decide)
    rw [BitVec.getLsbD_ofNat,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,
      BitVec.testBit_toNat,Nat.add_zero] at he
    rw [show j=0 by omega, he]
    cases x.getLsbD i <;> rfl
  rw [hz.1]
  symm
  exact Nat.testBit_eq_false_of_lt (by
    have h : 2 ≤ 2^j := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤j by omega))
    cases x.getLsbD i <;> simp <;> omega)

def positiveFields (z L : ℕ) (X Y : ℕ → ℕ) (i a : ℕ) : PositiveArg → ℕ → ℕ
  | .cx => positiveShift z (L+2) X i
  | .cy => positiveShift z (L+2) Y i
  | .nx => positiveShift z (L+2) X (i+1)
  | .ny => positiveShift z (L+2) Y (i+1)
  | .place => fixedWord z i
  | .bound => fixedWord z L
  | .amount => fixedWord z (a+1)
  | .low => zeroHigh z 1 (positiveShift z (L+2) Y i)

theorem positiveFields_safe (hz : z+2≤N) (hx : Accepts N (L+2) X) (hy : Accepts N (L+2) Y)
    (i a : ℕ) (r : PositiveArg) : Accepts N (L+6) (positiveFields z L X Y i a r) := by
  cases r
  · exact positiveShift_safe (by omega) hx _ _
  · exact positiveShift_safe (by omega) hy _ _
  · exact positiveShift_safe (by omega) hx _ _
  · exact positiveShift_safe (by omega) hy _ _
  · exact (fixedWord_safe _ _ _).weaken hz
  · exact (fixedWord_safe _ _ _).weaken hz
  · exact (fixedWord_safe _ _ _).weaken hz
  exact zeroHigh_safe (by omega) (positiveShift_safe (by omega) hy _ _) _

theorem positiveFields_read {x y : Tick L} (hz : FixedPair v z) (hx : Stores v X x)
    (hy : Stores v Y y) (i a : ℕ) (r : PositiveArg) :
    Stores v (positiveFields z L X Y i a r) (positiveArgs x y i a r) := by
  cases r
  · exact positiveShift_read hz hx _ _
  · exact positiveShift_read hz hy _ _
  · exact positiveShift_read hz hx _ _
  · exact positiveShift_read hz hy _ _
  · exact const_stores hz _ _
  · exact const_stores hz _ _
  · exact const_stores hz _ _
  exact positiveLow_read hz hy _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Circuit
section

/-! # Endpoint and tile maps on two tick registers -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

abbrev positiveTimeWidth (L : ℕ) := (L+2)+(L+2)

def positiveCellRead (L : ℕ) (hot : Bool) (j : ℕ) :=
  positiveFields (positiveTimeWidth L) L (fun i => 0+i) (fun i => L+2+i)
    (positiveCellPlace hot j) (j%3)

def positiveCellFee (L : ℕ) (hot : Bool) :=
  2 + eUnit (L+6) (positiveCellExpr hot)*positiveCellSize L hot

def positiveCellRows (L : ℕ) (hot : Bool) :=
  concatAt 2 firstPair (eRows (positiveTimeWidth L+2) (positiveTimeWidth L) (L+6)
    (positiveCellExpr hot) (positiveCellRead L hot))

def positiveCellOut (L : ℕ) (hot : Bool) (j : ℕ) :=
  eItem (positiveTimeWidth L+2) (positiveTimeWidth L) (L+6)
    (positiveCellExpr hot) (positiveCellRead L hot) j 0

theorem positiveCell_ready (L : ℕ) (hot : Bool) :
    ∀ j<positiveCellSize L hot, ∀ r, Accepts (positiveTimeWidth L+2) (L+6)
      (positiveCellRead L hot j r) := by
  intro j _ r
  exact positiveFields_safe le_rfl ((seq_at 0 _).weaken (by omega))
    ((seq_at _ _).weaken (Nat.le_add_right _ _)) _ _ _

def positiveCellMap (L : ℕ) (hot : Bool) : BinaryMap (positiveTimeWidth L) (positiveCellSize L hot) where
  count := positiveCellFee L hot
  rows := positiveCellRows L hot
  out := positiveCellOut L hot
  pos := by cases hot <;> exact Nat.succ_pos _
  safe := concat_safe (firstPair_safe _)
    (eRows_safe _ le_rfl (Nat.succ_pos _) (positiveCell_ready L hot))
  ready := by
    rw [positiveCellFee,← Nat.add_assoc]
    exact fun j hj => eItem_before _ le_rfl (positiveCell_ready L hot) hj 0 (Nat.succ_pos _)

def positiveCellBase (L : ℕ) := positiveCellMap L false
def positiveCellTile (L : ℕ) := positiveCellMap L true

theorem positiveCellMap_run (x y : Tick L) (hot : Bool) :
    ComputesBits (positiveCellMap L hot) (join (code x) (code y)) (positiveCellBits x y hot) := by
  intro v hx hh
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  change Runs _ (positiveCellFee L hot) (positiveCellRows L hot) v at hh
  unfold positiveCellFee positiveCellRows at hh
  obtain ⟨hz,hr⟩ := concat_run hh
  have hc := firstPair_run hz
  intro j
  have hi := positiveFields_read hc (stores_code.mpr (reads_at ha)) (stores_code.mpr (reads_at hb))
    (positiveCellPlace hot j.val) (j.val%3)
  have he := expr_run (positiveCellExpr hot) (Nat.succ_pos _) hc hi
    (concat_run (tile_run hr j.val j.isLt)).1
  have ho := flagAt (Nat.succ_pos _) (positiveCell_val x y hot j) he
  rw [Bool.decide_eq_true] at ho
  exact ho

theorem positiveCellBase_run (x y : Tick L) :
    ComputesBits (positiveCellBase L) (join (code x) (code y)) (code (CBuildCell.base L (x,y))) :=
  positiveCellMap_run x y false

theorem positiveCellTile_run (x y : Tick L) :
    ComputesBits (positiveCellTile L) (join (code x) (code y))
      (fun i => CBuildScan.tile L (x,y) (positiveCode i)) :=
  positiveCellMap_run x y true

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Print
section

/-! # Fast binary addresses for the dynamic cell operations -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

theorem positiveTimeWidth_fast (hf : Fast f) : Fast (fun q => positiveTimeWidth (f q)) :=
  nplus (nplus hf (fast_const 2)) (nplus hf (fast_const 2))

theorem positiveCodes_fast (hf : Fast f) : Fast (fun q => positiveCodes (f q)) :=
  nplus (nprod (nplus hf (fast_const 1)) (fast_const 3)) (fast_const 1)

theorem positiveCellSize_fast (hf : Fast f) (hot : Bool) :
    Fast (fun q => positiveCellSize (f q) hot) := by
  cases hot
  · exact nplus hf (fast_const 2)
  exact positiveCodes_fast hf

theorem positiveCellFee_fast (hf : Fast f) (hot : Bool) :
    Fast (fun q => positiveCellFee (f q) hot) :=
  nplus (fast_const 2) (nprod (eUnit_fast (positiveCellExpr hot) (nplus hf (fast_const 6)))
    (positiveCellSize_fast hf hot))

theorem positiveCellRead_fast (hf : Fast f) (hot : Bool) {j : ℕ → ℕ} (hj : Fast j) (r : PositiveArg) :
    TableBits (fun q => positiveCellRead (f q) hot (j q) r) := by
  have hz := positiveTimeWidth_fast hf
  have hw := nplus hf (fast_const 2)
  have he : Fast (fun q => positiveCellPlace hot (j q)) := by
    cases hot
    · exact hj
    exact TMDiv.nat_div.comp (hj.pair (fast_const 3))
  have hx : TableBits (fun q i => zeroHigh (positiveTimeWidth (f q)) (f q+2) (fun x => 0+x) i) :=
    fun {_} hi => zeroHigh_fast (S:=fun _ x => 0+x) hz hw (fun {_} hr => nplus (fast_const 0) hr) hi
  have hy : TableBits (fun q i => zeroHigh (positiveTimeWidth (f q)) (f q+2)
      (fun x => f q+2+x) i) :=
    fun {_} hi => zeroHigh_fast (S:=fun q x => f q+2+x) hz hw (fun {_} hr => nplus hw hr) hi
  intro i hi
  cases r
  · exact beyond_fast he hx hi
  · exact beyond_fast he hy hi
  · exact beyond_fast (nplus he (fast_const 1)) hx hi
  · exact beyond_fast (nplus he (fast_const 1)) hy hi
  · exact fixedWord_fast hz he hi
  · exact fixedWord_fast hz hf hi
  · exact fixedWord_fast hz (nplus (TMDiv.nat_mod.comp (hj.pair (fast_const 3))) (fast_const 1)) hi
  exact zeroHigh_fast hz (fast_const 1) (beyond_fast he hy) hi

theorem positiveCellRows_fast (hf : Fast f) (hot : Bool) :
    TableRows (fun q => positiveCellRows (f q) hot) := by
  intro i hi
  have hz := positiveTimeWidth_fast hf
  exact concat_fast (fast_const 2) firstPair_fast
    (eRows_fast (positiveCellExpr hot) (nplus hz (fast_const 2)) hz (nplus hf (fast_const 6))
      (positiveCellRead_fast hf hot)) hi

theorem positiveCellOut_fast (hf : Fast f) (hot : Bool) :
    TableBits (fun q => positiveCellOut (f q) hot) := by
  intro i hi
  have hz := positiveTimeWidth_fast hf
  exact eItem_fast (positiveCellExpr hot) (nplus hz (fast_const 2)) hz (nplus hf (fast_const 6))
    (positiveCellRead_fast hf hot) hi (fast_const 0)

theorem positiveCellMap_print (hf : Fast f) (hot : Bool) :
    BinaryPrinted (fun q => positiveCellMap (f q) hot) :=
  ⟨positiveCellFee_fast hf hot,positiveCellRows_fast (hf.comp TMPair.unpair.fst) hot,
    positiveCellOut_fast (hf.comp TMPair.unpair.fst) hot⟩

theorem positiveCellBase_print (hf : Fast f) : BinaryPrinted (fun q => positiveCellBase (f q)) :=
  positiveCellMap_print hf false

theorem positiveCellTile_print (hf : Fast f) : BinaryPrinted (fun q => positiveCellTile (f q)) :=
  positiveCellMap_print hf true

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell
section

/-! # Polynomial NAND counts for endpoint and route generation -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def positiveCellBound (L : ℕ) := 2+(exprCap positiveHotExpr+10)*(L+7)^2*positiveCodes L

theorem positiveCellBase_bound (L : ℕ) :
    (positiveCellBase L).count ≤ positiveCellBound L := by
  change 2+eUnit (L+6) positiveBaseExpr*(L+2) ≤ _
  exact Nat.add_le_add_left (Nat.mul_le_mul ((eUnit_bound positiveBaseExpr _).trans
    (Nat.mul_le_mul_right _ (show exprCap positiveBaseExpr+10 ≤ exprCap positiveHotExpr+10 by decide)))
      (by unfold positiveCodes;omega)) 2

theorem positiveCellTile_bound (L : ℕ) :
    (positiveCellTile L).count ≤ positiveCellBound L :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (eUnit_bound positiveHotExpr (L+6))) 2

theorem positiveCellBound_fast (hf : Fast f) :
    Fast (fun q => positiveCellBound (f q)) := by
  simp only [positiveCellBound,sq]
  exact nplus (fast_const 2) (nprod (nprod (fast_const _)
    (nprod (nplus hf (fast_const 7)) (nplus hf (fast_const 7)))) (positiveCodes_fast hf))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Prelude
section

/-! # Polynomial-size printed word maps -/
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
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

open CBuildFixed (p Word evalInput rawInput powerWord monomial expansion summand invWord raw)
open CFourNumeric (degree)
open CFourCoeff (Deg)
open CFourSlots (Code)
open ElementaryFixed (quant mul ofNatWord)
open ElementarySize (IsPolynomial const)
open CBuildLists (Context)
open SchurCode (pack)
variable {L : ℕ} {L' K' A' : ℕ → ℕ} {c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

theorem BinaryPrinted.choose {p₀ : ℕ → Prop} [DecidablePred p₀] {G : ∀ q, BinaryMap (f q) (g q)}
    (hc : Fast (fun q => decide (p₀ q))) (hf : BinaryPrinted F) (hg : BinaryPrinted G) :
    BinaryPrinted (fun q => if p₀ q then F q else G q) := by
  constructor
  · simp only [apply_ite BinaryMap.count]
    exact A2TM.choose hc hf.count hg.count
  · intro i hi
    simp only [apply_ite BinaryMap.rows,ite_apply]
    exact A2TM.choose (hc.comp TMPair.unpair.fst) (hf.rows hi) (hg.rows hi)
  · intro i hi
    simp only [apply_ite BinaryMap.out,ite_apply]
    exact A2TM.choose (hc.comp TMPair.unpair.fst) (hf.ports hi) (hg.ports hi)

structure WordPrinted (F : ∀ q, BinaryMap (f q) (g q)) : Prop where
  input : Fast f
  output : Fast g
  printed : BinaryPrinted F

theorem WordPrinted.comp (hq : WordPrinted G) (hp : WordPrinted F) :
    WordPrinted (fun q => (G q).comp (F q)) :=
  ⟨hp.input,hq.output,hq.printed.comp hp.printed hp.input hp.output⟩

theorem WordPrinted.pair (hp : WordPrinted F) (hr : WordPrinted H) :
    WordPrinted (fun q => (F q).pair (H q)) :=
  ⟨hp.input,nplus hp.output hr.output,hp.printed.pair hr.printed hp.input hp.output⟩

theorem WordPrinted.fst (hf : Fast f) (hg : Fast g) (hn : ∀ q, 0<f q) :
    WordPrinted (fun q => BinaryMap.fst (hn q) (g q)) :=
  ⟨nplus hf hg,hf,BinaryPrinted.fst hn g⟩

theorem WordPrinted.snd (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<g q) :
    WordPrinted (fun q => BinaryMap.snd (f q) (hm q)) :=
  ⟨nplus hf hg,hg,BinaryPrinted.snd hf hm⟩

theorem WordPrinted.entry {i : ∀ q, Fin (f q)} (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<g q)
    (hi : Fast (fun q => (i q).val)) :
    WordPrinted (fun q => BinaryMap.entry (hm q) (i q)) :=
  ⟨nprod hf hg,hg,BinaryPrinted.entry hm hg hi⟩

theorem WordPrinted.pad (hp : WordPrinted F) (hl : Fast l) (hk : ∀ q, (F q).count ≤ l q) :
    WordPrinted (fun q => (F q).pad (l q) (hk q)) :=
  ⟨hp.input,hp.output,hp.printed.pad hl hk⟩

theorem WordPrinted.reindex (hp : WordPrinted F) (hl : Fast l) :
    WordPrinted (fun q => F (l q)) :=
  ⟨hp.input.comp hl,hp.output.comp hl,hp.printed.reindex hl⟩

namespace PositiveFixed

abbrev widthOf (L : ℕ) := CBuildFixed.w L

theorem width_pos (L : ℕ) : 0 < widthOf L := Nat.add_pos_right _ (by decide)

theorem p_small (hL : Small L') : Small (fun q => p (L' q)) :=
  (Small.const 5000).mul (hL.pow 2)

theorem width_small (hL : Small L') : Small (fun q => widthOf (L' q)) :=
  ((Small.const 2).mul (p_small hL)).add (Small.const 4)

theorem degree_small (hL : Small L') : Small (fun q => CFourNumeric.degree (L' q)) :=
  (Small.const 100).mul hL

theorem degrees_small (hL : Small L') : Small (fun q => positiveDegrees (L' q)) :=
  (degree_small hL).add (Small.const 1)

theorem bounded_small (hf : Fast f) (hg : Small g) (hh : ∀ q, f q ≤ g q) : Small f := by
  obtain ⟨P,hP⟩ := hg.bound
  exact EffectiveLibraryArithmetic.decode
    (EffectiveLibraryInteger.unsigned_iff.mpr hf) P (fun q => (hh q).trans (hP q))

theorem min_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => min (f q) (g q)) := by
  simp only [min_def]
  exact A2TM.choose (EffectiveLibraryBinary.nat_le.comp (hf.pair hg)) hf hg

theorem min_small (hf : Fast f) (hg : Small g) : Small (fun q => min (f q) (g q)) :=
  bounded_small (min_fast hf hg.binary) hg (fun _ => min_le_right ..)

theorem width_cost : IsPolynomial widthOf :=
  ((const 2).mul ((const 5000).mul (ElementarySize.index.pow 2))).add (const 4)

theorem degree_cost : IsPolynomial CFourNumeric.degree := (const 100).mul ElementarySize.index

theorem degrees_cost : IsPolynomial positiveDegrees := degree_cost.add (const 1)

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Stable
section

/-! # Stable sorting on arbitrary bit payloads with retained input addresses -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

abbrev both (n a b : ℕ) := n*a+n*b

def keySide (a : ℕ) := wordAt 0 a
def paySide (n a b : ℕ) := wordAt (n*a) b

def networkRows (n a b : ℕ) :=
  stableRows (both n a b) n a b (keySide a) (paySide n a b)
def networkOut (n a b : ℕ) :=
  stableBank (both n a b) n a b (keySide a) (paySide n a b)

theorem both_ready (n a b : ℕ) : ReadyRows (both n a b) a b n (keySide a) (paySide n a b) := by
  refine ⟨fun i hi => (wordAt_before 0 n a i hi).weaken ?_,wordAt_before (n*a) n b⟩
  rw [Nat.zero_add]
  exact Nat.le_add_right ..

theorem network_ready (n a b : ℕ) :
    Available (both n a b+stableCost n a b) n b (networkOut n a b) ∧
    Available (both n a b+stableCost n a b) n (bits (n+1)) (placeBank b (networkOut n a b)) :=
  let h := stable_ranges (stable_before (both_ready n a b))
  ⟨h.1,h.2.1⟩

theorem packedAt {u : Fin n → Bits w} (hv : AtBits v z (pack u)) (i : Fin n) :
    Reads v (wordAt z w i.val) (u i) := by
  intro j
  have h := hv (finProdFinEquiv (i,j))
  change v (z+(j.val+w*i.val)) = _ at h
  rw [SchurCode.pack_bit] at h
  unfold wordAt
  rw [Nat.add_assoc,Nat.add_comm (w*i.val)]
  exact h

theorem packedRead {u : Fin n → Bits w} {P : DataBank}
    (hp : ∀ i : Fin n, Reads v (P i.val) (u i)) :
    Reads v (interleave w P) (pack u) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w)).surjective i
  change v (interleave w P (l.val+w*j.val)) = _
  rw [Nat.add_comm,interleave_position P j.val l.val l.isLt,hp j l]
  exact (SchurCode.pack_bit u j l).symm

theorem word_repr (s : Bits b) : ∃ y : Word b, code (BitVec.ofFin y) = s := by
  have hinj : Function.Injective (fun y : Fin (2^b) => code (BitVec.ofFin y)) :=
    fun _ _ he => congrArg BitVec.toFin (BitCircuit.Encoding.inj he)
  have hcard : Fintype.card (Fin (2^b)) = Fintype.card (Bits b) := by
    simp [Bits,Fintype.card_fun]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hcard⟩).2 s

theorem word_reads (y : Word b) :
    Reads v X (code (BitVec.ofFin y)) ↔ Encodes v b X y.val := by
  have he : BitVec.ofFin y = BitVec.ofNat b y.val := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [he]
  exact as_nat_tap

theorem network_run {α : Type} [LinearOrder α] {k : Fin n → α}
    {s : Fin n → Bits b} {toWord : α → Word a} (hm : StrictMono toWord)
    (he : ∀ i : Fin n, Encodes v a (keySide a i.val) (toWord (k i)).val)
    (hs : AtBits v (n*a) (pack s))
    (hu : Runs (both n a b) (stableCost n a b) (networkRows n a b) v) :
    (∀ i : Fin n, Reads v (networkOut n a b i.val) (s (Tuple.sort k i))) ∧
    (∀ i : Fin n, Encodes v (bits (n+1)) (placeBank b (networkOut n a b) i.val)
      (Tuple.sort k i).val) := by
  choose y hy using fun i => word_repr (s i)
  let r : RoutingRecord.Data a b n := fun i => (toWord (k i),y i)
  have hr : RecordInputs v r (keySide a) (paySide n a b) := by
    intro i
    refine ⟨he i,(word_reads (y i)).mp ?_⟩
    rw [hy]
    exact packedAt hs i
  obtain ⟨σ,_,hp,ho,hf⟩ := stable_output hr hu
  have ht : σ = Tuple.sort k := by
    apply Tuple.eq_sort_iff.mpr
    refine ⟨fun {i j} hij => hm.le_iff_le.mp (ho i j hij),?_⟩
    intro i j hij h
    exact lt_of_le_of_ne (hf i j hij.le (congrArg toWord h)) (σ.injective.ne hij.ne)
  subst σ
  refine ⟨fun i => ?_,fun i => (hp i).2.1⟩
  rw [← hy]
  exact (word_reads _).mpr (hp i).1

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Pass
section

/-! # Uniform passes for stable partitioning and index inversion -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

def payload (hn : 0<n) (a : ℕ) (hb : 0<b) : BinaryMap (both n a b) (n*b) :=
  ⟨stableCost n a b,networkRows n a b,interleave b (networkOut n a b),Nat.mul_pos hn hb,
    stable_safe (both_ready n a b),interleave_safe (network_ready n a b).1⟩

theorem payload_run {α : Type} [LinearOrder α] {k : Fin n → α}
    {X : Fin n → Bits a} (hn : 0<n) (hb : 0<b) (s : Fin n → Bits b)
    {toWord : α → Word a} (hm : StrictMono toWord)
    (he : ∀ i j, X i j = (toWord (k i)).val.testBit j.val) :
    ComputesBits (payload hn a hb) (join (pack X) (pack s)) (pack (s ∘ Tuple.sort k)) := by
  intro v hv hu
  obtain ⟨hx,hs⟩ := at_join.mp hv
  rw [Nat.zero_add] at hs
  apply packedRead
  refine (network_run (k:=k) hm ?_ hs hu).1
  intro i j hj
  exact (packedAt hx i ⟨j,hj⟩).trans (he i _)

def sortedIndex (hn : 2≤n) : BinaryMap (both n (bits n) (bits n)) (n*bits n) :=
  let d := bits n
  let h : 0 < d := Nat.clog_pos (by decide) hn
  let hh : d ≤ bits (n+1) := Nat.clog_mono_right 2 (Nat.le_succ n)
  ⟨stableCost n d d,networkRows n d d,interleave d (placeBank d (networkOut n d d)),
    Nat.mul_pos (by omega) h,stable_safe (both_ready n d d),
    interleave_safe (fun i hi j hj => (network_ready n d d).2 i hi j (hj.trans_le hh))⟩

theorem letter_mono (n : ℕ) : StrictMono (LabelRank.letter (d:=n)) :=
  fun _ _ h => h

def listFin (u : Fin n → Fin n) : Bits (n*bits n) := pack (fun i => code (u i))

theorem sortedIndex_run (hn : 2≤n) (u : Fin n → Fin n) :
    ComputesBits (sortedIndex hn) (join (listFin u) (listFin u)) (listFin (Tuple.sort u)) := by
  intro v hv hu
  obtain ⟨hx,hs⟩ := at_join.mp hv
  rw [Nat.zero_add] at hs
  have h (i : Fin n) : Encodes v (bits n) (keySide (bits n) i.val)
      (LabelRank.letter (u i)).val :=
    (reads_word (fin_numbered (u i))).mp (packedAt (u:=fun j => code (u j)) hx i)
  have ht := (network_run (k:=u) (s:=fun i => code (u i)) (letter_mono n) h hs hu).2
  refine packedRead (u:=fun i => code (Tuple.sort u i))
    (P:=placeBank (bits n) (networkOut n (bits n) (bits n))) ?_
  intro i
  apply (reads_word (fin_numbered _)).mpr
  exact fun j hj => ht i j (hj.trans_le (Nat.clog_mono_right 2 (Nat.le_succ n)))

theorem invert_perm (σ : Equiv.Perm (Fin n)) : Tuple.sort σ = σ.symm := by
  symm
  apply Tuple.eq_sort_iff.mpr
  constructor
  · intro i j hij
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hij
  · intro i j hij he
    simp only [Equiv.apply_symm_apply] at he
    exact False.elim (hij.ne he)

theorem both_fast (hn : Fast n') (ha : Fast a') (hb : Fast b') :
    Fast (fun q => both (n' q) (a' q) (b' q)) := nplus (nprod hn ha) (nprod hn hb)

theorem networkRows_fast (hn : Fast n') (ha : Fast a') (hb : Fast b') :
    TableRows (fun q => networkRows (n' q) (a' q) (b' q)) :=
  fun {_} hi => stableRows_fast (both_fast hn ha hb) hn ha hb
    (wordAt_fast (fast_const 0) ha) (wordAt_fast (nprod hn ha) hb) hi

theorem networkOut_fast (hn : Fast n') (ha : Fast a') (hb : Fast b') :
    BinaryBank (fun q => networkOut (n' q) (a' q) (b' q)) :=
  fun {_} hi => stableBank_fast (both_fast hn ha hb) hn ha hb
    (wordAt_fast (fast_const 0) ha) (wordAt_fast (nprod hn ha) hb) hi

theorem payload_print (hn : Fast n') (ha : Fast a') (hb : Fast b')
    (hn₀ : ∀ q, 0<n' q) (hb₀ : ∀ q, 0<b' q) :
    WordPrinted (fun q => payload (hn₀ q) (a' q) (hb₀ q)) :=
  let hu := TMPair.unpair.fst
  ⟨both_fast hn ha hb,nprod hn hb,stableCost_fast hn ha hb,
    networkRows_fast (hn.comp hu) (ha.comp hu) (hb.comp hu),
    interleave_fast (hb.comp hu) (networkOut_fast (hn.comp hu) (ha.comp hu) (hb.comp hu))⟩

theorem sortedIndex_print (hf : Fast n') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => sortedIndex (hn q)) :=
  let ht := index_fast.comp hf
  let hu := TMPair.unpair.fst
  let hv := ht.comp hu
  ⟨both_fast hf ht ht,nprod hf ht,stableCost_fast hf ht ht,
    networkRows_fast (hf.comp hu) hv hv,
    interleave_fast hv (placeBank_fast hv (networkOut_fast (hf.comp hu) hv hv))⟩

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Layout
section

/-! # Length, row-major cells and standard-tableau addresses -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

abbrev loc (n : ℕ) := bits n + bits n
abbrev cell (n d : ℕ) := loc n + bits d
abbrev paper (n d : ℕ) := n*cell n d + n*loc n
abbrev span (n d : ℕ) := bits (n+1)+paper n d

theorem smallPos (hn : 2≤n) : 0<bits n := Nat.clog_pos (by decide) hn
theorem keyPos (hn : 2≤n) : 0<bits (n+1) := Nat.clog_pos (by decide) (by omega)
theorem locPos (hn : 2≤n) : 0<loc n := Nat.add_pos_left (smallPos hn) _
theorem cellPos (hn : 2≤n) (d : ℕ) : 0<cell n d := Nat.add_pos_left (locPos hn) _
theorem gridPos (hn : 2≤n) (d : ℕ) : 0<n*cell n d := Nat.mul_pos (by omega) (cellPos hn d)
theorem pathPos (hn : 2≤n) : 0<n*loc n := Nat.mul_pos (by omega) (locPos hn)
theorem paperPos (hn : 2≤n) (d : ℕ) : 0<paper n d := Nat.add_pos_left (gridPos hn d) _
theorem spanPos (hn : 2≤n) (d : ℕ) : 0<span n d := Nat.add_pos_left (keyPos hn) _

theorem loc_fast (hn : Fast n') : Fast (fun q => loc (n' q)) :=
  nplus (index_fast.comp hn) (index_fast.comp hn)
theorem cell_fast (hn : Fast n') (hd : Fast d') : Fast (fun q => cell (n' q) (d' q)) :=
  nplus (loc_fast hn) (index_fast.comp hd)
theorem paper_fast (hn : Fast n') (hd : Fast d') : Fast (fun q => paper (n' q) (d' q)) :=
  nplus (nprod hn (cell_fast hn hd)) (nprod hn (loc_fast hn))
theorem span_fast (hn : Fast n') (hd : Fast d') : Fast (fun q => span (n' q) (d' q)) :=
  nplus (digit_function_fast.comp hn) (paper_fast hn hd)

def page (l : Fin (n+1)) (u : Fin n → Record n d) (p : Fin n → Fin n × Fin n) :
    Bits (span n d) :=
  join (code l) (join (pack (fun i => code (u i))) (pack (fun i => code (p i))))

theorem padded_page (x : Label n d) : code (padded x) = page x.1 (high x) (tab x) := by
  unfold padded
  rw [pair_join]
  unfold LabelConversion.fullInput
  rw [pair_join]
  rfl

theorem output_page [NeZero n] [NeZero d] (x : Label n d) :
    code (out x) = page x.1 (SchurTrim.records x) (positions x) := by
  rw [out,pair_join,pair_join]
  rfl

def frontMap (hn : 2≤n) (d : ℕ) := BinaryMap.fst (keyPos hn) (paper n d)

def gridMap (hn : 2≤n) (d : ℕ) :=
  (BinaryMap.fst (gridPos hn d) (n*loc n)).comp
    (BinaryMap.snd (bits (n+1)) (paperPos hn d))

def pathMap (hn : 2≤n) (d : ℕ) :=
  (BinaryMap.snd (n*cell n d) (pathPos hn)).comp
    (BinaryMap.snd (bits (n+1)) (paperPos hn d))

variable (hn : 2≤n) (l : Fin (n+1)) (u : Fin n → Record n d) (p : Fin n → Fin n × Fin n)
include hn

theorem frontMap_run : ComputesBits (frontMap hn d) (page l u p) (code l) :=
  ComputesBits.fst _ _ _

theorem gridMap_run :
    ComputesBits (gridMap hn d) (page l u p) (pack (fun i => code (u i))) :=
  (ComputesBits.fst _ _ _).comp (ComputesBits.snd _ _ _)

theorem pathMap_run :
    ComputesBits (pathMap hn d) (page l u p) (pack (fun i => code (p i))) :=
  (ComputesBits.snd _ _ _).comp (ComputesBits.snd _ _ _)

omit hn

theorem frontMap_print (hf : Fast n') (hg : Fast d') (h₀ : ∀ q, 2≤n' q) :
    WordPrinted (fun q => frontMap (h₀ q) (d' q)) :=
  WordPrinted.fst (digit_function_fast.comp hf) (paper_fast hf hg) (fun q => keyPos (h₀ q))

theorem gridMap_print (hf : Fast n') (hg : Fast d') (h₀ : ∀ q, 2≤n' q) :
    WordPrinted (fun q => gridMap (h₀ q) (d' q)) :=
  (WordPrinted.fst (nprod hf (cell_fast hf hg)) (nprod hf (loc_fast hf))
    (fun q => gridPos (h₀ q) _)).comp
      (WordPrinted.snd (digit_function_fast.comp hf) (paper_fast hf hg)
        (fun q => paperPos (h₀ q) _))

theorem pathMap_print (hf : Fast n') (hg : Fast d') (h₀ : ∀ q, 2≤n' q) :
    WordPrinted (fun q => pathMap (h₀ q) (d' q)) :=
  (WordPrinted.snd (nprod hf (cell_fast hf hg)) (nprod hf (loc_fast hf))
    (fun q => pathPos (h₀ q))).comp
      (WordPrinted.snd (digit_function_fast.comp hf) (paper_fast hf hg)
        (fun q => paperPos (h₀ q) _))

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Arrange
section

/-! # A common pass that sorts cell records while preserving the active length and SYT -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

def arrange (hn : 2≤n) (d a : ℕ) (K : BinaryMap (n*cell n d) (n*a)) :
    BinaryMap (span n d) (span n d) :=
  let G := gridMap hn d
  let Q := (payload (show 0<n by omega) a (cellPos hn d)).comp ((K.comp G).pair G)
  (frontMap hn d).pair (Q.pair (pathMap hn d))

theorem arrange_count (hn : 2≤n) (d a : ℕ) (K : BinaryMap (n*cell n d) (n*a)) :
    (arrange hn d a K).count = K.count + stableCost n a (cell n d) := by
  change 0+((0+K.count+0+stableCost n a (cell n d))+0) = _
  simp only [zero_add,add_zero]

theorem arrange_run {α : Type} [LinearOrder α] {k : Fin n → α} {R : Fin n → Bits a}
    {K : BinaryMap (n*cell n d) (n*a)}
    (hn : 2≤n) (l : Fin (n+1)) (u : Fin n → Record n d) (p : Fin n → Fin n × Fin n)
    {toWord : α → Word a} (hm : StrictMono toWord)
    (he : ∀ i j, R i j = (toWord (k i)).val.testBit j.val)
    (hk : ComputesBits K (pack (fun i => code (u i))) (pack R)) :
    ComputesBits (arrange hn d a K) (page l u p) (page l (u ∘ Tuple.sort k) p) := by
  have hg := gridMap_run hn l u p
  have hh := (payload_run (by omega : 0<n) (cellPos hn d) (fun i => code (u i)) hm he).comp
    ((hk.comp hg).pair hg)
  exact (frontMap_run hn l u p).pair (hh.pair (pathMap_run hn l u p))

theorem arrange_print {K : ∀ q, BinaryMap (n' q*cell (n' q) (d' q)) (n' q*a' q)}
    (hf : Fast n') (hg : Fast d') (ha : Fast a') (hn : ∀ q, 2≤n' q)
    (hk : WordPrinted K) :
    WordPrinted (fun q => arrange (hn q) (d' q) (a' q) (K q)) := by
  have hp := payload_print hf ha (cell_fast hf hg)
    (fun q => by have := hn q;omega : ∀ q, 0<n' q) (fun q => cellPos (hn q) _)
  have hs := gridMap_print hf hg hn
  exact (frontMap_print hf hg hn).pair
    ((hp.comp ((hk.comp hs).pair hs)).pair (pathMap_print hf hg hn))

def rowKey (hn : 2≤n) (d : ℕ) : BinaryMap (n*cell n d) (n*bits n) :=
  BinaryMap.wiring (Nat.mul_pos (by omega) (smallPos hn))
    (interleave (bits n) (wordAt 0 (cell n d))) (by
      apply interleave_safe
      intro i hi j hj
      have ht := wordAt_before 0 n (cell n d) i hi j
        (show j < cell n d by unfold cell loc;omega)
      rwa [zero_add] at ht)

theorem rowKey_run (hn : 2≤n) (u : Fin n → Record n d) :
    ComputesBits (rowKey hn d) (pack (fun i => code (u i))) (listFin (fun i => (u i).1.1)) :=
  fun _ hx _ => packedRead (P:=wordAt 0 (cell n d)) (u:=fun i => code (u i).1.1)
    (fun i => (packedAt (u:=fun i => code (u i)) hx i).parts.1.parts.1)

theorem rowKey_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => rowKey (hn q) (d' q)) := by
  have hu := TMPair.unpair.fst
  have hc := cell_fast hf hg
  have ht := index_fast.comp hf
  exact ⟨nprod hf hc,nprod hf ht,fast_const 0,firstPair_fast,
    interleave_fast (ht.comp hu) (wordAt_fast (fast_const 0) (hc.comp hu))⟩

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Flag
section

/-! # Testing the alphabet boundary at each padded cell -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

def bound (hn : 2≤n) (i : ℕ) : Fin n := ⟨min i (n-1),by omega⟩

theorem bound_eq (hn : 2≤n) (i : Fin n) : bound hn i.val = i :=
  Fin.ext (min_eq_left (by omega))

theorem bound_fast (hf : Fast n') (hi : Fast i') (hn : ∀ q, 2≤n' q) :
    Fast (fun q => (bound (hn q) (i' q)).val) :=
  PositiveFixed.min_fast hi (nat_sub.comp (hf.pair (fast_const 1)))

def freshCost (n d : ℕ) := 2 + (1+7*bits (d+n))

def fresh (n d : ℕ) : BinaryMap (bits (d+n)) 1 :=
  let w := bits (d+n)
  ⟨freshCost n d,concatAt 2 firstPair (compareRows (w+2) (fixedWord w (d-1)) id),
    (fun _ => w+2+7*w),by decide,concat_safe (firstPair_safe _)
      (compare_safe (fixedWord_safe _ _ _) ((seq_safe _).weaken (Nat.le_add_right ..))),
    fun _ _ => by dsimp [freshCost,w];omega⟩

def bit (f : Bool) : Bits 1 := fun _ => f

theorem fresh_run (hd : 2≤d) (x : Fin (d+n)) :
    ComputesBits (fresh n d) (code x) (bit (decide (d≤x.val))) := by
  intro v hv hu _
  obtain ⟨hz,hc⟩ := concat_run hu
  have hi : d-1 < d+n := by omega
  have h := compare_result hc (fixedWord_run (firstPair_run hz) (d-1) _)
    ((reads_word (fin_numbered x)).mp (reads_seq hv))
    (hi.trans_le (Nat.le_pow_clog (by decide : 1<2) _))
    (x.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) _))
  simp only [show d-1 < x.val ↔ d ≤ x.val by omega] at h
  exact h

theorem freshCost_fast (hf : Fast n') (hg : Fast d') :
    Fast (fun q => freshCost (n' q) (d' q)) :=
  nplus (fast_const 2) (nplus (fast_const 1)
    (nprod (fast_const 7) (index_fast.comp (nplus hg hf))))

theorem fresh_print (hf : Fast n') (hg : Fast d') :
    WordPrinted (fun q => fresh (n' q) (d' q)) := by
  have hw := index_fast.comp (nplus hg hf)
  have hu := TMPair.unpair.fst
  have ha := hw.comp hu
  have hb := nplus ha (fast_const 2)
  have hs : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨hw,fast_const 1,freshCost_fast hf hg,?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} hj => compare_fast hb
        (fixedWord_fast ha (nat_sub.comp ((hg.comp hu).pair (fast_const 1)))) hs hj) hi
  · intro i _
    exact nplus hb (nprod (fast_const 7) ha)

def flagAt (hn : 2≤n) (d i : ℕ) : BinaryMap (n*cell n (d+n)) 1 :=
  (fresh n d).comp ((BinaryMap.snd (loc n) (smallPos (by omega : 2≤d+n))).comp
    (BinaryMap.entry (cellPos hn (d+n)) (bound hn i)))

theorem flagAt_run (hn : 2≤n) (hd : 2≤d) (x : Label n d) (i : Fin n) :
    ComputesBits (flagAt hn d i.val) (pack (fun j => code (high x j))) (bit (flag x i)) := by
  rw [flagAt,bound_eq]
  have ht := ComputesBits.entry (cellPos hn (d+n)) i (fun j => code (high x j))
  have he : code (high x i) = join (code (high x i).1) (code (high x i).2) := pair_join _ _
  rw [he] at ht
  exact (fresh_run hd (high x i).2).comp ((ComputesBits.snd _ _ _).comp ht)

theorem flagAt_print (hf : Fast n') (hg : Fast d') (hi : Fast i') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => flagAt (hn q) (d' q) (i' q)) := by
  have hh := nplus hg hf
  have hu := WordPrinted.snd (loc_fast hf) (index_fast.comp hh)
    (fun q => smallPos (by have := hn q;omega : 2 ≤ d' q+n' q))
  have hv := WordPrinted.entry (i:=fun q => bound (hn q) (i' q))
    hf (cell_fast hf hh) (fun q => cellPos (hn q) _) (bound_fast hf hi hn)
  exact (fresh_print hf hg).comp (hu.comp hv)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Lookup
section

/-! # Recovering the absolute rank of each appended cell from the unpadded rows -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

def indexPass (hn : 2≤n) {m : ℕ} (P : BinaryMap m (n*bits n)) :=
  (sortedIndex hn).comp (P.pair P)

def lookupMap (hn : 2≤n) (d : ℕ) :=
  indexPass hn (indexPass hn ((rowKey hn d).comp (gridMap hn d)))

theorem lookup_count (hn : 2≤n) (d : ℕ) :
    (lookupMap hn d).count = 3*stableCost n (bits n) (bits n) := by
  let c := stableCost n (bits n) (bits n)
  change ((0+0)+(0+0)+c)+((0+0)+(0+0)+c)+c = 3*c
  omega

theorem lookup_run [NeZero n] [NeZero d] (hn : 2≤n) (x : Label n d) :
    ComputesBits (lookupMap hn d) (page x.1 (SchurTrim.records x) (SchurTrim.positions x))
      (listFin (addr x)) := by
  have ha := gridMap_run hn x.1 (SchurTrim.records x) (SchurTrim.positions x)
  have hb := (rowKey_run hn _).comp ha
  have hc := (sortedIndex_run hn (SchurTrim.rows x)).comp (hb.pair hb)
  rw [SchurTrim.insert] at hc
  have ht := (sortedIndex_run hn (addr x).symm).comp (hc.pair hc)
  rw [invert_perm,Equiv.symm_symm] at ht
  exact ht

theorem lookup_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => lookupMap (hn q) (d' q)) := by
  have hi := sortedIndex_print hf hn
  have hr := (rowKey_print hf hg hn).comp (gridMap_print hf hg hn)
  have hs := hi.comp (hr.pair hr)
  exact hi.comp (hs.pair hs)

def highMap (hn : 2≤n) (d : ℕ) :=
  arrange hn (d+n) (bits n) (rowKey hn (d+n))

theorem high_count (hn : 2≤n) (d : ℕ) :
    (highMap hn d).count = stableCost n (bits n) (cell n (d+n)) := by
  rw [highMap,arrange_count]
  exact zero_add _

theorem row_flat [NeZero n] [NeZero d] (x : Label n d) (i : Fin n) :
    (flat x i).1.1 = SchurTrim.rows x i := by
  rw [← SchurTrim.restore_record]
  by_cases hi : i.val < x.1.val
  · rw [if_pos hi]
    rfl
  · rw [if_neg hi,SchurTrim.rows,SchurTrim.records,dif_neg hi]

theorem high_run [NeZero n] [NeZero d] (hn : 2≤n) (x : Label n d) :
    ComputesBits (highMap hn d) (page x.1 (flat x) (tab x)) (page x.1 (high x) (tab x)) := by
  rw [← SchurTrim.route x]
  apply arrange_run (k:=SchurTrim.rows x) (R:=fun i => code (flat x i).1.1) _ _ _ _
    (letter_mono n) _ (rowKey_run hn (flat x))
  intro i j
  rw [row_flat]
  exact fin_numbered _ _

theorem high_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => highMap (hn q) (d' q)) :=
  arrange_print hf (nplus hg hf) (index_fast.comp hf) hn (rowKey_print hf (nplus hg hf) hn)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Flat
section

/-! # Stable partition of the old and padded cell records -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

def flagMap (hn : 2≤n) (d : ℕ) : BinaryMap (n*cell n (d+n)) (n*1) :=
  BinaryMap.tab (flagAt hn d) (freshCost n d)
    (fun _ => (Nat.zero_add _).le) (by omega)

theorem flagMap_run (hn : 2≤n) (hd : 2≤d) (x : Label n d) :
    ComputesBits (flagMap hn d) (pack (fun j => code (high x j)))
      (pack (fun i => bit (flag x i))) :=
  ComputesBits.tab _ _ (flagAt_run hn hd x)

theorem flagMap_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => flagMap (hn q) (d' q)) := by
  have hu := TMPair.unpair.fst
  have ha := nprod hf (cell_fast hf (nplus hg hf))
  exact ⟨ha,nprod hf (fast_const 1),BinaryPrinted.tab
    (D:=fun q => flagAt (hn q) (d' q)) ha (fast_const 1) (freshCost_fast hf hg) hf
    (fun _ _ => (Nat.zero_add _).le)
    (fun q => by have := hn q;omega) (flagAt_print (hf.comp hu) (hg.comp hu)
      TMPair.unpair.snd (fun q => hn _)).printed⟩

def flatMap (hn : 2≤n) (d : ℕ) :=
  arrange hn (d+n) 1 (flagMap hn d)

def truth (b : Bool) : Word 1 := ⟨b.toNat,by cases b <;> decide⟩

theorem truth_mono : StrictMono truth := by
  intro b c
  cases b <;> cases c <;> decide

theorem flat_run [NeZero n] (hn : 2≤n) (hd : 2≤d) (x : Label n d) :
    ComputesBits (flatMap hn d) (page x.1 (high x) (tab x)) (page x.1 (flat x) (tab x)) := by
  have he (i : Fin n) (j : Fin 1) :
      bit (flag x i) j = (truth (flag x i)).val.testBit j.val := by
    rw [Subsingleton.elim j 0]
    cases flag x i <;> rfl
  have hr := arrange_run (k:=flag x) (R:=fun i => bit (flag x i))
    hn x.1 (high x) (tab x) truth_mono he (flagMap_run hn hd x)
  rw [SchurTrim.restore] at hr
  exact hr

theorem flat_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => flatMap (hn q) (d' q)) :=
  arrange_print hf (nplus hg hf) (fast_const 1) hn (flagMap_print hf hg hn)

theorem flat_count (hn : 2≤n) (d : ℕ) :
    (flatMap hn d).count = freshCost n d*n + stableCost n 1 (cell n (d+n)) :=
  arrange_count hn (d+n) 1 (flagMap hn d)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Cut
section

/-! # Word selection according to a coherent active length -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

variable {A B : DataBank} {F G : ℕ → DataBank}

def cost (n w : ℕ) := 2 + (1+7*bits (n+1) + 4*w)

def cut (hn : 2≤n) (hm : bits (n+1) ≤ m) (hw : 0<w)
    (ha : Available (m+2) n w A) (hb : Available (m+2) n w B) (i : ℕ) :
    BinaryMap m w :=
  let j := (bound hn i).val
  let z := m+2+7*bits (n+1)
  let t := m+2+(1+7*bits (n+1))
  let a := A j
  let b := B j
  ⟨cost n w,concatAt 2 firstPair
    (concatAt (1+7*bits (n+1)) (compareRows (m+2) (fixedWord m i) id) (moveRows t z a b)),
    moved t,hw,
    concat_safe (firstPair_safe _)
      (concat_safe (compare_safe (fixedWord_safe _ _ _)
        ((seq_safe _).weaken (hm.trans (Nat.le_add_right ..))))
        (move_safe ((ha _ (bound hn i).isLt).weaken (Nat.le_add_right ..))
          ((hb _ (bound hn i).isLt).weaken (Nat.le_add_right ..)) (by dsimp [z,t];omega))),
    by unfold cost;rw [← Nat.add_assoc,← Nat.add_assoc];exact moved_before _ _⟩

def bank (hn : 2≤n) (hm : bits (n+1) ≤ m) (hw : 0<w)
    (ha : Available (m+2) n w A) (hb : Available (m+2) n w B) :
    BinaryMap m (n*w) :=
  BinaryMap.tab (cut hn hm hw ha hb) (cost n w) (fun _ => le_rfl) (by omega)

theorem bank_run {x : Bits m} {y : Fin n → Bits w} (k : Fin (n+1))
    (hn : 2≤n) (hm : bits (n+1) ≤ m) (hw : 0<w)
    (ha : Available (m+2) n w A) (hb : Available (m+2) n w B)
    (hk : ∀ v, AtBits v 0 x → Reads v id (code k))
    (hu : ∀ i : Fin n, i.val < k.val → ∀ v, AtBits v 0 x → FixedPair v m →
      Reads v (A i.val) (y i))
    (hv : ∀ i : Fin n, k.val ≤ i.val → ∀ v, AtBits v 0 x → FixedPair v m →
      Reads v (B i.val) (y i)) :
    ComputesBits (bank hn hm hw ha hb) x (pack y) := by
  apply ComputesBits.tab (Z:=y)
  intro i v hx hs
  obtain ⟨hz,he⟩ := concat_run hs
  obtain ⟨hc,ht⟩ := concat_run he
  have hf := firstPair_run hz
  have h := compare_result hc (fixedWord_run hf i.val _) ((reads_word (fin_numbered k)).mp (hk v hx))
    (i.isLt.le.trans_lt (LabelConversion.fits n)) (narrow_bound k)
  dsimp only [cut] at ht ⊢
  rw [bound_eq] at ht
  intro j
  rw [move_action ht j.val j.isLt,h]
  by_cases h' : i.val < k.val
  · rw [decide_eq_true h',if_pos rfl]
    exact hu i h' v hx hf j
  · rw [decide_eq_false h',if_neg (by decide)]
    exact hv i (not_lt.mp h') v hx hf j

theorem cost_fast (hf : Fast n') (hg : Fast a') : Fast (fun q => cost (n' q) (a' q)) :=
  nplus (fast_const 2) (nplus (nplus (fast_const 1) (nprod (fast_const 7)
    (digit_function_fast.comp hf))) (nprod (fast_const 4) hg))

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Cut Print
section

/-! # Uniform generation for parallel active-length decisions -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

variable {A B : DataBank} {F G : ℕ → DataBank}

theorem bank_print (hf : Fast n') (hg : Fast m') (hw : Fast a')
    (hn : ∀ q, 2≤n' q) (hm : ∀ q, bits (n' q+1) ≤ m' q) (hp : ∀ q, 0<a' q)
    (ha : ∀ q, Available (m' q+2) (n' q) (a' q) (F q))
    (hb : ∀ q, Available (m' q+2) (n' q) (a' q) (G q))
    (hs : BinaryBank (fun q : ℕ => F q.unpair.1.unpair.1))
    (ht : BinaryBank (fun q : ℕ => G q.unpair.1.unpair.1)) :
    WordPrinted (fun q => bank (hn q) (hm q) (hp q) (ha q) (hb q)) := by
  refine ⟨hg,nprod hf hw,BinaryPrinted.tab
    (D:=fun q => cut (hn q) (hm q) (hp q) (ha q) (hb q)) hg hw (cost_fast hf hw) hf
    (fun _ _ => le_rfl) (fun q => by have := hn q;omega) ?_⟩
  have hu := TMPair.unpair.fst
  have hv := hu.comp hu
  have hi := TMPair.unpair.snd.comp hu
  have hj := bound_fast (hf.comp hv) hi (fun q => hn _)
  have hz := hg.comp hv
  have hb' := nplus hz (fast_const 2)
  have ha' := nprod (fast_const 7) ((digit_function_fast.comp hf).comp hv)
  have hc := nplus (fast_const 1) ha'
  have hr := nplus hb' hc
  have hi' : TableBits (fun _ : ℕ => id) := fun {_} h => h
  refine ⟨(cost_fast hf hw).comp hu,?_,moved_fast hr⟩
  intro j h
  exact concat_fast (fast_const 2) firstPair_fast
    (fun {_} hk => concat_fast hc (compare_fast hb' (fixedWord_fast hz hi) hi')
      (move_fast hr (nplus hb' ha') (hs hj) (ht hj)) hk) h

theorem secondIndex : Fast (fun q : ℕ => q.unpair.1.unpair.1) :=
  TMPair.unpair.fst.comp TMPair.unpair.fst

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Ports
section

/-! # Row and position ports before and after alphabet resizing -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

def cellAt (n D : ℕ) := wordAt (bits (n+1)) (cell n D)
def pathAt (n D : ℕ) := wordAt (bits (n+1)+n*cell n D) (loc n)
def updated (m n D i : ℕ) :=
  joinAt (loc n) (cellAt n D i)
    (zeroHigh m (bits D) (beyond (loc n) (cellAt n D i)))

theorem pathAt_safe (hm : span n D ≤ m) : Available (m+2) n (loc n) (pathAt n D) := by
  intro i hi
  apply (wordAt_before _ n _ i hi).weaken
  rw [Nat.add_assoc]
  exact hm.trans (Nat.le_add_right ..)

theorem updated_safe (hm : span n D ≤ m) (d : ℕ) :
    Available (m+2) n (cell n d) (updated m n D) := by
  intro i hi
  have ht := wordAt_before (bits (n+1)) n (cell n D) i hi
  have hu : bits (n+1)+n*cell n D ≤ span n D := Nat.add_le_add_left (Nat.le_add_right ..) _
  have hw := split_safe (w:=loc n) (d:=bits D)
    (ht.weaken (hu.trans (hm.trans (Nat.le_add_right m 2))))
  exact join_safe hw.1 (zeroHigh_safe (by omega) hw.2 _)

variable {l : Fin (n+1)} {u : Fin n → Record n D} {p : Fin n → Fin n × Fin n}

theorem pathAt_read (hx : AtBits v 0 (page l u p)) (i : Fin n) :
    Reads v (pathAt n D i.val) (code (p i)) := by
  have ht := (at_join.mp (at_join.mp hx).2).2
  rw [Nat.zero_add] at ht
  exact packedAt ht i

theorem updated_read (hx : AtBits v 0 (page l u p)) (hz : FixedPair v m)
    (i : Fin n) (y : Fin d) (hy : (u i).2.val = y.val) :
    Reads v (updated m n D i.val) (code ((u i).1,y)) := by
  have ht := (at_join.mp (at_join.mp hx).2).1
  rw [Nat.zero_add] at ht
  have hr := packedAt ht i
  rw [pair_join]
  refine hr.parts.1.joined ((reads_word (fin_numbered y)).mpr ?_)
  have ha := (reads_word (fin_numbered (u i).2)).mp hr.parts.2
  intro j hj
  rw [← hy,zeroHigh]
  split
  · exact ha _ ‹_›
  · rename_i hh
    exact hz.1.trans (Nat.testBit_lt_two_pow ((u i).2.isLt.trans_le
      ((Nat.le_pow_clog (by decide : 1<2) D).trans
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hh))))).symm

theorem pathAt_fast (hn : Fast n') (hd : Fast d') :
    BinaryBank (fun q => pathAt (n' q) (d' q)) :=
  fun {_} hi => wordAt_fast
    (nplus (digit_function_fast.comp hn) (nprod hn (cell_fast hn hd))) (loc_fast hn) hi

theorem updated_fast (hm : Fast m') (hn : Fast n') (hd : Fast d') :
    BinaryBank (fun q => updated (m' q) (n' q) (d' q)) := by
  intro i hi j hj
  have hx : TableBits (fun q => cellAt (n' q) (d' q) (i q)) :=
    fun {_} hk => wordAt_fast (digit_function_fast.comp hn) (cell_fast hn hd) hi hk
  exact joinAt_fast (loc_fast hn) hx
    (zeroHigh_fast hm (index_fast.comp hd) (beyond_fast (loc_fast hn) hx)) hj

def zeroPort (m : ℕ) : DataBank := fun _ _ => m

theorem zeroPort_safe (m k w : ℕ) : Available (m+2) k w (zeroPort m) :=
  fun _ _ _ _ => by unfold zeroPort;omega

theorem zeroPort_fast (hm : Fast m') : BinaryBank (fun q => zeroPort (m' q)) :=
  fun {_} _ {_} _ => hm

theorem zeroPair {α β : Type} [Encoding α] [Encoding β] {x : α} {y : β}
    (hx : Reads v (zeroPort m i) (code x)) (hy : Reads v (zeroPort m i) (code y)) :
    Reads v (zeroPort m i) (code (x,y)) := by
  rw [pair_join]
  intro j
  cases j using Fin.addCases with
  | left j => exact (hx j).trans (SchurCode.join_left (code x) (code y) j).symm
  | right j => exact (hy j).trans (SchurCode.join_right (code x) (code y) j).symm

theorem zeroFin [NeZero n] (hz : FixedPair v m) (i : ℕ) :
    Reads v (zeroPort m i) (code (0:Fin n)) := by
  apply (reads_word (fin_numbered _)).mpr
  intro j _
  exact hz.1.trans (by simp)

theorem zeroLoc [NeZero n] (hz : FixedPair v m) (i : ℕ) :
    Reads v (zeroPort m i) (code ((0:Fin n),(0:Fin n))) :=
  zeroPair (zeroFin hz i) (zeroFin hz i)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Shrink
section

/-! # Zeroing inactive cells and shortening the alphabet -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

theorem keySpace (n d : ℕ) : bits (n+1) ≤ span n d := Nat.le_add_right ..

def shrinkGrid (hn : 2≤n) (d : ℕ) :=
  bank hn (keySpace n (d+n)) (cellPos hn d) (updated_safe (D:=d+n) le_rfl d)
    (zeroPort_safe _ _ _)

def shrinkPath (hn : 2≤n) (d : ℕ) :=
  bank hn (keySpace n (d+n)) (locPos hn) (pathAt_safe (D:=d+n) le_rfl)
    (zeroPort_safe _ _ _)

def shrink (hn : 2≤n) (d : ℕ) : BinaryMap (span n (d+n)) (span n d) :=
  (frontMap hn (d+n)).pair ((shrinkGrid hn d).pair (shrinkPath hn d))

variable [NeZero n] [NeZero d]

theorem shrinkGrid_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (shrinkGrid hn d) (page x.1 (flat x) (tab x))
      (pack (fun i => code (SchurTrim.records x i))) := by
  apply bank_run (y:=fun i => code (SchurTrim.records x i)) x.1
  · exact fun _ hv => reads_seq (at_join.mp hv).1
  · intro i hi v hv hz
    let y := (LabelConversion.raw (LabelConversion.tableau x.2) ⟨i.val,hi⟩).2
    have he : (flat x i).2.val = y.val := by rw [SchurTrim.read_old x i hi];rfl
    have hu : SchurTrim.records x i = ((flat x i).1,y) := by
      rw [SchurTrim.records,dif_pos hi,SchurTrim.read_old x i hi]
    rw [hu]
    exact updated_read hv hz i y he
  · intro i hi v _ hz
    rw [SchurTrim.records,dif_neg (not_lt.mpr hi)]
    exact zeroPair (zeroLoc hz _) (zeroFin hz _)

omit [NeZero d] in
theorem shrinkPath_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (shrinkPath hn d) (page x.1 (flat x) (tab x))
      (pack (fun i => code (SchurTrim.positions x i))) := by
  apply bank_run (y:=fun i => code (SchurTrim.positions x i)) x.1
  · exact fun _ hv => reads_seq (at_join.mp hv).1
  · intro i hi v hv _
    have hu : SchurTrim.positions x i = tab x i := by
      rw [SchurTrim.positions,dif_pos hi,SchurTrim.tab_old x i hi]
    rw [hu]
    exact pathAt_read hv i
  · intro i hi v _ hz
    rw [SchurTrim.positions,dif_neg (not_lt.mpr hi)]
    exact zeroLoc hz _

theorem shrink_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (shrink hn d) (page x.1 (flat x) (tab x)) (code (out x)) := by
  rw [output_page]
  exact (frontMap_run hn _ _ _).pair ((shrinkGrid_run hn x).pair (shrinkPath_run hn x))

omit [NeZero n] [NeZero d]

theorem shrink_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => shrink (hn q) (d' q)) := by
  have hs := nplus hg hf
  have hu := span_fast hf hs
  have hv := hu.comp secondIndex
  have hx := hf.comp secondIndex
  have hy := hs.comp secondIndex
  apply (frontMap_print hf hs hn).pair
  apply WordPrinted.pair
  · exact bank_print hf hu (cell_fast hf hg) hn (fun _ => keySpace _ _)
      (fun q => cellPos (hn q) _) (fun q => updated_safe (D:=d' q+n' q) le_rfl (d' q))
      (fun _ => zeroPort_safe _ _ _) (updated_fast hv hx hy) (zeroPort_fast hv)
  · exact bank_print hf hu (loc_fast hf) hn (fun _ => keySpace _ _)
      (fun q => locPos (hn q)) (fun q => pathAt_safe (D:=d' q+n' q) le_rfl)
      (fun _ => zeroPort_safe _ _ _) (pathAt_fast hx hy) (zeroPort_fast hv)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Extra
section

/-! # Tail fields from recovered first-row ranks and fresh symbols -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

abbrev extra (n d : ℕ) := span n d + n*bits n

def expanded [NeZero n] [NeZero d] (x : Label n d) : Bits (extra n d) :=
  join (page x.1 (SchurTrim.records x) (SchurTrim.positions x)) (listFin (addr x))

theorem extra_fast (hf : Fast n') (hg : Fast d') : Fast (fun q => extra (n' q) (d' q)) :=
  nplus (span_fast hf hg) (nprod hf (index_fast.comp hf))

theorem extra_le (n d : ℕ) : span n d ≤ extra n d := Nat.le_add_right ..

def extraLoc (n d i : ℕ) :=
  joinAt (bits n) (zeroPort (extra n d) i) (wordAt (span n d) (bits n) i)

def extraCell (n d i : ℕ) :=
  joinAt (loc n) (extraLoc n d i) (fixedWord (extra n d) (d+i))

theorem extraLoc_safe (n d : ℕ) :
    Available (extra n d+2) n (loc n) (extraLoc n d) :=
  fun i hi => join_safe (zeroPort_safe _ _ _ _ hi)
    ((wordAt_before _ _ _ _ hi).weaken (Nat.le_add_right ..))

theorem extraCell_safe (n d : ℕ) :
    Available (extra n d+2) n (cell n (d+n)) (extraCell n d) :=
  fun i hi => join_safe (extraLoc_safe n d i hi) (fixedWord_safe _ _ _)

theorem extraLoc_read [NeZero n] [NeZero d] (x : Label n d)
    (hv : AtBits v 0 (expanded x)) (hz : FixedPair v (extra n d)) (i : Fin n) :
    Reads v (extraLoc n d i.val) (code ((0:Fin n), addr x i)) := by
  have ht := (at_join.mp hv).2
  rw [Nat.zero_add] at ht
  rw [pair_join]
  exact (zeroFin hz _).joined (packedAt (u:=fun i => code (addr x i)) ht i)

theorem extraCell_read [NeZero n] [NeZero d] (x : Label n d)
    (hv : AtBits v 0 (expanded x)) (hz : FixedPair v (extra n d)) (i : Fin n) :
    Reads v (extraCell n d i.val) (code (((0:Fin n), addr x i),Fin.natAdd d i)) := by
  rw [pair_join]
  exact (extraLoc_read x hv hz i).joined
    ((reads_word (fin_numbered _)).mpr (fixedWord_run hz _ _))

theorem extraLoc_fast (hf : Fast n') (hg : Fast d') :
    BinaryBank (fun q => extraLoc (n' q) (d' q)) :=
  fun {_} hi {_} hj => joinAt_fast (index_fast.comp hf) (zeroPort_fast (extra_fast hf hg) hi)
    (wordAt_fast (span_fast hf hg) (index_fast.comp hf) hi) hj

theorem extraCell_fast (hf : Fast n') (hg : Fast d') :
    BinaryBank (fun q => extraCell (n' q) (d' q)) :=
  fun {_} hi {_} hj => joinAt_fast (loc_fast hf) (extraLoc_fast hf hg hi)
    (fixedWord_fast (extra_fast hf hg) (nplus hg hi)) hj

def withAddress (hn : 2≤n) (d : ℕ) : BinaryMap (span n d) (extra n d) :=
  (BinaryMap.wiring (spanPos hn d) id (seq_safe _)).pair (lookupMap hn d)

theorem withAddress_run [NeZero n] [NeZero d] (hn : 2≤n) (x : Label n d) :
    ComputesBits (withAddress hn d) (code (out x)) (expanded x) := by
  rw [output_page]
  exact (ComputesBits.wiring _ _ (fun _ => rfl)).pair (lookup_run hn x)

theorem withAddress_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => withAddress (hn q) (d' q)) := by
  have hs := span_fast hf hg
  have hi : WordPrinted (fun q => BinaryMap.wiring (spanPos (hn q) (d' q)) id (seq_safe _)) :=
    ⟨hs,hs,fast_const 0,firstPair_fast,fun {_} hi => hi⟩
  exact hi.pair (lookup_print hf hg hn)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Grow
section

/-! # Restoring tail cells in the extended alphabet before sorting by row -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

def growGrid (hn : 2≤n) (d : ℕ) :=
  bank hn ((keySpace n d).trans (extra_le n d)) (cellPos hn (d+n))
    (updated_safe (extra_le n d) (d+n)) (extraCell_safe n d)

def growPath (hn : 2≤n) (d : ℕ) :=
  bank hn ((keySpace n d).trans (extra_le n d)) (locPos hn)
    (pathAt_safe (extra_le n d)) (extraLoc_safe n d)

def grow (hn : 2≤n) (d : ℕ) : BinaryMap (extra n d) (span n (d+n)) :=
  ((frontMap hn d).comp (BinaryMap.fst (spanPos hn d) (n*bits n))).pair
    ((growGrid hn d).pair (growPath hn d))

variable [NeZero n] [NeZero d]

theorem growGrid_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (growGrid hn d) (expanded x) (pack (fun i => code (flat x i))) := by
  apply bank_run (y:=fun i => code (flat x i)) x.1
  · exact fun _ hv => reads_seq (at_join.mp (at_join.mp hv).1).1
  · intro i hi v hv hz
    rw [← SchurTrim.restore_record x i,if_pos hi]
    exact updated_read (at_join.mp hv).1 hz i _ rfl
  · intro i hi v hv hz
    rw [SchurTrim.read_new x i hi]
    exact extraCell_read x hv hz i

theorem growPath_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (growPath hn d) (expanded x) (pack (fun i => code (tab x i))) := by
  apply bank_run (y:=fun i => code (tab x i)) x.1
  · exact fun _ hv => reads_seq (at_join.mp (at_join.mp hv).1).1
  · intro i hi v hv _
    rw [← SchurTrim.restore_position x i,if_pos hi]
    exact pathAt_read (at_join.mp hv).1 i
  · intro i hi v hv hz
    rw [SchurTrim.tab_new x i hi]
    exact extraLoc_read x hv hz i

theorem grow_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (grow hn d) (expanded x) (page x.1 (flat x) (tab x)) := by
  have ht := frontMap_run hn x.1 (SchurTrim.records x) (SchurTrim.positions x)
  exact (ht.comp (ComputesBits.fst (spanPos hn d) _ (listFin (addr x)))).pair
    ((growGrid_run hn x).pair (growPath_run hn x))

omit [NeZero n] [NeZero d]

theorem grow_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => grow (hn q) (d' q)) := by
  have ht := span_fast hf hg
  have hu := extra_fast hf hg
  have hv := hu.comp secondIndex
  have hx := hf.comp secondIndex
  have hy := hg.comp secondIndex
  have hr := WordPrinted.fst ht (nprod hf (index_fast.comp hf))
    (fun q => spanPos (hn q) (d' q))
  apply ((frontMap_print hf hg hn).comp hr).pair
  apply WordPrinted.pair
  · exact bank_print hf hu (cell_fast hf (nplus hg hf)) hn
      (fun q => (keySpace (n' q) (d' q)).trans (extra_le _ _))
      (fun q => cellPos (hn q) _)
      (fun q => updated_safe (extra_le (n' q) (d' q)) (d' q+n' q))
      (fun q => extraCell_safe (n' q) (d' q)) (updated_fast hv hx hy) (extraCell_fast hx hy)
  · exact bank_print hf hu (loc_fast hf) hn
      (fun q => (keySpace (n' q) (d' q)).trans (extra_le _ _))
      (fun q => locPos (hn q)) (fun q => pathAt_safe (extra_le (n' q) (d' q)))
      (fun q => extraLoc_safe (n' q) (d' q)) (pathAt_fast hx hy) (extraLoc_fast hx hy)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Maps
section

/-! # The coherent register change between extended and variable Schur labels -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack

end VariableBack

def pvLabelTrim (hn : 2≤n) (_hd : 2≤d) :
    BinaryMap (VariableBack.span n (d+n)) (VariableBack.span n d) :=
  (VariableBack.shrink hn d).comp (VariableBack.flatMap hn d)

def pvLabelGrow (hn : 2≤n) (_hd : 2≤d) :
    BinaryMap (VariableBack.span n d) (VariableBack.span n (d+n)) :=
  (VariableBack.highMap hn d).comp ((VariableBack.grow hn d).comp
    (VariableBack.withAddress hn d))

theorem pvLabelTrim_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1))
    (l : SchurLabel k.val d) :
    ComputesBits (pvLabelTrim hn hd)
      (join (code k) (SchurCode.output (SchurPadLabel.extend (Nat.le_of_lt_succ k.isLt) l)))
      (code (SchurTrim.out (n:=n) ⟨k,l⟩)) := by
  let x : Label n d := ⟨k,l⟩
  have ht := (VariableBack.shrink_run hn x).comp (VariableBack.flat_run hn hd x)
  rw [← VariableBack.padded_page,SchurTrim.padded_code] at ht
  exact ht

theorem pvLabelGrow_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1))
    (l : SchurLabel k.val d) :
    ComputesBits (pvLabelGrow hn hd)
      (code (SchurTrim.out (n:=n) ⟨k,l⟩))
      (join (code k) (SchurCode.output (SchurPadLabel.extend (Nat.le_of_lt_succ k.isLt) l))) := by
  let x : Label n d := ⟨k,l⟩
  have ht := (VariableBack.high_run hn x).comp
    ((VariableBack.grow_run hn x).comp (VariableBack.withAddress_run hn x))
  rw [← VariableBack.padded_page,SchurTrim.padded_code] at ht
  exact ht

theorem pvLabelTrim_print (hf : Fast n') (hg : Fast d')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => pvLabelTrim (hn q) (hd q)) :=
  ((VariableBack.shrink_print hf hg hn).comp (VariableBack.flat_print hf hg hn)).printed

theorem pvLabelGrow_print (hf : Fast n') (hg : Fast d')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => pvLabelGrow (hn q) (hd q)) :=
  ((VariableBack.high_print hf hg hn).comp ((VariableBack.grow_print hf hg hn).comp
    (VariableBack.withAddress_print hf hg hn))).printed

namespace VariableBack

theorem shrink_count (hn : 2≤n) (d : ℕ) :
    (shrink hn d).count = cost n (cell n d)*n + cost n (loc n)*n :=
  zero_add _

theorem grow_count (hn : 2≤n) (d : ℕ) :
    (grow hn d).count = cost n (cell n (d+n))*n + cost n (loc n)*n :=
  zero_add _

theorem withAddress_count (hn : 2≤n) (d : ℕ) :
    (withAddress hn d).count = 3*stableCost n (bits n) (bits n) :=
  (zero_add _).trans (lookup_count hn d)

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back
section

/-! # Near-linear cost of removing and restoring capacity padding -/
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

open SmallValid (bits)
open LabelConversion (Packed Record)
open SchurTrim (Label Layout high tab flat addr flag out records positions rows padded)
open Tableaux (SchurLabel Perm)
open RoutingRecord (Word)
variable {n m d D h t w r k a b z i j : ℕ} {x : Label n d} {σ : Perm n}
variable {v : ℕ → Bool} {X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {n' d' a' b' m' i' h' f g : ℕ → ℕ}

namespace VariableBack
theorem gate_bits (n : ℕ) : GateBounds.bits n = bits n := rfl

theorem cost_le (hc : w ≤ 2 * SchurTrim.size n d) :
    cost n w * n ≤ 100*SchurTrim.factor n d := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left n (show cost n w ≤ 100*SchurTrim.size n d by
    unfold cost
    simp only [SchurTrim.size,gate_bits] at hc ⊢
    omega)).trans (SchurTrim.local_le n d)

theorem fresh_le (n d : ℕ) : freshCost n d*n ≤ 100*SchurTrim.factor n d := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left n (show freshCost n d ≤ 100*SchurTrim.size n d by
    simp only [freshCost,SchurTrim.size,gate_bits]
    omega)).trans (SchurTrim.local_le n d)

theorem routing_le (hn : 2≤n) (hu : a+b+bits (n+1)+1 ≤ 4*SchurTrim.size n d) :
    stableCost n a b ≤ 100*SchurTrim.factor n d := by
  have hw : bits (n+1) ≤ bits n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have : n ≤ 2^bits n := Nat.le_pow_clog (by decide) _
    omega
  refine (stableCost_bound hn a b).trans ?_
  refine (Nat.mul_le_mul_left 25 (Nat.mul_le_mul (Nat.mul_le_mul_left n hu)
    (Nat.pow_le_pow_left hw 2))).trans_eq ?_
  simp only [SchurTrim.factor,gate_bits]
  ring

theorem trim_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelTrim hn hd).count ≤ 400*SchurTrim.factor n d := by
  have hc := cost_le (show cell n d ≤ 2*SchurTrim.size n d by
    simp only [cell,loc,SchurTrim.size,gate_bits];omega)
  have hl := cost_le (show loc n ≤ 2*SchurTrim.size n d by
    simp only [loc,SchurTrim.size,gate_bits];omega)
  have hf := fresh_le n d
  have hs := routing_le (a:=1) (b:=cell n (d+n)) (d:=d) hn
    (by simp only [cell,loc,SchurTrim.size,gate_bits];omega)
  change (flatMap hn d).count + (shrink hn d).count ≤ _
  rw [flat_count,shrink_count]
  omega

theorem grow_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelGrow hn hd).count ≤ 600*SchurTrim.factor n d := by
  have hc := cost_le (show cell n (d+n) ≤ 2*SchurTrim.size n d by
    simp only [cell,loc,SchurTrim.size,gate_bits];omega)
  have hl := cost_le (show loc n ≤ 2*SchurTrim.size n d by
    simp only [loc,SchurTrim.size,gate_bits];omega)
  have hi := routing_le (a:=bits n) (b:=bits n) (d:=d) hn
    (by simp only [SchurTrim.size,gate_bits];omega)
  have hs := routing_le (a:=bits n) (b:=cell n (d+n)) (d:=d) hn
    (by simp only [cell,loc,SchurTrim.size,gate_bits];omega)
  change (withAddress hn d).count + (grow hn d).count + (highMap hn d).count ≤ _
  rw [withAddress_count,grow_count,high_count]
  omega

theorem span_bound (hn : 2≤n) (hu : bits D ≤ SchurTrim.size n d) :
    span n D ≤ 6*SchurTrim.factor n d := by
  have hz : bits (n+1) ≤ SchurTrim.size n d := by simp only [SchurTrim.size,gate_bits];omega
  have hk : bits (n+1) ≤ n*SchurTrim.size n d :=
    hz.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hc : cell n D + loc n ≤ 5*SchurTrim.size n d := by
    unfold cell loc
    simp only [SchurTrim.size,gate_bits] at hu ⊢
    omega
  unfold span paper
  rw [← Nat.left_distrib]
  exact (Nat.add_le_add hk (Nat.mul_le_mul_left n hc)).trans
    ((show n*SchurTrim.size n d+n*(5*SchurTrim.size n d) = 6*(n*SchurTrim.size n d) by ring).trans_le
      (Nat.mul_le_mul_left _ (SchurTrim.linear_le n d)))

end VariableBack

theorem pvLabelTrim_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelTrim hn hd).count ≤ 400*SchurTrim.factor n d :=
  VariableBack.trim_bound hn hd

theorem pvLabelGrow_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelGrow hn hd).count ≤ 600*SchurTrim.factor n d :=
  VariableBack.grow_bound hn hd

theorem pvLabelSpan_bound (hn : 2≤n) (d : ℕ) :
    VariableBack.span n d ≤ 6*SchurTrim.factor n d ∧
    VariableBack.span n (d+n) ≤ 6*SchurTrim.factor n d :=
  ⟨VariableBack.span_bound hn (by simp only [SchurTrim.size,VariableBack.gate_bits];omega),
   VariableBack.span_bound hn (by simp only [SchurTrim.size,VariableBack.gate_bits];omega)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Clean
section

/-! # Reversible trimming of the controlled extended Schur labels -/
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

abbrev pvDestSpan (n d : ℕ) := width (SchurTrim.Layout n d)
def pvCleanWidth (n d : ℕ) := 1100*SchurTrim.factor n d

theorem pvCleanFits (hn : 2≤n) (hd : 2≤d) :
    bridgeRoom (pvLabelTrim hn hd) (pvLabelGrow hn hd) ≤ pvCleanWidth n d := by
  obtain ⟨ha,hb⟩ := pvLabelSpan_bound hn d
  have ht := pvLabelTrim_bound hn hd
  have hg := pvLabelGrow_bound hn hd
  have hp : 0<SchurTrim.factor n d :=
    (Nat.mul_pos (by omega : 0<n) (by unfold SchurTrim.size;omega : 0<SchurTrim.size n d)).trans_le
      (SchurTrim.linear_le n d)
  unfold bridgeRoom pvCleanWidth
  omega

theorem pvCleanIn (hn : 2≤n) (d : ℕ) : pvPlainSpan n d ≤ pvCleanWidth n d :=
  (pvLabelSpan_bound hn d).2.trans (Nat.mul_le_mul_right _ (by decide : 6≤1100))

theorem pvCleanOut (hn : 2≤n) (d : ℕ) : pvDestSpan n d ≤ pvCleanWidth n d :=
  (pvLabelSpan_bound hn d).1.trans (Nat.mul_le_mul_right _ (by decide : 6≤1100))

def pvClean (hn : 2≤n) (hd : 2≤d) : Circuit (pvCleanWidth n d) :=
  widen (pvCleanFits hn hd) (codec (pvLabelTrim hn hd) (pvLabelGrow hn hd))

theorem pvClean_exact [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (x : Label n d) :
    run (pvClean hn hd) (ReachPad (pvCleanIn hn d)
      (ket (join (reg x) ((SchurCode.code n (d+n)).output (padded x))))) =
    ReachPad (pvCleanOut hn d) (ket (code (SchurTrim.out x))) :=
  widen_action (pvCleanFits hn hd) _ _ _ _
    (codec_run (pvLabelTrim_run hn hd x.1 x.2) (pvLabelGrow_run hn hd x.1 x.2))

theorem pvClean_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (a : VariableInput n d) :
    run (pvClean hn hd) (ReachPad (pvCleanIn hn d) (plain a)) =
      ReachPad (pvCleanOut hn d) (SchurPadBack.dst a) := by
  rw [plain,Fintype.sum_sigma,SchurPadBack.dst]
  simp only [map_sum,map_smul,pvClean_exact hn hd]
  rfl

theorem pvClean_bound (hn : 2≤n) (hd : 2≤d) :
    pvCleanWidth n d+(pvClean hn hd).length ≤ 14000*SchurTrim.factor n d := by
  obtain ⟨ha,hb⟩ := pvLabelSpan_bound hn d
  have ht := pvLabelTrim_bound hn hd
  have hg := pvLabelGrow_bound hn hd
  have he := codec_fee (pvLabelTrim hn hd) (pvLabelGrow hn hd)
  rw [pvClean,widen_length]
  unfold pvCleanWidth
  omega

theorem pvCleanWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => pvCleanWidth (f q) (g q)) := by
  have hw := (small_index.comp hn).binary
  have hs : Fast (fun q => SchurTrim.size (f q) (g q)) :=
    nplus (nplus (nplus (nplus (pvDigits_fast hn) hw) (small_index.comp hd).binary)
      (small_index.comp (nplus hd hn)).binary) (fast_const 1)
  exact nprod (fast_const 1100) (nprod (nprod hn hs)
    (power_fast (nplus hw (fast_const 1)) 2))

theorem pvClean_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvCleanWidth (f q) (g q)) (fun q => pvClean (hn q) (hd q)) :=
  widen_uniform
    (codec_print (VariableBack.span_fast hf (nplus hg hf)) (VariableBack.span_fast hf hg)
      (pvLabelTrim_print hf hg hn hd) (pvLabelGrow_print hf hg hn hd))
    (pvCleanWidth_fast hf hg) (fun q => pvCleanFits (hn q) (hd q))

theorem pvCore_generate {c : ∀ q, Circuit (W (f q)+h q)}
    (hn : Fast f) (hd : Fast g) (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCoreWidth (f q) (g q) (h q))
      (fun q => pvCore (g q) (c q)) :=
  pvTie_print (pvMiddle_print hn hd hc) (pvRoute_print hn hd)

theorem pvJoint_generate {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hn : Fast f) (hd : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvJointWidth (f q) (g q) (h q) (l q))
      (fun q => pvJoint (g q) (c q) (D q)) :=
  pvTie_print (pvCore_generate hn hd hc) (pvDecode_print hn hD)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle End
section

/-! # Complete passage from coherent Fourier images to trimmed Schur labels -/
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

abbrev pvEndWidth (n d b N : ℕ) := pvJointWidth n d b N+pvCleanWidth n d

theorem pvEndIn (n d b N : ℕ) : pvSpan n d ≤ pvEndWidth n d b N :=
  (pvJointIn _ _ _ _).trans (Nat.le_add_right ..)

theorem pvEndOut (hn : 2≤n) (d b N : ℕ) : pvDestSpan n d ≤ pvEndWidth n d b N :=
  (pvCleanOut hn d).trans (Nat.le_add_left ..)

def pvEnd (hn : 2≤n) (hd : 2≤d) (c : Circuit (W n+b)) (C : Circuit N) :
    Circuit (pvEndWidth n d b N) :=
  pvTie (pvJoint d c C) (pvClean hn hd)

theorem pvEnd_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvEnd hn hd c C) (ReachPad (pvEndIn n d b N) (pvImages a)) -
      ReachPad (pvEndOut hn d b N) (SchurPadBack.dst a)‖ ≤ δ+η := by
  have he : ‖run (pvClean hn hd) (ReachPad (pvCleanIn hn d) (plain a)) -
      ReachPad (pvCleanOut hn d) (SchurPadBack.dst a)‖ ≤ 0 := by
    rw [pvClean_run hn hd,sub_self,norm_zero]
  exact (pvJoined_error (Nat.le_add_right ..) (Nat.le_add_left ..) _ _ _ _ _ _
    (pvJoint_run hc hδ hu hv hf hC hη a) he).trans_eq (add_zero _)

theorem pvEnd_reverse [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (dagger (pvEnd hn hd c C)) (ReachPad (pvEndOut hn d b N) (SchurPadBack.dst a)) -
      ReachPad (pvEndIn n d b N) (pvImages a)‖ ≤ δ+η := by
  rw [run_dagger,← (run (pvEnd hn hd c C)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact pvEnd_run hn hd hc hδ hu hv hf hC hη a

theorem pvEndWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) (hw : Fast l) :
    Fast (fun q => pvEndWidth (f q) (g q) (h q) (l q)) :=
  nplus (pvJointWidth_fast hn hd hb hw) (pvCleanWidth_fast hn hd)

theorem pvEnd_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvEndWidth (f q) (g q) (h q) (l q))
      (fun q => pvEnd (hn q) (hd q) (c q) (D q)) :=
  pvTie_print (pvJoint_generate hf hg hc hD) (pvClean_print hf hg hn hd)

theorem pvEnd_reverse_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvEndWidth (f q) (g q) (h q) (l q))
      (fun q => dagger (pvEnd (hn q) (hd q) (c q) (D q))) :=
  TMAdjoint.uniform_dagger (pvEnd_print hf hg hn hd hc hD)

theorem pvEnd_bound (hn : 2≤n) (hd : 2≤d) (c : Circuit (W n+b)) (C : Circuit N) :
    pvEndWidth n d b N+(pvEnd hn hd c C).length ≤
      b+c.length + N+C.length + 17000*SchurTrim.factor n d := by
  have ha := pvJoint_bound (by omega : 0<n) d c C
  have hb := pvClean_bound hn hd
  have ht : n*(digits n+bits (d+n)+1) ≤ SchurTrim.factor n d :=
    (Nat.mul_le_mul_left n (show digits n+bits (d+n)+1 ≤ SchurTrim.size n d by
      unfold SchurTrim.size GateBounds.bits digits bits; omega)).trans (SchurTrim.linear_le n d)
  have hw : W n ≤ 5*SchurTrim.factor n d := by
    change (n*4+1)*digits n ≤ _
    nlinarith only [ht,Nat.le_mul_of_pos_left (digits n) (by omega : 0<n),
      Nat.zero_le (n*bits (d+n)),Nat.zero_le n]
  rw [pvEnd,pvTie_length]
  change pvJointWidth n d b N+pvCleanWidth n d+_ ≤ _
  rw [Nat.mul_assoc] at ha
  omega

theorem pvEnd_cost (hn : 2≤n) (hd : 2≤d) (c : Circuit (W n+b)) (C : Circuit N) :
    pvEndWidth n d b N+(pvEnd hn hd c C).length ≤
      b+c.length + N+C.length + 136000*n*bits d*(bits n+1)^3 := by
  refine (pvEnd_bound hn hd c C).trans (Nat.add_le_add_left ?_ _)
  refine (Nat.mul_le_mul_left 17000 (Nat.mul_le_mul_right ((bits n+1)^2)
    (Nat.mul_le_mul_left n (SchurTrim.size_le n d hd)))).trans_eq ?_
  unfold bits GateBounds.bits
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Whole
section

/-! # Algorithm 4.1 on all length sectors and their coherent superpositions -/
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

abbrev pvWholeWidth (n d q b N : ℕ) := pvFrontWidth n d q + pvEndWidth n d b N

theorem pvWholeIn (n d q b N : ℕ) : pvSourceSpan n d ≤ pvWholeWidth n d q b N :=
  (pvFrontIn n d q).trans (Nat.le_add_right ..)

theorem pvWholeOut (hn : 2≤n) (d q b N : ℕ) : pvDestSpan n d ≤ pvWholeWidth n d q b N :=
  (pvEndOut hn d b N).trans (Nat.le_add_left ..)

def pvWhole (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    Circuit (pvWholeWidth n d q b N) :=
  pvTie (pvFront hn hd q) (pvEnd hn hd c C)

theorem pvTie_error {x : Space i} {y : Space j} {u : Space k}
    {A : Circuit m} {B : Circuit t}
    {hx : i≤m} {hy : j≤m} {hy' : j≤t} {hu : k≤t}
    (hx' : i≤m+t) (hu' : k≤m+t)
    (he : ‖run A (ReachPad hx x) - ReachPad hy y‖ ≤ δ)
    (hf : ‖run B (ReachPad hy' y) - ReachPad hu u‖ ≤ η) :
    ‖run (pvTie A B) (ReachPad hx' x) - ReachPad hu' u‖ ≤ δ+η :=
  pvJoined_error (Nat.le_add_right ..) (Nat.le_add_left ..) hx hy hy' hu hx' hu' he hf

attribute [local irreducible] pvFront pvEnd pvTie

set_option maxHeartbeats 280000 in
theorem pvWhole_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvWhole hn hd q c C) (ReachPad (pvWholeIn n d q b N) (pvSource hd a)) -
      ReachPad (pvWholeOut hn d q b N) (SchurPadBack.dst a)‖ ≤ 1/(q:ℝ)+(δ+η) := by
  have hp := pvFront_run hn hd hq a
  have hg := pvEnd_run hn hd hc hδ hu hv hf hC hη a
  have hz := pvTie_error (i:=pvSourceSpan n d) (j:=pvSpan n d) (k:=pvDestSpan n d)
    (m:=pvFrontWidth n d q) (t:=pvEndWidth n d b N)
    (x:=pvSource hd a) (y:=pvImages a) (u:=SchurPadBack.dst a)
    (hx:=pvFrontIn n d q) (hy:=pvFrontOut n d q) (hy':=pvEndIn n d b N) (hu:=pvEndOut hn d b N)
    (δ:=1/(q:ℝ)) (η:=δ+η) (A:=pvFront hn hd q) (B:=pvEnd hn hd c C)
    (pvWholeIn n d q b N) (pvWholeOut hn d q b N)
    hp hg
  exact hz

theorem pvWhole_reverse [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (dagger (pvWhole hn hd q c C))
        (ReachPad (pvWholeOut hn d q b N) (SchurPadBack.dst a)) -
      ReachPad (pvWholeIn n d q b N) (pvSource hd a)‖ ≤ 1/(q:ℝ)+(δ+η) := by
  rw [run_dagger,← (run (pvWhole hn hd q c C)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact pvWhole_run hn hd hq hc hδ hu hv hf hC hη a

theorem pvWholeWidth_fast (hn : Fast f) (hd : Fast g) (hq : Fast u) (hb : Fast h) (hw : Fast l) :
    Fast (fun q => pvWholeWidth (f q) (g q) (u q) (h q) (l q)) :=
  nplus (pvFrontWidth_fast hn hd hq) (pvEndWidth_fast hn hd hb hw)

theorem pvWhole_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvWholeWidth (f q) (g q) (u q) (h q) (l q))
      (fun q => pvWhole (hn q) (hd q) (u q) (c q) (D q)) :=
  pvTie_print (pvFront_print hf hg hu hn hd) (pvEnd_print hf hg hn hd hc hD)

theorem pvWhole_reverse_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvWholeWidth (f q) (g q) (u q) (h q) (l q))
      (fun q => dagger (pvWhole (hn q) (hd q) (u q) (c q) (D q))) :=
  TMAdjoint.uniform_dagger (pvWhole_print hf hg hu hn hd hc hD)

end FourierSchur.SmallUniform

end
end

-- Main Short Basis
section

/-! Signed permutation and signed transpose as exact coherent operations. -/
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

open GateBounds (Images Pairs load)
open NandCompiler (ket clean_ket)
open SignPostSwap (flip flipPerm)
open SignPostKeys (keys order strict)

abbrev F (n : ℕ) := FourierCode.code n
abbrev cap (n : ℕ) (s : Mode) := kickRoom (phaseMap n s)
def pulse (n : ℕ) (s : Mode) : Circuit (cap n s) := kick (phaseMap n s)
theorem pulse_fit (n : ℕ) (s : Mode) : (F n).wires ≤ cap n s := Nat.le_add_right _ _

theorem pulse_run {s : Mode} {x : Bits (D n)} {b : Bool}
    (h : ComputesBits (phaseMap n s) x (fun _ => b)) :
    run (pulse n s) (ReachPad (pulse_fit n s) (ket x)) =
      (if b then (-1:ℂ) else 1) • ReachPad (pulse_fit n s) (ket x) := by
  change run (kick _) (ReachPad (Nat.le_add_right (D n) (2+((phaseMap n s).count+3))) (ket x)) =
    _ • ReachPad (Nat.le_add_right (D n) (2+((phaseMap n s).count+3))) (ket x)
  rw [ReachPad_add,clean_ket,kick_run h]
  cases b <;> simp [boolPhase]

theorem image_pulse (x : Images n) :
    run (pulse n none) (ReachPad (pulse_fit n none) (ket ((F n).input x))) =
      (sign x.2 : ℂ) • ReachPad (pulse_fit n none) (ket ((F n).input x)) := by
  have h : StrictMono (fun i => (SignSort.slot x ((SignSort.padded x).symm i)).toNat) := by
    intro i j hij
    simp only [SignSort.slot_val,Equiv.apply_symm_apply]
    exact hij
  have e := pulse_run (calculates (x:=(F n).input x)
    (fun _ hx => input_keys x hx) (SignSort.padded x).symm h)
  erw [SignSort.phase_value] at e
  exact e

theorem tableau_pulse (b : Bool) (x : Pairs n) :
    run (pulse n (some b)) (ReachPad (pulse_fit n (some b)) (ket ((F n).output x))) =
      (sigma (SignPostKeys.chosen x b) : ℂ) • ReachPad (pulse_fit n (some b)) (ket ((F n).output x)) := by
  have hx : x.1.val ≤ n := Nat.le_of_lt_succ x.1.isLt
  have h := strict b x (SignSort.extend hx (order x b))
    (SignSort.extend_live _ _) (SignSort.extend_other _ _)
  have e := pulse_run (calculates (x:=(F n).output x) (fun _ hy => output_keys x b hy) _ h)
  erw [SignPost.parity] at e
  exact e

def backWidth (n : ℕ) := flipRoom n + cap n (some true) + cap n (some false)
def backEnd (n : ℕ) : Circuit (backWidth n) :=
  pvTie (pvTie (transposeCircuit n) (pulse n (some true))) (pulse n (some false))
theorem back_fit (n : ℕ) : (F n).wires ≤ backWidth n :=
  (pulse_fit n (some false)).trans (Nat.le_add_left _ _)

theorem tie_action {x y z : Space n} {A : Circuit m} {C : Circuit k}
    {hm : n≤m} {hk : n≤k} (h : n≤m+k)
    (ha : run A (ReachPad hm x) = ReachPad hm y)
    (hc : run C (ReachPad hk y) = ReachPad hk z) :
    run (pvTie A C) (ReachPad h x) = ReachPad h z := by
  rw [pvTie,run_append,widen_action (Nat.le_add_right m k) hm hm h h ha,
      widen_action (Nat.le_add_left k m) hk hk h h hc]

theorem back_basis (x : Pairs n) :
    run (backEnd n) (ReachPad (back_fit n) (ket ((F n).output x))) =
      SignPost.coeff (flip x) • ReachPad (back_fit n) (ket ((F n).output (flip x))) := by
  rw [← map_smul]
  have ht := tableau_pulse true (flip x)
  rw [← map_smul] at ht
  have hd := tableau_pulse false (flip x)
  let h₁ : (F n).wires ≤ flipRoom n+cap n (some true) :=
    (flip_fit n).trans (Nat.le_add_right _ _)
  have he := tie_action h₁ (flip_run x) ht
  refine tie_action (hk:=pulse_fit n (some false)) (back_fit n) he ?_
  rw [map_smul,map_smul,hd,smul_smul,map_smul,SignPost.coeff,Complex.ofReal_mul,mul_comm]
  rfl

theorem back_load (y : Pairs n → ℂ) :
    run (backEnd n) (ReachPad (back_fit n) (load (F n).output y)) =
      ReachPad (back_fit n) (load (F n).output (SignReduction.post y)) := by
  rw [SignPost.load_eq,SignPost.load_eq,map_sum,map_sum,map_sum,
    ← Equiv.sum_comp (flipPerm n) (fun i =>
      ReachPad (back_fit n) (SignReduction.post y i • ket ((F n).output i)))]
  apply Finset.sum_congr rfl
  intro p _
  rw [show flipPerm n p = flip p by rfl,SignPost.post_at,map_smul,map_smul,
    back_basis,smul_smul,mul_comm,map_smul]

theorem front_load (x : Images n → ℂ) :
    run (pulse n none) (ReachPad (pulse_fit n none) (load (F n).input x)) =
      ReachPad (pulse_fit n none) (load (F n).input (SignReduction.pre x)) := by
  rw [SignPost.load_eq,SignPost.load_eq,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul,image_pulse,smul_smul,SignReduction.pre,mul_comm]

end FourierSchur.MainShort

end
end

-- Main Short Price
section

/-! The physical circuits fit in the existing transposition allowance. -/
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

open SmallValid (bits)

theorem phase_size (hn : 2 ≤ n) (s : Mode) :
    size n s ≤ 1000 * n * (B n + 1)^3 := by
  let L := B n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hL' : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have hk : keyLen n s ≤ 2*B n := by cases s <;> simp [keyLen] <;> omega
  have hb : bits n ≤ L :=
    le_trans (Nat.clog_mono_right 2 (Nat.le_succ n)) (Nat.le_succ _)
  have hp : pickFee n s*n ≤ 16*n*L^3 := by
    have h : pickFee n s ≤ 16*L := by unfold pickFee L; omega
    calc
      _ ≤ 16*L*n := Nat.mul_le_mul_right _ h
      _ = 16*n*L := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hL'
  have hs : sortFee n s ≤ 100*n*L^3 := by
    refine (sort_limit hn (keyLen n s+1)).trans ?_
    have h : 2*(1+11*(keyLen n s+1)) ≤ 100*L := by unfold L; omega
    calc
      _ ≤ n*(100*L*L^2) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul h (Nat.pow_le_pow_left hb _))
      _ = _ := by ring
  have ht : taps n ≤ 2*n*L^3 := by
    have h : lanes n ≤ 2*n := (Primitives.width_clog_lt n hn).le
    have h' : bits n * bits n ≤ L^3 := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right hL (by decide))
    exact Nat.mul_le_mul h h'
  have h := Nat.mul_le_mul hn (show 1 ≤ L^3 by omega)
  unfold size
  change _ ≤ 1000*n*L^3
  rw [Nat.mul_assoc] at hp hs ht ⊢
  omega

theorem pulse_size (hn : 2 ≤ n) (s : Mode) :
    (pulse n s).length ≤ 25000*n*(B n+1)^3 := by
  have h : (pulse n s).length ≤ 24*size n s+5 := kick_cost (phaseMap n s)
  have hp := phase_size hn s
  have h' := Nat.mul_le_mul hn (show 1 ≤ (B n+1)^3 by exact Nat.succ_le_of_lt (by positivity))
  rw [Nat.mul_assoc] at hp ⊢
  omega

theorem flip_size (n : ℕ) :
    (transposeCircuit n).length ≤ 20*(n+1)*(B n+1)^3 := by
  have h := codec_fee (swapMap n) (swapMap n)
  change (transposeCircuit n).length ≤ 12*(0+0)+(D n+1)+2*(D n+1) at h
  have h' : B n+1 ≤ (B n+1)^3 := Nat.le_self_pow (by decide) _
  have h'' := Nat.mul_le_mul_left (20*(n+1)) h'
  apply le_trans _ h''
  unfold D at h
  nlinarith

theorem signed_cost (hn : 2 ≤ n) :
    (pulse n none).length + (backEnd n).length ≤ SignComplete.cost n := by
  erw [backEnd,pvTie_length,pvTie_length]
  have h₁ := pulse_size hn none
  have h₂ := pulse_size hn (some true)
  have h₃ := pulse_size hn (some false)
  have h₄ := flip_size n
  change _ ≤ 200000000 * (n+1) * (B n+1)^3
  rw [Nat.mul_assoc] at h₁ h₂ h₃ h₄ ⊢
  have h := Nat.mul_le_mul_right ((B n+1)^3) (show n ≤ n+1 from Nat.le_succ n)
  omega
end FourierSchur.MainShort

end
end
