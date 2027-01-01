import Reference.Uniformity.PositiveElementaryValues
import Reference.Uniformity.StageIOBounds
import Reference.Uniformity.BranchBchRate
import Reference.AlphabetCircuits.DensePair
import Reference.Uniformity.GridOffset
import Reference.CircuitPrimitives.WidthSubset
import Reference.CircuitPrimitives.CBuildPadding
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Interactions.ApproximateDesigns

-- Small Uniform Chronology Positive Variable Middle Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvDecodeIn (hu : decodeSrcSpan n (d+n) ≤ N) : pvSpan n d ≤ pvDecodeWidth n N := by sorry

theorem pvDecodeOut (hv : SchurCode.wires n (d+n) ≤ N) :
    pvPlainSpan n d ≤ pvDecodeWidth n N := by sorry

def pvDecode (n : ℕ) (C : Circuit N) : Circuit (pvDecodeWidth n N) :=
  dagger (carry (digits n) C)

def pvDecoderColumns (n d : ℕ) (F : BlockFlow N) : Prop :=
  ∀ l : SchurLabel n (d+n), F.step (basisPad N (SchurCode.output l))
    (∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
      basisPad N (decodeSrcBit l T))

theorem pvDecode_step (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (a : VariableInput n d) :
    (F.beside (digits n)).step
      (ReachPad (pvDecodeOut hv) (plain a)) (ReachPad (pvDecodeIn hu) (pvCoreGoal a)) := by sorry

theorem pvPlain_norm (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (a : VariableInput n d) :
    ‖plain a‖ = 1 := by sorry

theorem pvDecode_run (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hc : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvDecode n C) (ReachPad (pvDecodeIn hu) (pvCoreGoal a)) -
      ReachPad (pvDecodeOut hv) (plain a)‖ ≤ η := by sorry

theorem pvDecodeWidth_fast (hn : Fast f) (ht : Fast g) :
    Fast (fun q => pvDecodeWidth (f q) (g q)) := by sorry

theorem pvDecode_print {c : ∀ q, Circuit (g q)}
    (hn : Fast f) (hc : Uniform parameters g c) :
    Uniform parameters (fun q => pvDecodeWidth (f q) (g q)) (fun q => pvDecode (f q) (c q)) := by sorry

theorem pvDecode_length (n : ℕ) (C : Circuit N) : (pvDecode n C).length = C.length := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖run (widen hp A) (ReachPad hx' x) - ReachPad hy' y‖ ≤ δ := by sorry

theorem pvJoined_error {x : Space i} {y : Space j} {u : Space k}
    {A : Circuit m} {B : Circuit t}
    (hp : m≤N) (hq : t≤N) (hx : i≤m) (hy : j≤m) (hy' : j≤t) (hu : k≤t)
    (hx' : i≤N) (hu' : k≤N)
    (he : ‖run A (ReachPad hx x) - ReachPad hy y‖ ≤ δ)
    (hf : ‖run B (ReachPad hy' y) - ReachPad hu u‖ ≤ η) :
    ‖run (widen hp A ++ widen hq B) (ReachPad hx' x) - ReachPad hu' u‖ ≤ δ+η := by sorry

abbrev pvJointWidth (n d b N : ℕ) := pvCoreWidth n d b + pvDecodeWidth n N

theorem pvJointIn (n d b N : ℕ) : pvSpan n d ≤ pvJointWidth n d b N := by sorry

theorem pvJointOut (b : ℕ) (hv : SchurCode.wires n (d+n) ≤ N) :
    pvPlainSpan n d ≤ pvJointWidth n d b N := by sorry

def pvJoint (d : ℕ) (c : Circuit (W n+b)) (C : Circuit N) : Circuit (pvJointWidth n d b N) :=
  widen (Nat.le_add_right ..) (pvCore d c) ++ widen (Nat.le_add_left ..) (pvDecode n C)

theorem pvJoint_run {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvJoint d c C) (ReachPad (pvJointIn n d b N) (pvImages a)) -
      ReachPad (pvJointOut b hv) (plain a)‖ ≤ δ+η := by sorry

theorem pvJointWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) (hw : Fast l) :
    Fast (fun q => pvJointWidth (f q) (g q) (h q) (l q)) := by sorry

theorem pvJoint_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hn : Fast f) (hd : Fast g) (hb : Fast h) (hw : Fast l)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvJointWidth (f q) (g q) (h q) (l q))
      (fun q => pvJoint (g q) (c q) (D q)) := by sorry

theorem pvJoint_bound (hn : 0<n) (d : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    pvJointWidth n d b N+(pvJoint d c C).length ≤
      (W n+b)+c.length + N+C.length + 2110*n*(digits n+bits (d+n)+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Tie
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      EffectiveLibraryOutput.heading g := by sorry

theorem pvWidenDescriptions (h : m≤N) {c : Circuit m} {rows : List Tape}
    (hr : List.Forall₂ (Describes p) c rows) :
    List.Forall₂ (Describes p) (widen h c) rows := by sorry

def pvTie (A : Circuit n) (B : Circuit m) : Circuit (n+m) :=
  widen (Nat.le_add_right ..) A ++ widen (Nat.le_add_left ..) B

theorem pvTie_length (A : Circuit n) (B : Circuit m) :
    (pvTie A B).length = A.length + B.length := by sorry

theorem pvTie_print {A : ∀ q, Circuit (f q)} {B : ∀ q, Circuit (g q)}
    (ha : Uniform parameters f A) (hb : Uniform parameters g B) :
    Uniform parameters (fun q => f q+g q) (fun q => pvTie (A q) (B q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem positiveCode_index (s : Code L) : positiveCode (positiveIndex s) = s := by sorry

theorem positiveIndex_code (i : Fin (positiveCodes L)) : positiveIndex (positiveCode i) = i := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem positiveEligible_step {x y i : ℕ} (h : eligible x y (i+1)) : eligible x y i := by sorry

theorem positiveEligible_down {x y i j : ℕ} (h : eligible x y j) (hij : i≤j) :
    eligible x y i := by sorry

theorem positiveBelow (L x y i : ℕ) : i < Interpolation.level L x y ↔
    i < L ∧ y/2^(i+1)+1 < x/2^(i+1) := by sorry

theorem positiveAbove (L x y i : ℕ) (hi : i≤L) :
    i ≤ Interpolation.level L x y ↔ ¬(0 < i ∧ ¬y/2^i+1 < x/2^i) := by sorry

def positiveGate (L x y i : ℕ) := ¬(i<L ∧ y/2^(i+1)+1 < x/2^(i+1))
def positiveFind (L x y i a : ℕ) :=
  positiveGate L x y i ∧ (i≤L ∧
    (¬(0 < i ∧ ¬y/2^i+1 < x/2^i) ∧ x/2^i=y/2^i+(a+1)))

theorem positiveFind_iff (L x y i a : ℕ) :
    positiveFind L x y i a ↔ i=Interpolation.level L x y ∧ x/2^i=y/2^i+(a+1) := by sorry

theorem positiveBase_bit (x y : Tick L) (hi : i<L+2) :
    (CBuildCell.base L (x,y)).getLsbD i = true ↔
      positiveGate L x.toNat y.toNat i ∧ y.getLsbD i = true := by sorry

theorem positiveTile_bit (x y : Tick L) (i : Fin (positiveCodes L)) :
    CBuildScan.tile L (x,y) (positiveCode i) = true ↔
      positiveFind L x.toNat y.toNat (i.val/3) (i.val%3) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Expr
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ExprVal (positiveArgs x y i a) (.var r) (positiveValue x y i a r:ℤ) := by sorry

theorem positiveLimit (x : Tick L) (i : ℕ) :
    x.toNat / 2^i+3 < 2^(L+6-1) := by sorry

theorem positiveLevelLimit (L : ℕ) : L+2 < 2^(L+6-1) := by sorry

theorem positiveGuard_val (x y : Tick L) (hi : i<L+2) (a : ℕ) :
    ExprFlag (positiveArgs x y i a) positiveGuard (positiveGate L x.toNat y.toNat i) := by sorry

theorem positiveBaseExpr_val (x y : Tick L) (hi : i<L+2) (a : ℕ) :
    ExprFlag (positiveArgs x y i a) positiveBaseExpr
      ((CBuildCell.base L (x,y)).getLsbD i = true) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Hot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (CBuildScan.tile L (x,y) (positiveCode i) = true) := by sorry

def positiveCellSize (L : ℕ) (hot : Bool) :=
  if hot then positiveCodes L else L+2

def positiveCellPlace (hot : Bool) (j : ℕ) := if hot then j/3 else j

def positiveCellExpr (hot : Bool) := if hot then positiveHotExpr else positiveBaseExpr

def positiveCellBits (x y : Tick L) : (hot : Bool) → Bits (positiveCellSize L hot)
  | false => code (CBuildCell.base L (x,y))
  | true => fun i => CBuildScan.tile L (x,y) (positiveCode i)

theorem positiveCell_val (x y : Tick L) (hot : Bool) (i : Fin (positiveCellSize L hot)) :
    ExprFlag (positiveArgs x y (positiveCellPlace hot i.val) (i.val%3)) (positiveCellExpr hot)
      (positiveCellBits x y hot i = true) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts N u (positiveShift z w X i) := by sorry

theorem positiveShift_read {x : BitVec w} (hz : FixedPair v z) (hx : Stores v X x) (i u : ℕ) :
    Stores v (positiveShift z w X i) (BitVec.ofNat u (x.toNat / 2^i)) := by sorry

theorem positiveLow_read {x : BitVec w} (hz : FixedPair v z) (hx : Stores v X x) (i u : ℕ) :
    Stores v (zeroHigh z 1 (positiveShift z w X i)) (BitVec.ofNat u (x.getLsbD i).toNat) := by sorry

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
    (i a : ℕ) (r : PositiveArg) : Accepts N (L+6) (positiveFields z L X Y i a r) := by sorry

theorem positiveFields_read {x y : Tick L} (hz : FixedPair v z) (hx : Stores v X x)
    (hy : Stores v Y y) (i a : ℕ) (r : PositiveArg) :
    Stores v (positiveFields z L X Y i a r) (positiveArgs x y i a r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (positiveCellRead L hot j r) := by sorry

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
    ComputesBits (positiveCellMap L hot) (join (code x) (code y)) (positiveCellBits x y hot) := by sorry

theorem positiveCellBase_run (x y : Tick L) :
    ComputesBits (positiveCellBase L) (join (code x) (code y)) (code (CBuildCell.base L (x,y))) := by sorry

theorem positiveCellTile_run (x y : Tick L) :
    ComputesBits (positiveCellTile L) (join (code x) (code y))
      (fun i => CBuildScan.tile L (x,y) (positiveCode i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem positiveTimeWidth_fast (hf : Fast f) : Fast (fun q => positiveTimeWidth (f q)) := by sorry

theorem positiveCodes_fast (hf : Fast f) : Fast (fun q => positiveCodes (f q)) := by sorry

theorem positiveCellSize_fast (hf : Fast f) (hot : Bool) :
    Fast (fun q => positiveCellSize (f q) hot) := by sorry

theorem positiveCellFee_fast (hf : Fast f) (hot : Bool) :
    Fast (fun q => positiveCellFee (f q) hot) := by sorry

theorem positiveCellRead_fast (hf : Fast f) (hot : Bool) {j : ℕ → ℕ} (hj : Fast j) (r : PositiveArg) :
    TableBits (fun q => positiveCellRead (f q) hot (j q) r) := by sorry

theorem positiveCellRows_fast (hf : Fast f) (hot : Bool) :
    TableRows (fun q => positiveCellRows (f q) hot) := by sorry

theorem positiveCellOut_fast (hf : Fast f) (hot : Bool) :
    TableBits (fun q => positiveCellOut (f q) hot) := by sorry

theorem positiveCellMap_print (hf : Fast f) (hot : Bool) :
    BinaryPrinted (fun q => positiveCellMap (f q) hot) := by sorry

theorem positiveCellBase_print (hf : Fast f) : BinaryPrinted (fun q => positiveCellBase (f q)) := by sorry

theorem positiveCellTile_print (hf : Fast f) : BinaryPrinted (fun q => positiveCellTile (f q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (positiveCellBase L).count ≤ positiveCellBound L := by sorry

theorem positiveCellTile_bound (L : ℕ) :
    (positiveCellTile L).count ≤ positiveCellBound L := by sorry

theorem positiveCellBound_fast (hf : Fast f) :
    Fast (fun q => positiveCellBound (f q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Prelude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryPrinted (fun q => if p₀ q then F q else G q) := by sorry

structure WordPrinted (F : ∀ q, BinaryMap (f q) (g q)) : Prop where
  input : Fast f
  output : Fast g
  printed : BinaryPrinted F

theorem WordPrinted.comp (hq : WordPrinted G) (hp : WordPrinted F) :
    WordPrinted (fun q => (G q).comp (F q)) := by sorry

theorem WordPrinted.pair (hp : WordPrinted F) (hr : WordPrinted H) :
    WordPrinted (fun q => (F q).pair (H q)) := by sorry

theorem WordPrinted.fst (hf : Fast f) (hg : Fast g) (hn : ∀ q, 0<f q) :
    WordPrinted (fun q => BinaryMap.fst (hn q) (g q)) := by sorry

theorem WordPrinted.snd (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<g q) :
    WordPrinted (fun q => BinaryMap.snd (f q) (hm q)) := by sorry

theorem WordPrinted.entry {i : ∀ q, Fin (f q)} (hf : Fast f) (hg : Fast g) (hm : ∀ q, 0<g q)
    (hi : Fast (fun q => (i q).val)) :
    WordPrinted (fun q => BinaryMap.entry (hm q) (i q)) := by sorry

theorem WordPrinted.pad (hp : WordPrinted F) (hl : Fast l) (hk : ∀ q, (F q).count ≤ l q) :
    WordPrinted (fun q => (F q).pad (l q) (hk q)) := by sorry

theorem WordPrinted.reindex (hp : WordPrinted F) (hl : Fast l) :
    WordPrinted (fun q => F (l q)) := by sorry

namespace PositiveFixed

abbrev widthOf (L : ℕ) := CBuildFixed.w L

theorem width_pos (L : ℕ) : 0 < widthOf L := by sorry

theorem p_small (hL : Small L') : Small (fun q => p (L' q)) := by sorry

theorem width_small (hL : Small L') : Small (fun q => widthOf (L' q)) := by sorry

theorem degree_small (hL : Small L') : Small (fun q => CFourNumeric.degree (L' q)) := by sorry

theorem degrees_small (hL : Small L') : Small (fun q => positiveDegrees (L' q)) := by sorry

theorem bounded_small (hf : Fast f) (hg : Small g) (hh : ∀ q, f q ≤ g q) : Small f := by sorry

theorem min_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => min (f q) (g q)) := by sorry

theorem min_small (hf : Fast f) (hg : Small g) : Small (fun q => min (f q) (g q)) := by sorry

theorem width_cost : IsPolynomial widthOf := by sorry

theorem degree_cost : IsPolynomial CFourNumeric.degree := by sorry

theorem degrees_cost : IsPolynomial positiveDegrees := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem both_ready (n a b : ℕ) : ReadyRows (both n a b) a b n (keySide a) (paySide n a b) := by sorry

theorem network_ready (n a b : ℕ) :
    Available (both n a b+stableCost n a b) n b (networkOut n a b) ∧
    Available (both n a b+stableCost n a b) n (bits (n+1)) (placeBank b (networkOut n a b)) := by sorry

theorem packedAt {u : Fin n → Bits w} (hv : AtBits v z (pack u)) (i : Fin n) :
    Reads v (wordAt z w i.val) (u i) := by sorry

theorem packedRead {u : Fin n → Bits w} {P : DataBank}
    (hp : ∀ i : Fin n, Reads v (P i.val) (u i)) :
    Reads v (interleave w P) (pack u) := by sorry

theorem word_repr (s : Bits b) : ∃ y : Word b, code (BitVec.ofFin y) = s := by sorry

theorem word_reads (y : Word b) :
    Reads v X (code (BitVec.ofFin y)) ↔ Encodes v b X y.val := by sorry

theorem network_run {α : Type} [LinearOrder α] {k : Fin n → α}
    {s : Fin n → Bits b} {toWord : α → Word a} (hm : StrictMono toWord)
    (he : ∀ i : Fin n, Encodes v a (keySide a i.val) (toWord (k i)).val)
    (hs : AtBits v (n*a) (pack s))
    (hu : Runs (both n a b) (stableCost n a b) (networkRows n a b) v) :
    (∀ i : Fin n, Reads v (networkOut n a b i.val) (s (Tuple.sort k i))) ∧
    (∀ i : Fin n, Encodes v (bits (n+1)) (placeBank b (networkOut n a b) i.val)
      (Tuple.sort k i).val) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Pass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (payload hn a hb) (join (pack X) (pack s)) (pack (s ∘ Tuple.sort k)) := by sorry

def sortedIndex (hn : 2≤n) : BinaryMap (both n (bits n) (bits n)) (n*bits n) :=
  let d := bits n
  let h : 0 < d := Nat.clog_pos (by decide) hn
  let hh : d ≤ bits (n+1) := Nat.clog_mono_right 2 (Nat.le_succ n)
  ⟨stableCost n d d,networkRows n d d,interleave d (placeBank d (networkOut n d d)),
    Nat.mul_pos (by omega) h,stable_safe (both_ready n d d),
    interleave_safe (fun i hi j hj => (network_ready n d d).2 i hi j (hj.trans_le hh))⟩

theorem letter_mono (n : ℕ) : StrictMono (LabelRank.letter (d:=n)) := by sorry

def listFin (u : Fin n → Fin n) : Bits (n*bits n) := pack (fun i => code (u i))

theorem sortedIndex_run (hn : 2≤n) (u : Fin n → Fin n) :
    ComputesBits (sortedIndex hn) (join (listFin u) (listFin u)) (listFin (Tuple.sort u)) := by sorry

theorem invert_perm (σ : Equiv.Perm (Fin n)) : Tuple.sort σ = σ.symm := by sorry

theorem both_fast (hn : Fast n') (ha : Fast a') (hb : Fast b') :
    Fast (fun q => both (n' q) (a' q) (b' q)) := by sorry

theorem networkRows_fast (hn : Fast n') (ha : Fast a') (hb : Fast b') :
    TableRows (fun q => networkRows (n' q) (a' q) (b' q)) := by sorry

theorem networkOut_fast (hn : Fast n') (ha : Fast a') (hb : Fast b') :
    BinaryBank (fun q => networkOut (n' q) (a' q) (b' q)) := by sorry

theorem payload_print (hn : Fast n') (ha : Fast a') (hb : Fast b')
    (hn₀ : ∀ q, 0<n' q) (hb₀ : ∀ q, 0<b' q) :
    WordPrinted (fun q => payload (hn₀ q) (a' q) (hb₀ q)) := by sorry

theorem sortedIndex_print (hf : Fast n') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => sortedIndex (hn q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem smallPos (hn : 2≤n) : 0<bits n := by sorry

theorem keyPos (hn : 2≤n) : 0<bits (n+1) := by sorry

theorem locPos (hn : 2≤n) : 0<loc n := by sorry

theorem cellPos (hn : 2≤n) (d : ℕ) : 0<cell n d := by sorry

theorem gridPos (hn : 2≤n) (d : ℕ) : 0<n*cell n d := by sorry

theorem pathPos (hn : 2≤n) : 0<n*loc n := by sorry

theorem paperPos (hn : 2≤n) (d : ℕ) : 0<paper n d := by sorry

theorem spanPos (hn : 2≤n) (d : ℕ) : 0<span n d := by sorry

theorem loc_fast (hn : Fast n') : Fast (fun q => loc (n' q)) := by sorry

theorem cell_fast (hn : Fast n') (hd : Fast d') : Fast (fun q => cell (n' q) (d' q)) := by sorry

theorem paper_fast (hn : Fast n') (hd : Fast d') : Fast (fun q => paper (n' q) (d' q)) := by sorry

theorem span_fast (hn : Fast n') (hd : Fast d') : Fast (fun q => span (n' q) (d' q)) := by sorry

def page (l : Fin (n+1)) (u : Fin n → Record n d) (p : Fin n → Fin n × Fin n) :
    Bits (span n d) :=
  join (code l) (join (pack (fun i => code (u i))) (pack (fun i => code (p i))))

theorem padded_page (x : Label n d) : code (padded x) = page x.1 (high x) (tab x) := by sorry

theorem output_page [NeZero n] [NeZero d] (x : Label n d) :
    code (out x) = page x.1 (SchurTrim.records x) (positions x) := by sorry

def frontMap (hn : 2≤n) (d : ℕ) := BinaryMap.fst (keyPos hn) (paper n d)

def gridMap (hn : 2≤n) (d : ℕ) :=
  (BinaryMap.fst (gridPos hn d) (n*loc n)).comp
    (BinaryMap.snd (bits (n+1)) (paperPos hn d))

def pathMap (hn : 2≤n) (d : ℕ) :=
  (BinaryMap.snd (n*cell n d) (pathPos hn)).comp
    (BinaryMap.snd (bits (n+1)) (paperPos hn d))

variable (hn : 2≤n) (l : Fin (n+1)) (u : Fin n → Record n d) (p : Fin n → Fin n × Fin n)
include hn

theorem frontMap_run : ComputesBits (frontMap hn d) (page l u p) (code l) := by sorry

theorem gridMap_run :
    ComputesBits (gridMap hn d) (page l u p) (pack (fun i => code (u i))) := by sorry

theorem pathMap_run :
    ComputesBits (pathMap hn d) (page l u p) (pack (fun i => code (p i))) := by sorry

omit hn

theorem frontMap_print (hf : Fast n') (hg : Fast d') (h₀ : ∀ q, 2≤n' q) :
    WordPrinted (fun q => frontMap (h₀ q) (d' q)) := by sorry

theorem gridMap_print (hf : Fast n') (hg : Fast d') (h₀ : ∀ q, 2≤n' q) :
    WordPrinted (fun q => gridMap (h₀ q) (d' q)) := by sorry

theorem pathMap_print (hf : Fast n') (hg : Fast d') (h₀ : ∀ q, 2≤n' q) :
    WordPrinted (fun q => pathMap (h₀ q) (d' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Arrange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (arrange hn d a K).count = K.count + stableCost n a (cell n d) := by sorry

theorem arrange_run {α : Type} [LinearOrder α] {k : Fin n → α} {R : Fin n → Bits a}
    {K : BinaryMap (n*cell n d) (n*a)}
    (hn : 2≤n) (l : Fin (n+1)) (u : Fin n → Record n d) (p : Fin n → Fin n × Fin n)
    {toWord : α → Word a} (hm : StrictMono toWord)
    (he : ∀ i j, R i j = (toWord (k i)).val.testBit j.val)
    (hk : ComputesBits K (pack (fun i => code (u i))) (pack R)) :
    ComputesBits (arrange hn d a K) (page l u p) (page l (u ∘ Tuple.sort k) p) := by sorry

theorem arrange_print {K : ∀ q, BinaryMap (n' q*cell (n' q) (d' q)) (n' q*a' q)}
    (hf : Fast n') (hg : Fast d') (ha : Fast a') (hn : ∀ q, 2≤n' q)
    (hk : WordPrinted K) :
    WordPrinted (fun q => arrange (hn q) (d' q) (a' q) (K q)) := by sorry

def rowKey (hn : 2≤n) (d : ℕ) : BinaryMap (n*cell n d) (n*bits n) :=
  BinaryMap.wiring (Nat.mul_pos (by omega) (smallPos hn))
    (interleave (bits n) (wordAt 0 (cell n d))) (by
      apply interleave_safe
      intro i hi j hj
      have ht := wordAt_before 0 n (cell n d) i hi j
        (show j < cell n d by unfold cell loc;omega)
      rwa [zero_add] at ht)

theorem rowKey_run (hn : 2≤n) (u : Fin n → Record n d) :
    ComputesBits (rowKey hn d) (pack (fun i => code (u i))) (listFin (fun i => (u i).1.1)) := by sorry

theorem rowKey_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => rowKey (hn q) (d' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bound_eq (hn : 2≤n) (i : Fin n) : bound hn i.val = i := by sorry

theorem bound_fast (hf : Fast n') (hi : Fast i') (hn : ∀ q, 2≤n' q) :
    Fast (fun q => (bound (hn q) (i' q)).val) := by sorry

def freshCost (n d : ℕ) := 2 + (1+7*bits (d+n))

def fresh (n d : ℕ) : BinaryMap (bits (d+n)) 1 :=
  let w := bits (d+n)
  ⟨freshCost n d,concatAt 2 firstPair (compareRows (w+2) (fixedWord w (d-1)) id),
    (fun _ => w+2+7*w),by decide,concat_safe (firstPair_safe _)
      (compare_safe (fixedWord_safe _ _ _) ((seq_safe _).weaken (Nat.le_add_right ..))),
    fun _ _ => by dsimp [freshCost,w];omega⟩

def bit (f : Bool) : Bits 1 := fun _ => f

theorem fresh_run (hd : 2≤d) (x : Fin (d+n)) :
    ComputesBits (fresh n d) (code x) (bit (decide (d≤x.val))) := by sorry

theorem freshCost_fast (hf : Fast n') (hg : Fast d') :
    Fast (fun q => freshCost (n' q) (d' q)) := by sorry

theorem fresh_print (hf : Fast n') (hg : Fast d') :
    WordPrinted (fun q => fresh (n' q) (d' q)) := by sorry

def flagAt (hn : 2≤n) (d i : ℕ) : BinaryMap (n*cell n (d+n)) 1 :=
  (fresh n d).comp ((BinaryMap.snd (loc n) (smallPos (by omega : 2≤d+n))).comp
    (BinaryMap.entry (cellPos hn (d+n)) (bound hn i)))

theorem flagAt_run (hn : 2≤n) (hd : 2≤d) (x : Label n d) (i : Fin n) :
    ComputesBits (flagAt hn d i.val) (pack (fun j => code (high x j))) (bit (flag x i)) := by sorry

theorem flagAt_print (hf : Fast n') (hg : Fast d') (hi : Fast i') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => flagAt (hn q) (d' q) (i' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (lookupMap hn d).count = 3*stableCost n (bits n) (bits n) := by sorry

theorem lookup_run [NeZero n] [NeZero d] (hn : 2≤n) (x : Label n d) :
    ComputesBits (lookupMap hn d) (page x.1 (SchurTrim.records x) (SchurTrim.positions x))
      (listFin (addr x)) := by sorry

theorem lookup_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => lookupMap (hn q) (d' q)) := by sorry

def highMap (hn : 2≤n) (d : ℕ) :=
  arrange hn (d+n) (bits n) (rowKey hn (d+n))

theorem high_count (hn : 2≤n) (d : ℕ) :
    (highMap hn d).count = stableCost n (bits n) (cell n (d+n)) := by sorry

theorem row_flat [NeZero n] [NeZero d] (x : Label n d) (i : Fin n) :
    (flat x i).1.1 = SchurTrim.rows x i := by sorry

theorem high_run [NeZero n] [NeZero d] (hn : 2≤n) (x : Label n d) :
    ComputesBits (highMap hn d) (page x.1 (flat x) (tab x)) (page x.1 (high x) (tab x)) := by sorry

theorem high_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => highMap (hn q) (d' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (pack (fun i => bit (flag x i))) := by sorry

theorem flagMap_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => flagMap (hn q) (d' q)) := by sorry

def flatMap (hn : 2≤n) (d : ℕ) :=
  arrange hn (d+n) 1 (flagMap hn d)

def truth (b : Bool) : Word 1 := ⟨b.toNat,by cases b <;> decide⟩

theorem truth_mono : StrictMono truth := by sorry

theorem flat_run [NeZero n] (hn : 2≤n) (hd : 2≤d) (x : Label n d) :
    ComputesBits (flatMap hn d) (page x.1 (high x) (tab x)) (page x.1 (flat x) (tab x)) := by sorry

theorem flat_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => flatMap (hn q) (d' q)) := by sorry

theorem flat_count (hn : 2≤n) (d : ℕ) :
    (flatMap hn d).count = freshCost n d*n + stableCost n 1 (cell n (d+n)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (bank hn hm hw ha hb) x (pack y) := by sorry

theorem cost_fast (hf : Fast n') (hg : Fast a') : Fast (fun q => cost (n' q) (a' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Cut Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    WordPrinted (fun q => bank (hn q) (hm q) (hp q) (ha q) (hb q)) := by sorry

theorem secondIndex : Fast (fun q : ℕ => q.unpair.1.unpair.1) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pathAt_safe (hm : span n D ≤ m) : Available (m+2) n (loc n) (pathAt n D) := by sorry

theorem updated_safe (hm : span n D ≤ m) (d : ℕ) :
    Available (m+2) n (cell n d) (updated m n D) := by sorry

variable {l : Fin (n+1)} {u : Fin n → Record n D} {p : Fin n → Fin n × Fin n}

theorem pathAt_read (hx : AtBits v 0 (page l u p)) (i : Fin n) :
    Reads v (pathAt n D i.val) (code (p i)) := by sorry

theorem updated_read (hx : AtBits v 0 (page l u p)) (hz : FixedPair v m)
    (i : Fin n) (y : Fin d) (hy : (u i).2.val = y.val) :
    Reads v (updated m n D i.val) (code ((u i).1,y)) := by sorry

theorem pathAt_fast (hn : Fast n') (hd : Fast d') :
    BinaryBank (fun q => pathAt (n' q) (d' q)) := by sorry

theorem updated_fast (hm : Fast m') (hn : Fast n') (hd : Fast d') :
    BinaryBank (fun q => updated (m' q) (n' q) (d' q)) := by sorry

def zeroPort (m : ℕ) : DataBank := fun _ _ => m

theorem zeroPort_safe (m k w : ℕ) : Available (m+2) k w (zeroPort m) := by sorry

theorem zeroPort_fast (hm : Fast m') : BinaryBank (fun q => zeroPort (m' q)) := by sorry

theorem zeroPair {α β : Type} [Encoding α] [Encoding β] {x : α} {y : β}
    (hx : Reads v (zeroPort m i) (code x)) (hy : Reads v (zeroPort m i) (code y)) :
    Reads v (zeroPort m i) (code (x,y)) := by sorry

theorem zeroFin [NeZero n] (hz : FixedPair v m) (i : ℕ) :
    Reads v (zeroPort m i) (code (0:Fin n)) := by sorry

theorem zeroLoc [NeZero n] (hz : FixedPair v m) (i : ℕ) :
    Reads v (zeroPort m i) (code ((0:Fin n),(0:Fin n))) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Shrink
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem keySpace (n d : ℕ) : bits (n+1) ≤ span n d := by sorry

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
      (pack (fun i => code (SchurTrim.records x i))) := by sorry

omit [NeZero d] in
theorem shrinkPath_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (shrinkPath hn d) (page x.1 (flat x) (tab x))
      (pack (fun i => code (SchurTrim.positions x i))) := by sorry

theorem shrink_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (shrink hn d) (page x.1 (flat x) (tab x)) (code (out x)) := by sorry

omit [NeZero n] [NeZero d]

theorem shrink_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => shrink (hn q) (d' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Extra
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem extra_fast (hf : Fast n') (hg : Fast d') : Fast (fun q => extra (n' q) (d' q)) := by sorry

theorem extra_le (n d : ℕ) : span n d ≤ extra n d := by sorry

def extraLoc (n d i : ℕ) :=
  joinAt (bits n) (zeroPort (extra n d) i) (wordAt (span n d) (bits n) i)

def extraCell (n d i : ℕ) :=
  joinAt (loc n) (extraLoc n d i) (fixedWord (extra n d) (d+i))

theorem extraLoc_safe (n d : ℕ) :
    Available (extra n d+2) n (loc n) (extraLoc n d) := by sorry

theorem extraCell_safe (n d : ℕ) :
    Available (extra n d+2) n (cell n (d+n)) (extraCell n d) := by sorry

theorem extraLoc_read [NeZero n] [NeZero d] (x : Label n d)
    (hv : AtBits v 0 (expanded x)) (hz : FixedPair v (extra n d)) (i : Fin n) :
    Reads v (extraLoc n d i.val) (code ((0:Fin n), addr x i)) := by sorry

theorem extraCell_read [NeZero n] [NeZero d] (x : Label n d)
    (hv : AtBits v 0 (expanded x)) (hz : FixedPair v (extra n d)) (i : Fin n) :
    Reads v (extraCell n d i.val) (code (((0:Fin n), addr x i),Fin.natAdd d i)) := by sorry

theorem extraLoc_fast (hf : Fast n') (hg : Fast d') :
    BinaryBank (fun q => extraLoc (n' q) (d' q)) := by sorry

theorem extraCell_fast (hf : Fast n') (hg : Fast d') :
    BinaryBank (fun q => extraCell (n' q) (d' q)) := by sorry

def withAddress (hn : 2≤n) (d : ℕ) : BinaryMap (span n d) (extra n d) :=
  (BinaryMap.wiring (spanPos hn d) id (seq_safe _)).pair (lookupMap hn d)

theorem withAddress_run [NeZero n] [NeZero d] (hn : 2≤n) (x : Label n d) :
    ComputesBits (withAddress hn d) (code (out x)) (expanded x) := by sorry

theorem withAddress_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => withAddress (hn q) (d' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Grow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (growGrid hn d) (expanded x) (pack (fun i => code (flat x i))) := by sorry

theorem growPath_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (growPath hn d) (expanded x) (pack (fun i => code (tab x i))) := by sorry

theorem grow_run (hn : 2≤n) (x : Label n d) :
    ComputesBits (grow hn d) (expanded x) (page x.1 (flat x) (tab x)) := by sorry

omit [NeZero n] [NeZero d]

theorem grow_print (hf : Fast n') (hg : Fast d') (hn : ∀ q, 2≤n' q) :
    WordPrinted (fun q => grow (hn q) (d' q)) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back Maps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (code (SchurTrim.out (n:=n) ⟨k,l⟩)) := by sorry

theorem pvLabelGrow_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (k : Fin (n+1))
    (l : SchurLabel k.val d) :
    ComputesBits (pvLabelGrow hn hd)
      (code (SchurTrim.out (n:=n) ⟨k,l⟩))
      (join (code k) (SchurCode.output (SchurPadLabel.extend (Nat.le_of_lt_succ k.isLt) l))) := by sorry

theorem pvLabelTrim_print (hf : Fast n') (hg : Fast d')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => pvLabelTrim (hn q) (hd q)) := by sorry

theorem pvLabelGrow_print (hf : Fast n') (hg : Fast d')
    (hn : ∀ q, 2≤n' q) (hd : ∀ q, 2≤d' q) :
    BinaryPrinted (fun q => pvLabelGrow (hn q) (hd q)) := by sorry

namespace VariableBack

theorem shrink_count (hn : 2≤n) (d : ℕ) :
    (shrink hn d).count = cost n (cell n d)*n + cost n (loc n)*n := by sorry

theorem grow_count (hn : 2≤n) (d : ℕ) :
    (grow hn d).count = cost n (cell n (d+n))*n + cost n (loc n)*n := by sorry

theorem withAddress_count (hn : 2≤n) (d : ℕ) :
    (withAddress hn d).count = 3*stableCost n (bits n) (bits n) := by sorry

end VariableBack

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem gate_bits (n : ℕ) : GateBounds.bits n = bits n := by sorry

theorem cost_le (hc : w ≤ 2 * SchurTrim.size n d) :
    cost n w * n ≤ 100*SchurTrim.factor n d := by sorry

theorem fresh_le (n d : ℕ) : freshCost n d*n ≤ 100*SchurTrim.factor n d := by sorry

theorem routing_le (hn : 2≤n) (hu : a+b+bits (n+1)+1 ≤ 4*SchurTrim.size n d) :
    stableCost n a b ≤ 100*SchurTrim.factor n d := by sorry

theorem trim_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelTrim hn hd).count ≤ 400*SchurTrim.factor n d := by sorry

theorem grow_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelGrow hn hd).count ≤ 600*SchurTrim.factor n d := by sorry

theorem span_bound (hn : 2≤n) (hu : bits D ≤ SchurTrim.size n d) :
    span n D ≤ 6*SchurTrim.factor n d := by sorry

end VariableBack

theorem pvLabelTrim_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelTrim hn hd).count ≤ 400*SchurTrim.factor n d := by sorry

theorem pvLabelGrow_bound (hn : 2≤n) (hd : 2≤d) :
    (pvLabelGrow hn hd).count ≤ 600*SchurTrim.factor n d := by sorry

theorem pvLabelSpan_bound (hn : 2≤n) (d : ℕ) :
    VariableBack.span n d ≤ 6*SchurTrim.factor n d ∧
    VariableBack.span n (d+n) ≤ 6*SchurTrim.factor n d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    bridgeRoom (pvLabelTrim hn hd) (pvLabelGrow hn hd) ≤ pvCleanWidth n d := by sorry

theorem pvCleanIn (hn : 2≤n) (d : ℕ) : pvPlainSpan n d ≤ pvCleanWidth n d := by sorry

theorem pvCleanOut (hn : 2≤n) (d : ℕ) : pvDestSpan n d ≤ pvCleanWidth n d := by sorry

def pvClean (hn : 2≤n) (hd : 2≤d) : Circuit (pvCleanWidth n d) :=
  widen (pvCleanFits hn hd) (codec (pvLabelTrim hn hd) (pvLabelGrow hn hd))

theorem pvClean_exact [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (x : Label n d) :
    run (pvClean hn hd) (ReachPad (pvCleanIn hn d)
      (ket (join (reg x) ((SchurCode.code n (d+n)).output (padded x))))) =
    ReachPad (pvCleanOut hn d) (ket (code (SchurTrim.out x))) := by sorry

theorem pvClean_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (a : VariableInput n d) :
    run (pvClean hn hd) (ReachPad (pvCleanIn hn d) (plain a)) =
      ReachPad (pvCleanOut hn d) (SchurPadBack.dst a) := by sorry

theorem pvClean_bound (hn : 2≤n) (hd : 2≤d) :
    pvCleanWidth n d+(pvClean hn hd).length ≤ 14000*SchurTrim.factor n d := by sorry

theorem pvCleanWidth_fast (hn : Fast f) (hd : Fast g) :
    Fast (fun q => pvCleanWidth (f q) (g q)) := by sorry

theorem pvClean_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => pvCleanWidth (f q) (g q)) (fun q => pvClean (hn q) (hd q)) := by sorry

theorem pvCore_generate {c : ∀ q, Circuit (W (f q)+h q)}
    (hn : Fast f) (hd : Fast g) (hc : Uniform parameters (fun q => W (f q)+h q) c) :
    Uniform parameters (fun q => pvCoreWidth (f q) (g q) (h q))
      (fun q => pvCore (g q) (c q)) := by sorry

theorem pvJoint_generate {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hn : Fast f) (hd : Fast g)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvJointWidth (f q) (g q) (h q) (l q))
      (fun q => pvJoint (g q) (c q) (D q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvEndIn (n d b N : ℕ) : pvSpan n d ≤ pvEndWidth n d b N := by sorry

theorem pvEndOut (hn : 2≤n) (d b N : ℕ) : pvDestSpan n d ≤ pvEndWidth n d b N := by sorry

def pvEnd (hn : 2≤n) (hd : 2≤d) (c : Circuit (W n+b)) (C : Circuit N) :
    Circuit (pvEndWidth n d b N) :=
  pvTie (pvJoint d c C) (pvClean hn hd)

theorem pvEnd_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvEnd hn hd c C) (ReachPad (pvEndIn n d b N) (pvImages a)) -
      ReachPad (pvEndOut hn d b N) (SchurPadBack.dst a)‖ ≤ δ+η := by sorry

theorem pvEnd_reverse [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (dagger (pvEnd hn hd c C)) (ReachPad (pvEndOut hn d b N) (SchurPadBack.dst a)) -
      ReachPad (pvEndIn n d b N) (pvImages a)‖ ≤ δ+η := by sorry

theorem pvEndWidth_fast (hn : Fast f) (hd : Fast g) (hb : Fast h) (hw : Fast l) :
    Fast (fun q => pvEndWidth (f q) (g q) (h q) (l q)) := by sorry

theorem pvEnd_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvEndWidth (f q) (g q) (h q) (l q))
      (fun q => pvEnd (hn q) (hd q) (c q) (D q)) := by sorry

theorem pvEnd_reverse_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvEndWidth (f q) (g q) (h q) (l q))
      (fun q => dagger (pvEnd (hn q) (hd q) (c q) (D q))) := by sorry

theorem pvEnd_bound (hn : 2≤n) (hd : 2≤d) (c : Circuit (W n+b)) (C : Circuit N) :
    pvEndWidth n d b N+(pvEnd hn hd c C).length ≤
      b+c.length + N+C.length + 17000*SchurTrim.factor n d := by sorry

theorem pvEnd_cost (hn : 2≤n) (hd : 2≤d) (c : Circuit (W n+b)) (C : Circuit N) :
    pvEndWidth n d b N+(pvEnd hn hd c C).length ≤
      b+c.length + N+C.length + 136000*n*bits d*(bits n+1)^3 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Variable Middle Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem pvWholeIn (n d q b N : ℕ) : pvSourceSpan n d ≤ pvWholeWidth n d q b N := by sorry

theorem pvWholeOut (hn : 2≤n) (d q b N : ℕ) : pvDestSpan n d ≤ pvWholeWidth n d q b N := by sorry

def pvWhole (hn : 2≤n) (hd : 2≤d) (q : ℕ) (c : Circuit (W n+b)) (C : Circuit N) :
    Circuit (pvWholeWidth n d q b N) :=
  pvTie (pvFront hn hd q) (pvEnd hn hd c C)

theorem pvTie_error {x : Space i} {y : Space j} {u : Space k}
    {A : Circuit m} {B : Circuit t}
    {hx : i≤m} {hy : j≤m} {hy' : j≤t} {hu : k≤t}
    (hx' : i≤m+t) (hu' : k≤m+t)
    (he : ‖run A (ReachPad hx x) - ReachPad hy y‖ ≤ δ)
    (hf : ‖run B (ReachPad hy' y) - ReachPad hu u‖ ≤ η) :
    ‖run (pvTie A B) (ReachPad hx' x) - ReachPad hu' u‖ ≤ δ+η := by sorry

attribute [local irreducible] pvFront pvEnd pvTie

set_option maxHeartbeats 280000 in
theorem pvWhole_run [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (pvWhole hn hd q c C) (ReachPad (pvWholeIn n d q b N) (pvSource hd a)) -
      ReachPad (pvWholeOut hn d q b N) (SchurPadBack.dst a)‖ ≤ 1/(q:ℝ)+(δ+η) := by sorry

theorem pvWhole_reverse [NeZero n] [NeZero d] (hn : 2≤n) (hd : 2≤d) (hq : 0<q) {c : Circuit (W n+b)}
    (hc : ∀ s t : Space (W n), (short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run c (clean _ b s) - clean _ b t‖ ≤ δ)
    (hδ : 0 ≤ δ) (hu : decodeSrcSpan n (d+n) ≤ N) (hv : SchurCode.wires n (d+n) ≤ N)
    (hf : pvDecoderColumns n d F) (hC : F.Implements C η) (hη : 0≤η) (a : VariableInput n d) :
    ‖run (dagger (pvWhole hn hd q c C))
        (ReachPad (pvWholeOut hn d q b N) (SchurPadBack.dst a)) -
      ReachPad (pvWholeIn n d q b N) (pvSource hd a)‖ ≤ 1/(q:ℝ)+(δ+η) := by sorry

theorem pvWholeWidth_fast (hn : Fast f) (hd : Fast g) (hq : Fast u) (hb : Fast h) (hw : Fast l) :
    Fast (fun q => pvWholeWidth (f q) (g q) (u q) (h q) (l q)) := by sorry

theorem pvWhole_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvWholeWidth (f q) (g q) (u q) (h q) (l q))
      (fun q => pvWhole (hn q) (hd q) (u q) (c q) (D q)) := by sorry

theorem pvWhole_reverse_print {c : ∀ q, Circuit (W (f q)+h q)} {D : ∀ q, Circuit (l q)}
    (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    (hc : Uniform parameters (fun q => W (f q)+h q) c) (hD : Uniform parameters l D) :
    Uniform parameters (fun q => pvWholeWidth (f q) (g q) (u q) (h q) (l q))
      (fun q => dagger (pvWhole (hn q) (hd q) (u q) (c q) (D q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Short Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem pulse_fit (n : ℕ) (s : Mode) : (F n).wires ≤ cap n s := by sorry

theorem pulse_run {s : Mode} {x : Bits (D n)} {b : Bool}
    (h : ComputesBits (phaseMap n s) x (fun _ => b)) :
    run (pulse n s) (ReachPad (pulse_fit n s) (ket x)) =
      (if b then (-1:ℂ) else 1) • ReachPad (pulse_fit n s) (ket x) := by sorry

theorem image_pulse (x : Images n) :
    run (pulse n none) (ReachPad (pulse_fit n none) (ket ((F n).input x))) =
      (sign x.2 : ℂ) • ReachPad (pulse_fit n none) (ket ((F n).input x)) := by sorry

theorem tableau_pulse (b : Bool) (x : Pairs n) :
    run (pulse n (some b)) (ReachPad (pulse_fit n (some b)) (ket ((F n).output x))) =
      (sigma (SignPostKeys.chosen x b) : ℂ) • ReachPad (pulse_fit n (some b)) (ket ((F n).output x)) := by sorry

def backWidth (n : ℕ) := flipRoom n + cap n (some true) + cap n (some false)
def backEnd (n : ℕ) : Circuit (backWidth n) :=
  pvTie (pvTie (transposeCircuit n) (pulse n (some true))) (pulse n (some false))
theorem back_fit (n : ℕ) : (F n).wires ≤ backWidth n := by sorry

theorem tie_action {x y z : Space n} {A : Circuit m} {C : Circuit k}
    {hm : n≤m} {hk : n≤k} (h : n≤m+k)
    (ha : run A (ReachPad hm x) = ReachPad hm y)
    (hc : run C (ReachPad hk y) = ReachPad hk z) :
    run (pvTie A C) (ReachPad h x) = ReachPad h z := by sorry

theorem back_basis (x : Pairs n) :
    run (backEnd n) (ReachPad (back_fit n) (ket ((F n).output x))) =
      SignPost.coeff (flip x) • ReachPad (back_fit n) (ket ((F n).output (flip x))) := by sorry

theorem back_load (y : Pairs n → ℂ) :
    run (backEnd n) (ReachPad (back_fit n) (load (F n).output y)) =
      ReachPad (back_fit n) (load (F n).output (SignReduction.post y)) := by sorry

theorem front_load (x : Images n → ℂ) :
    run (pulse n none) (ReachPad (pulse_fit n none) (load (F n).input x)) =
      ReachPad (pulse_fit n none) (load (F n).input (SignReduction.pre x)) := by sorry

end FourierSchur.MainShort

end
end

-- Main Short Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    size n s ≤ 1000 * n * (B n + 1)^3 := by sorry

theorem pulse_size (hn : 2 ≤ n) (s : Mode) :
    (pulse n s).length ≤ 25000*n*(B n+1)^3 := by sorry

theorem flip_size (n : ℕ) :
    (transposeCircuit n).length ≤ 20*(n+1)*(B n+1)^3 := by sorry

theorem signed_cost (hn : 2 ≤ n) :
    (pulse n none).length + (backEnd n).length ≤ SignComplete.cost n := by sorry

end FourierSchur.MainShort

end
end
