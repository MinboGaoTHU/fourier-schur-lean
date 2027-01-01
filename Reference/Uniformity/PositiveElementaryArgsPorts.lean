import Reference.CircuitAssembly.Dyadic
import Reference.Uniformity.PositiveFixedAtoms
import Reference.Uniformity.RefinementSweepRun
import Reference.Uniformity.PositiveScanIter
import Reference.Uniformity.CosetBack
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Uniformity.PositiveMatrixDifference

-- Small Uniform Chronology Positive Elementary Args Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Direction, tick, slot and moment projections from the two-sided context -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (join)
open BitCircuit (code)
open CBuildFixed (p Word evalInput)
open CBuildLists (Context)
open CBuildPower (evalArgs evalZero bottom offset units)
open CFourSlots (Code)
open CFourCoeff (Deg)
open ElementaryFixed (ofNatWord)
open ElementarySize (IsPolynomial const)
open PositiveFixed
open SchurCode (pack)
open scoped Classical
variable {L : ℕ} {L' : ℕ → ℕ} {u' c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveArgs

def side (L : ℕ) (b : Bool) : BinaryMap (positiveContextWidth L) (positiveHalfWidth L) :=
  if b then BinaryMap.snd (positiveHalfWidth L) (PS.half_pos L)
  else BinaryMap.fst (PS.half_pos L) (positiveHalfWidth L)

def lane (L : ℕ) (b : Bool) : BinaryMap (positiveContextWidth L) (PS.frame L) :=
  (BinaryMap.fst (PS.frame_pos L) (positiveRouteWidth L)).comp (side L b)

def tick (L : ℕ) (b : Bool) : BinaryMap (positiveContextWidth L) (PS.tick L) :=
  (BinaryMap.fst (PS.tick_pos L) (PS.powers L)).comp
    ((BinaryMap.fst (PS.site_pos L) (positiveStateWidth L)).comp (lane L b))

def slot (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) (positiveSlotWidth L) :=
  (BinaryMap.entry (PS.slot_pos L) (positiveIndex s)).comp
    ((BinaryMap.snd (positiveSiteWidth L) (PS.state_pos L)).comp (lane L b))

def coord (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) (PS.tick L) :=
  (BinaryMap.fst (PS.tick_pos L) (PS.powers L)).comp
    ((BinaryMap.snd 1 (PS.site_pos L)).comp (slot L b s))

def moment (L : ℕ) (b : Bool) (s : Code L) (a : Deg L) :
    BinaryMap (positiveContextWidth L) (positivePowerWidth L) :=
  (BinaryMap.entry (PS.pow_pos L) a).comp
    ((BinaryMap.snd (PS.tick L) (PS.powers_pos L)).comp
      ((BinaryMap.snd 1 (PS.site_pos L)).comp (slot L b s)))

def active (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) 1 :=
  (BinaryMap.fst (by decide : 0 < 1) (positiveSiteWidth L)).comp (slot L b s)

theorem side_run (x : Context L) (b : Bool) :
    ComputesBits (side L b) (positiveContextBits x) (positiveHalfBits (x b)) := by sorry

theorem lane_run (x : Context L) (b : Bool) :
    ComputesBits (lane L b) (positiveContextBits x)
      (join (positiveSiteBits (x b).1.1) (positiveStateBits (x b).1.2)) := by sorry

theorem tick_run (x : Context L) (b : Bool) :
    ComputesBits (tick L b) (positiveContextBits x) (code (x b).1.1.1) := by sorry

theorem slot_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (slot L b s) (positiveContextBits x) (positiveSlotBits ((x b).1.2 s)) := by sorry

theorem coord_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (coord L b s) (positiveContextBits x) (code ((x b).1.2 s).2.1) := by sorry

theorem moment_run (x : Context L) (b : Bool) (s : Code L) (a : Deg L) :
    ComputesBits (moment L b s a) (positiveContextBits x) (code (((x b).1.2 s).2.2 a)) := by sorry

theorem active_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (active L b s) (positiveContextBits x) (positiveBool ((x b).1.2 s).1) := by sorry

theorem side_print (hL : Fast L') (hb : Fast b') :
    WordPrinted (fun q => side (L' q) (b' q)) := by sorry

theorem lane_print (hL : Fast L') (hb : Fast b') :
    WordPrinted (fun q => lane (L' q) (b' q)) := by sorry

theorem tick_print (hL : Fast L') (hb : Fast b') :
    WordPrinted (fun q => tick (L' q) (b' q)) := by sorry

theorem slot_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => slot (L' q) (b' q) (s' q)) := by sorry

theorem coord_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => coord (L' q) (b' q) (s' q)) := by sorry

theorem moment_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) (ha : Fast (fun q => (a' q).val)) :
    WordPrinted (fun q => moment (L' q) (b' q) (s' q) (a' q)) := by sorry

theorem active_print (hL : Fast L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => active (L' q) (b' q) (s' q)) := by sorry

end PositiveArgs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform modular powering on occupied site coordinates -/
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

namespace PS

def tickMul (n : ℕ) (hw : 0<w) : BinaryMap (n+w) w where
  count := 2+mulFee w
  rows := concatAt 2 firstPair (mulRows (n+w+2) (n+w) w
    (positiveShift (n+w) n (fun i => 0+i) 0) (fun i => n+i))
  out := mulWord (n+w+2) w
  pos := hw
  safe := concat_safe (firstPair_safe _) (mul_safe (by omega)
    (positiveShift_safe (by omega) ((seq_at 0 n).weaken (by omega)) 0 _)
    ((seq_at _ _).weaken (by omega)))
  ready := by rw [← Nat.add_assoc];exact mul_before _ _

theorem tickMul_run (x : BitVec n) (y : BitVec w) (hw : 0<w) :
    ComputesBits (tickMul n hw) (join (code x) (code y)) (code (BitVec.ofNat w x.toNat * y)) := by sorry

theorem tickMul_print (hf : Fast f) (hg : Fast g) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => tickMul (f q) (hw q)) := by sorry

def onePower (L : ℕ) := positiveConst (tick L) (pow_pos L) 1
def tickPower (L j : ℕ) :=
  positiveLoop (onePower L) (fun _ => tickMul (tick L) (pow_pos L)) j

theorem tickPower_run (x : Tick L) (j : ℕ) :
    ComputesBits (tickPower L j) (code x) (code (BitVec.ofNat (positivePowerWidth L) (x.toNat^j))) := by sorry

theorem tickPower_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => tickPower (f q) (g q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Correct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exact CTwoRound kernel on the specified bit tapes -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}

theorem pmProduct_run (hr : 0<r) (Q : CTwoRoundMatrix.Data (Fin r) w) :
    ComputesBits (pmProduct hr w) (pmFour Q)
      (pmBits ((CTwoRound.kernel (Fin r) w).product Q)) := by sorry

theorem pmFinish_run (w L : ℕ) (a b : Fin r) (Q : CTwoRoundMatrix.Last (Fin r) w) :
    ComputesBits (pmFinish w L a b) (pmThree Q)
      (code ((CTwoRound.kernel (Fin r) w).finish L a b Q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Lookup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two scans for the selected content and the number of surviving cells -/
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

def rfLook : WordExpr RfArg := eEq (.var .probe) (.var .prior) * .var .value
def rfPop : WordExpr RfArg := eLess 0 (.var .value)
def rfSelect (V : ℕ → ℕ) (i j : ℕ) : ℤ := if i=j then (V j:ℤ) else 0
def rfCell (V : ℕ → ℕ) (j : ℕ) : ℤ := if V j=0 then 0 else 1

theorem rfSelect_sum (hv : StripColumn n a V) (i : ℕ) :
    ∑ j ∈ Finset.range n,rfSelect V i j = (V i:ℤ) := by sorry

theorem rfCell_sum (V : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n,rfCell V j = (rfCount V n:ℤ) := by sorry

theorem rfLook_value (hw : 0<w) (hi : i<2^(w-1)) (hj : j<2^(w-1)) :
    ExprVal (rfInputs (V j) i j w) rfLook (rfSelect V i j) := by sorry

theorem rfPop_value (hw : 0<w) (i : ℕ) (hx : V j<2^(w-1)) :
    ExprVal (rfInputs (V j) i j w) rfPop (rfCell V j) := by sorry

variable {B : ℕ → ℕ → ℕ}
def rfRead (z : ℕ) (B : ℕ → ℕ → ℕ) (Y : ℕ → ℕ) (j : ℕ) :=
  rfFields (B j) Y (fixedWord z j)

theorem rfRead_safe (hz : z+2≤N) (hB : ∀ j<n, Accepts N w (B j)) (hY : Accepts N w Y) :
    ∀ j<n, ∀ u, Accepts N w (rfRead z B Y j u) := by sorry

theorem rfRead_values (hz : FixedPair v z)
    (hB : ∀ j<n, Stores v (B j) (BitVec.ofNat w (V j))) (hY : Stores v Y (BitVec.ofNat w i)) :
    ∀ j<n, ∀ u, Stores v (rfRead z B Y j u) (rfInputs (V j) i j w u) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Deck
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform preparation of the complete array of site matrices -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

theorem poContext_pos (L : ℕ) : 0 < positiveContextWidth L := by sorry

def poClip (hm : 0<m) (i : ℕ) : Fin m := ⟨min i (m-1),by omega⟩

theorem poClip_val (hm : 0<m) (i : Fin m) : poClip hm i.val = i := by sorry

theorem poClip_fast (hf : Fast f) (he : Fast e) (hm : ∀ q, 0<f q) :
    Fast (fun q => (poClip (hm q) (e q)).val) := by sorry

namespace PositiveWeights
variable (B : PositiveWeights)

def pick (hm : 0<m) (L i : ℕ) : BinaryMap (m*positiveContextWidth L) (positiveOracleWidth L) :=
  (B.oracle L).comp (BinaryMap.entry (poContext_pos L) (poClip hm i))

theorem pick_count (hm : 0<m) (L i : ℕ) : (B.pick hm L i).count = B.fee L := by sorry

def deck (hm : 0<m) (L : ℕ) :
    BinaryMap (m*positiveContextWidth L) (m*positiveOracleWidth L) :=
  BinaryMap.tab (B.pick hm L) (B.fee L) (fun i => (B.pick_count hm L i).le) hm

theorem deck_count (hm : 0<m) (L : ℕ) : (B.deck hm L).count = B.fee L*m := by sorry

theorem pick_run (hm : 0<m) (x : Fin m → Context L) (i : Fin m) :
    ComputesBits (B.pick hm L i.val) (positiveContextsBits x)
      (psData (positiveBandData x) i) := by sorry

theorem deck_run (hm : 0<m) (x : Fin m → Context L) :
    ComputesBits (B.deck hm L) (positiveContextsBits x) (psDeck (positiveBandData x)) := by sorry

theorem pick_print (hf : Fast f) (hl : Small l) (he : Fast e) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => B.pick (hm q) (l q) (e q)) := by sorry

theorem deck_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => B.deck (hm q) (l q)) := by sorry

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One step of the exponentiation ladder, reading the exponent from most to least significant bit. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

theorem bit_room (p b i : ℕ) : span p + (b-1-i) + 1 ≤ span p + b + span p := by sorry

def bit (p b i : ℕ) : BinaryMap (span p+b+span p) 1 :=
  BinaryMap.slice (Nat.succ_pos 0) _ (bit_room p b i)

theorem bit_run (x y : C p) (u : BitVec b) (hi : i<b) :
    ComputesBits (bit p b i) (join (join (code x) (code u)) (code y))
      (positiveBool (u.getLsbD (b-1-i))) := by sorry

def advance (p b i : ℕ) : BinaryMap (span p+b+span p) (span p) :=
  let a := BinaryMap.fst (span_pos p) b
  let f := BinaryMap.fst (Nat.add_pos_left (span_pos p) b) (span p)
  let x := a.comp f
  let y := BinaryMap.snd (span p+b) (span_pos p)
  let yy := (timesC p).comp (y.pair y)
  let yyx := (timesC p).comp (yy.pair x)
  (positiveMux (span_pos p)).comp ((bit p b i).pair (yyx.pair yy))

theorem advance_run (x y : C p) (u : BitVec b) (hi : i<b) :
    ComputesBits (advance p b i) (join (join (code x) (code u)) (code y))
      (code (ElementaryPower.step x y (u.getLsbD (b-1-i)))) := by sorry

def advanceFee (p : ℕ) :=
  let a := (timesC p).count
  0 + ((0+a+0+a)+(0+a)) + 4*span p

theorem advance_count (p b i : ℕ) : (advance p b i).count = advanceFee p := by sorry

theorem advance_cost : IsPolynomial advanceFee := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed-point evaluation of a single bucket -/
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

namespace PositiveFixed

def logMap (L : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  let d := (BinaryMap.snd (widthOf L) (width_pos L)).comp (argPair L)
  (positiveLogMap L).comp d

theorem logMap_run (x : evalInput L) :
    ComputesBits (logMap L) (evalBits x) (code (positiveLogWord L x.2.1)) := by sorry

theorem logMap_print (hL : Small L') : WordPrinted (fun q => logMap (L' q)) := by sorry

def evalMap (L : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  let u := (positiveMul L).comp ((logMap L).pair (unitMap L 0))
  (subMap L).comp (u.pair (rowsMap L))

theorem evalMap_run (x : evalInput L) :
    ComputesBits (evalMap L) (evalBits x) (code (evaluate L x)) := by sorry

theorem evalMap_print (hL : Small L') : WordPrinted (fun q => evalMap (L' q)) := by sorry

theorem evalMap_cost : IsPolynomial (fun L => (evalMap L).count) := by sorry

theorem codes_small (hL : Small L') : Small (fun q => positiveCodes (L' q)) := by sorry

theorem codes_cost : IsPolynomial positiveCodes := by sorry

def slotAt (L i : ℕ) : Code L :=
  positiveCode (L:=L) ⟨min i ((L+1)*3),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem slotAt_fast (hL : Small L') (hi : Fast f) :
    Fast (fun q => (positiveIndex (slotAt (L' q) (f q))).val) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Horner Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform signed extension, transpose, constants and rounded extraction -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform MainShear
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

def widen (hp : 0<p) (hw : 0<w) : BinaryMap p w :=
  BinaryMap.wiring hw (signHigh p id) (signHigh_safe hp (fun _ h => h) w)

theorem widen_run (hp : 0<p) (hw : 0<w) (x : BitVec p) :
    ComputesBits (widen hp hw) (code x) (code (BitVec.ofInt w x.toInt)) := by sorry

theorem widen_print (hf : Fast f) (hg : Fast g) (hp : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => widen (hp a) (hw a)) := by sorry

def extend (hn : 0<n) (hp : 0<p) (hw : 0<w) : BinaryMap (span n p) (span n w) :=
  grid hn (fun i j => (widen hp hw).comp (cell hp i j)) 0 (fun _ _ => le_rfl)

theorem extend_run (hn : 0<n) (hp : 0<p) (hw : 0<w) (x : Words n p) :
    ComputesBits (extend hn hp hw) (table x) (table (ModularProduct.bits w (ModularProduct.signed x))) := by sorry

theorem extend_print (hf : Fast f) (hp : Fast h) (hw : Fast g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a) :
    WordPrinted (fun a => extend (hn a) (h₁ a) (h₂ a)) := by sorry

def transpose (hn : 0<n) (hw : 0<w) : BinaryMap (span n w) (span n w) :=
  grid hn (fun i j => cell hw j i) 0 (fun _ _ => le_rfl)

theorem transpose_run (hn : 0<n) (hw : 0<w) (x : Words n w) :
    ComputesBits (transpose hn hw) (table x) (table (fun i j => x j i)) := by sorry

theorem transpose_print (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    WordPrinted (fun a => transpose (hn a) (hw a)) := by sorry

def fill (hn : 0<n) (hw : 0<w) (m : ℕ) (a : Fin n → Fin n → ℕ) : BinaryMap m (span n w) :=
  grid hn (fun i j => positiveConst m hw (a i j)) 2 (fun _ _ => le_rfl)

theorem fill_run (hn : 0<n) (hw : 0<w) (x : Bits m) (a : Fin n → Fin n → ℕ) :
    ComputesBits (fill hn hw m a) x (table (fun i j => BitVec.ofNat w (a i j))) := by sorry

theorem fill_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a)
    {A : ∀ a, Fin (f a) → Fin (f a) → ℕ}
    (hp : ∀ {a : ℕ → ℕ} {i j : ∀ x, Fin (f (a x))}, Fast a →
      Fast (fun x => (i x).val) → Fast (fun x => (j x).val) → Fast (fun x => A (a x) (i x) (j x))) :
    WordPrinted (fun a => fill (hn a) (hw a) (h a) (A a)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear End Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Row-major physical wires for the occupation and shear arrays -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux BitCircuit ModularProduct
open ShearGatesWords (Block)
open ShearGatesNumbers ShearGatesReference ShearGatesFactors ShearGatesPhysical
open GridTensorCore GridTensor FiniteShears LinearOccupationParallel
open LinearOccupationSort OccupationSigned
open MainShear (table span)
open MainHorner (block)
open NandCompiler (join)

variable {n p q κ : ℕ}

abbrev modes (n : ℕ) := 2*n^2
abbrev controlWidth (n p : ℕ) := MainHorner.size n p
abbrev dataWidth (n q : ℕ) := modes n * (q+q)
abbrev planeSize (n q : ℕ) := controlWidth n q + controlWidth n q
abbrev regSize (n p q : ℕ) := controlWidth n p + planeSize n q

def plane (z : Plane n q) : Bits (planeSize n q) :=
  join (block z.1) (block z.2)

def reg (x : ShearGatesCost.Reg n p q) : Bits (regSize n p q) :=
  join (block x.1) (plane x.2)

def addresses (n : ℕ) : Coordinate n ≃ Fin (n*n) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def order (n : ℕ) : Fin (modes n) ≃ Signals (Fin n) :=
  ((Equiv.sumCongr (addresses n) (addresses n)).trans
    (finSumFinEquiv.trans (finCongr (by simp [modes,two_mul,sq])))).symm

theorem order_left (i : Coordinate n) :
    ((order n).symm (.inl i)).val = i.1.val + n*i.2.val := by sorry

theorem order_right (i : Coordinate n) :
    ((order n).symm (.inr i)).val = n*n+(i.1.val + n*i.2.val) := by sorry

def words (n q : ℕ) : Wires (fun _ : Coordinate n => q) (span n q) :=
  (Equiv.sigmaEquivProd _ _).trans <|
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem words_read (x : Words n q) (i : Coordinate n) :
    read (words n q) (table x) i = code (x i.2 i.1) := by sorry

def blocks (n q : ℕ) : Wires (fun _ : Coordinate n => q+q) (controlWidth n q) :=
  merge (words n q) (words n q)

theorem block_read (x : Block n q) (i : Coordinate n) :
    read (blocks n q) (block x) i =
      pack (flat q q) (code (x.2 i.2 i.1)) (code (x.1 i.2 i.1)) := by sorry

def planes (n q : ℕ) : Wires (fun _ : Signals (Fin n) => q+q) (planeSize n q) :=
  (Equiv.sumSigmaDistrib _).trans
    ((Equiv.sumCongr (blocks n q) (blocks n q)).trans (flat _ _))

theorem left_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (plane z) (Sum.inl i) = read (blocks n q) (block z.1) i := by sorry

theorem right_read (z : Plane n q) (i : Coordinate n) :
    read (planes n q) (plane z) (Sum.inr i) = read (blocks n q) (block z.2) i := by sorry

def route (n q : ℕ) : Fin (dataWidth n q) ≃ Fin (planeSize n q) :=
  (MainCount.array (modes n) (q+q)).symm.trans <|
    (Equiv.sigmaCongr (order n) (fun _ => Equiv.refl _)).trans (planes n q)

def present (z : Plane n q) : Bits (dataWidth n q) := plane z ∘ route n q

theorem read_present (z : Plane n q) (i : Fin (modes n)) :
    read (MainCount.array _ (q+q)) (present z) i = read (planes n q) (plane z) (order n i) := by sorry

def arrange (n p q : ℕ) : Fin (regSize n p q) ≃ Fin (dataWidth n q + controlWidth n p) :=
  (flat (controlWidth n p) (planeSize n q)).symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) (route n q).symm).trans (turn (flat _ _))

theorem aligned (h : Block n p) (z : Plane n q) :
    (pack (flat _ _) (block h) (present z)) ∘ arrange n p q = reg (h,z) := by sorry

def label (u : Levels n) : Labels (modes n) :=
  fun i => BitVec.ofNat (bits (modes n)) (u (order n i))

theorem label_nat (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) (i : Fin (modes n)) :
    (label u i).toNat = u (order n i) := by sorry

theorem label_valid (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2) :
    valid (label u) := by sorry

theorem label_inj (hn : 1 ≤ n) (u v : Levels n) (hu : ∑ i, u i ≤ n^2)
    (hv : ∑ i, v i ≤ n^2) (h : label u = label v) : u = v := by sorry

def out (κ : ℕ) (u : Levels n) : Space (dataWidth n (2*κ)) :=
  MainCount.output κ (label u)

theorem scalar (u : ℕ) (x : Block n q) (i : Coordinate n) :
    signedState q u (read (blocks n q) (block x) i) = CountCells.one u (grid n q x i) := by sorry

theorem output_at (hn : 1 ≤ n) (u : Levels n) (hu : ∑ i, u i ≤ n^2)
    (z : Plane n (2*κ)) :
    out κ u (present z) = ShearCells.amplitude (identify n (2*κ) z)
      (fun p => Shears.array u (ShearTranslation.join p)) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Readout Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signed dyadic approximations in the scalar shear's physical word format. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}

open ShearGatesWords ShearGatesNumbers ShearGatesDigits CountScalar
open ElementaryFixed FiniteShears
open scoped Matrix.Norms.L2Operator
abbrev span (q : ℕ) := 2*q+4
def words (q : ℕ) (j : Fin b) : Block 1 (span q) :=
  (fun _ _ => BitVec.ofInt (span q) (numerator q j false),
   fun _ _ => BitVec.ofInt (span q) (numerator q j true))
def rounded (q : ℕ) (j : Fin b) := decode q (words q j)

theorem span_small (hf : Small f) : Small (fun i => span (f i)) := by sorry

theorem residue_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (im : Bool) :
    Fast (fun i => (BitVec.ofInt (span (f i)) (numerator (f i) (j i) im)).toNat) := by sorry

theorem scalar_error (q : ℕ) (j : Fin b) (im : Bool) :
    |ElementaryFixed.val (p:=q) (BitVec.ofInt (span q) (numerator q j im)) - part (b-j.val-1) im| ≤ 1/2^q := by sorry

theorem words_value (q : ℕ) (j : Fin b) :
    rounded q j = cv (p:=q) ((words q j).1 0 0,(words q j).2 0 0) • (1 : Mat 1) := by sorry

theorem error (q : ℕ) (j : Fin b) :
    ‖rounded q j - op (CountPhase.root j)‖ ≤ Grid.spacing (2^q) ^ 2 := by sorry

end FourierSchur.MainReadout

end
end

-- Main Shear Parallel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Register arrays of a fixed width with a uniform sequence of linear layers -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

structure Row (I : Type) where
  coeff : I → ℤ
  source : I → ℕ

structure RowsFast (D : ℕ → Row I) : Prop where
  coeff : ∀ i, Fast (fun q => (D q).coeff i)
  source : ∀ i, Fast (fun q => (D q).source i)

variable [Fintype I]

def parallel (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) : BinaryMap (m*w) (m*w) :=
  BinaryMap.tab (fun i => lin hm hw (D i).coeff (D i).source) (linearFee (Fintype.card I) w)
    (fun _ => lin_bound ..) hm

def applyRows (hm : 0<m) (D : ℕ → Row I) (X : Bank m w) : Bank m w :=
  fun i => ModularProduct.linear (D i.val).coeff (fun j => X (clip hm ((D i.val).source j)))

theorem parallel_run (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) (X : Bank m w) :
    ComputesBits (parallel hm hw D) (frame X) (frame (applyRows hm D X)) := by sorry

theorem parallel_print (hf : Fast f) (hg : Small g)
    (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) {D : ℕ → ℕ → Row I}
    (hd : RowsFast (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => parallel (hm q) (hw q) (D q)) := by sorry

def roundMap (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) : BinaryMap (m*w+m*w) (m*w) :=
  (parallel hm hw D).comp (BinaryMap.snd (m*w) (Nat.mul_pos hm hw))

theorem roundFee (hm : 0<m) (hw : 0<w) (D : ℕ → Row I) :
    (roundMap hm hw D).count ≤ linearFee (Fintype.card I) w*m := by sorry

def stack (hm : 0<m) (hw : 0<w) (D : ℕ → ℕ → Row I) (k : ℕ) :
    BinaryMap (m*w) (m*w) :=
  (positiveId (Nat.mul_pos hm hw)).fold (fun j => roundMap hm hw (D j))
    (linearFee (Fintype.card I) w*m) k (fun _ => roundFee ..)

noncomputable def iterateRows (hm : 0<m) (D : ℕ → ℕ → Row I) (X : Bank m w) : ℕ → Bank m w
  | 0 => X
  | k+1 => applyRows hm (D k) (iterateRows hm D X k)

theorem stack_run (hm : 0<m) (hw : 0<w) (D : ℕ → ℕ → Row I) (k : ℕ) (X : Bank m w) :
    ComputesBits (stack hm hw D k) (frame X) (frame (iterateRows hm D X k)) := by sorry

theorem stack_print (hf : Fast f) (hg : Small g) (hl : Fast l)
    (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) {D : ℕ → ℕ → ℕ → Row I}
    (hd : RowsFast (fun q : ℕ => D q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2)) :
    BinaryPrinted (fun q => stack (hm q) (hw q) (D q) (l q)) := by sorry

theorem stack_count (hm : 0<m) (hw : 0<w) (D : ℕ → ℕ → Row I) (k : ℕ) :
    (stack hm hw D k).count = (linearFee (Fintype.card I) w*m+4*(m*w))*k := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Elementary Args Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Live nonempty slots, signed grid offsets, and endpoints for each dyadic cell -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (join)
open BitCircuit (code)
open CBuildFixed (p Word evalInput)
open CBuildLists (Context)
open CBuildPower (evalArgs evalZero bottom offset units)
open CFourSlots (Code)
open CFourCoeff (Deg)
open ElementaryFixed (ofNatWord)
open ElementarySize (IsPolynomial const)
open PositiveFixed
open SchurCode (pack)
open scoped Classical
variable {L : ℕ} {L' : ℕ → ℕ} {u' c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveArgs
open EffectiveLibraryBinary (nat_cast int_mul int_sub int_neg)

theorem empty_iff (s : Code L) : s = none ↔ (positiveIndex s).val = (L+1)*3 := by sorry

theorem empty_fast (hL : Fast L') (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    Fast (fun q => decide (s' q = none)) := by sorry

theorem numerator_fast (hL : Small L') :
    Fast (fun q => CBuildPower.numerator (L' q)) := by sorry

theorem offset_fast (hL : Small L') (hc : Fast c') (hb : Fast b') :
    Fast (fun q => (CBuildPower.offset (L' q) (c' q) (b' q)).toNat) := by sorry

end PositiveArgs

def positiveEnabledFee (_ : ℕ) := 2

def positiveEnabled (L : ℕ) (b : Bool) (s : Code L) : BinaryMap (positiveContextWidth L) 1 :=
  if s = none then positiveFlag (positiveContextWidth L) false
  else (PositiveArgs.active L b s).pad 2 (by cases b <;> exact Nat.zero_le _)

theorem positiveEnabled_run (L : ℕ) (b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (positiveEnabled L b s) (positiveContextBits x)
      (fun _ : Fin 1 => if s = none then false else ((x b).1.2 s).1) := by sorry

theorem positiveEnabled_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => positiveEnabled (L' q) (b' q) (s' q)) := by sorry

theorem positiveEnabled_count (L : ℕ) (b : Bool) (s : Code L) :
    (positiveEnabled L b s).count = positiveEnabledFee L := by sorry

theorem positiveEnabled_cost : IsPolynomial positiveEnabledFee := by sorry

def positiveOffsetFee (_ : ℕ) := 2

def positiveOffset (L : ℕ) (c b : Bool) : BinaryMap (positiveContextWidth L) (widthOf L) :=
  constant (positiveContextWidth L) L (CBuildPower.offset L c b)

theorem positiveOffset_run (L : ℕ) (c b : Bool) (x : Context L) :
    ComputesBits (positiveOffset L c b) (positiveContextBits x) (code (CBuildPower.offset L c b)) := by sorry

theorem positiveOffset_print (hL : Small L') (hc : Fast c') (hb : Fast b') :
    WordPrinted (fun q => positiveOffset (L' q) (c' q) (b' q)) := by sorry

theorem positiveOffset_count (L : ℕ) (c b : Bool) :
    (positiveOffset L c b).count = positiveOffsetFee L := by sorry

theorem positiveOffset_cost : IsPolynomial positiveOffsetFee := by sorry

namespace PositiveArgs

def lowerMap (L : ℕ) (b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (widthOf L) :=
  (positiveLift (PS.tick L) L).comp
    (((positiveCellBase L).pad (positiveCellBound L) (positiveCellBase_bound L)).comp
      ((tick L b).pair (coord L b s)))

theorem lowerMap_run (x : Context L) (b : Bool) (s : Code L) :
    ComputesBits (lowerMap L b s) (positiveContextBits x) (code (bottom L s (x b).1)) := by sorry

theorem lift_print {n : ℕ → ℕ} (hn : Fast n) (hL : Small L') :
    WordPrinted (fun q => positiveLift (n q) (L' q)) := by sorry

theorem lowerMap_print (hL : Small L') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => lowerMap (L' q) (b' q) (s' q)) := by sorry

def lowerFee (L : ℕ) := positiveCellBound L+2

theorem lowerMap_count (L : ℕ) (b : Bool) (s : Code L) :
    (lowerMap L b s).count = lowerFee L := by sorry

theorem lowerFee_cost : IsPolynomial lowerFee := by sorry

end PositiveArgs

end FourierSchur.SmallUniform

end
end
