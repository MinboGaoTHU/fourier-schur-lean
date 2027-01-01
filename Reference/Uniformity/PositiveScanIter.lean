import Reference.Uniformity.PositiveScanStep
import Reference.Uniformity.PositiveElementaryValues
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Uniformity.PositiveFixedAtoms
import Reference.Uniformity.PositiveMatrixSign

-- Small Uniform Chronology Positive Scan Iter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Shared applications of uniformly indexed scans and fixed-cost folds -/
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

variable {P : BinaryMap n m} {D : ℕ → BinaryMap n m} {A : ℕ → BinaryMap (n+m) m}
variable {x : Bits n} {u' : ℕ → Bits m}

def positiveTab (D : ℕ → BinaryMap n m) (ht : 0<t)
    (hk : ∀ i, (D i).count≤(D 0).count := by intro; exact le_rfl) :=
  BinaryMap.tab D (D 0).count hk ht

def positiveLoop (P : BinaryMap n m) (A : ℕ → BinaryMap (n+m) m) (t : ℕ)
    (hk : ∀ i, (A i).count≤(A 0).count := by intro; exact le_rfl) :=
  P.fold A (A 0).count t hk

theorem positiveTab_run (ht : 0<t) {Z : Fin t → Bits m}
    (hp : ∀ i : Fin t, ComputesBits (D i.val) x (Z i))
    (hk : ∀ i, (D i).count≤(D 0).count) :
    ComputesBits (positiveTab D ht hk) x (pack Z) := by sorry

theorem positiveLoop_run (hp : ComputesBits P x (u' 0))
    (hd : ∀ i<t, ComputesBits (A i) (join x (u' i)) (u' (i+1)))
    (hk : ∀ i, (A i).count≤(A 0).count) :
    ComputesBits (positiveLoop P A t hk) x (u' t) := by sorry

theorem positiveTab_print {D' : ∀ q, ℕ → BinaryMap (f q) (g q)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (ht : ∀ q, 0<h q)
    (hp : ∀ {a b}, Fast a → Fast b → BinaryPrinted (fun q => D' (a q) (b q)))
    (hk : ∀ q i, (D' q i).count≤(D' q 0).count) :
    BinaryPrinted (fun q => positiveTab (D' q) (ht q) (hk q)) := by sorry

theorem positiveLoop_print {P' : ∀ q, BinaryMap (f q) (g q)}
    {A' : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hp : BinaryPrinted P')
    (hd : ∀ {a b}, Fast a → Fast b → BinaryPrinted (fun q => A' (a q) (b q)))
    (hk : ∀ q i, (A' q i).count≤(A' q 0).count) :
    BinaryPrinted (fun q => positiveLoop (P' q) (A' q) (h q) (hk q)) := by sorry

def positiveAt (hm : 0<m) (ht : 0<t) (i : ℕ) := BinaryMap.entry hm (positiveClamp ht i)

theorem positiveAt_run (hm : 0<m) (ht : 0<t) (i : Fin t) (Z : Fin t → Bits m) :
    ComputesBits (positiveAt hm ht i.val) (pack Z) (Z i) := by sorry

theorem positiveAt_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hm : ∀ q, 0<g q) (ht : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveAt (hm q) (ht q) (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Combine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete arithmetic of C.2 product, on all four matrices -/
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

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}
open CTwoRound (wide)
open CTwoRoundWords (scale State num)
open CTwoRoundMatrix (triple)

variable {P : PMat} {P' : ℕ → PMat}
def pmCFee (r w : ℕ) := pmIFee r w + (pmTripleFee r w + pmTableFee r w)
def pmCBank (n r w : ℕ) := pmTableBank (n+pmIFee r w+pmTripleFee r w) r w
def pmCombine (n z r w : ℕ) (D E F P : PMat) :=
  let a := n+pmIFee r w
  concatAt (pmIFee r w) (pmInverse n z r w D E (fun _ _ _ => z))
    (concatAt (pmTripleFee r w) (pmTriple a z r w F (pmINum n r w) P)
      (pmTable (a+pmTripleFee r w) z r w (pmTripleBank a z r w) (pmIDen n z r w)))

theorem pmCombine_before (n r w : ℕ) :
    PMReady (n+pmCFee r w) r (2*w+4) (pmCBank n r w) := by sorry

theorem pmCombine_safe (hz : z+2≤n)
    (hd : PMReady n r (2*w+4) D) (he : PMReady n r (2*w+4) E)
    (hf : PMReady n r (2*w+4) F) (hp : PMReady n r (2*w+4) P) :
    Live n (pmCFee r w) (pmCombine n z r w D E F P) := by sorry

theorem pmCombine_run (Q : CTwoRoundMatrix.Data (Fin r) w) (hr : 0<r) (hz : FixedPair v z)
    (hd : PMRead v D Q.1) (he : PMRead v E Q.2.1)
    (hf : PMRead v F Q.2.2.1) (hp : PMRead v P Q.2.2.2)
    (hh : Runs n (pmCFee r w) (pmCombine n z r w D E F P) v) :
    PMRead v (pmCBank n r w) (CTwoRound.product Q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed expression for both signed operands, including zero gaps and inactive sites -/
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

inductive RfArg where
  | value | probe | prior

def rfInputs (x y u w : ℕ) : RfArg → BitVec w
  | .value => BitVec.ofNat w x
  | .probe => BitVec.ofNat w y
  | .prior => BitVec.ofNat w u

def rfActive : WordExpr RfArg :=
  eAnd (eLess 0 (.var .value)) (eNot (eEq (.var .value) (.var .probe)))

def rfTop : WordExpr RfArg :=
  .var .prior * ePick rfActive (.var .value - .var .probe + 1) 1

def rfBottom : WordExpr RfArg :=
  ePick rfActive (.var .value - .var .probe) 1

theorem rfTopBottom_value (hw : StripWidth n b w) (x y P : ℕ)
    (hx : x≤2*n) (hy : y≤2*n) :
    exprEval (rfInputs x y P w) rfTop = BitVec.ofInt w ((P:ℤ)*rfNumPart x y) ∧
    exprEval (rfInputs x y P w) rfBottom = BitVec.ofInt w (rfDenPart x y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Adjacent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact binary generation of each off-diagonal block -/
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

variable {i' j' : ℕ → ℕ}

def poAdjacent (L : ℕ) (d : Bool) (i j : ℕ) : poScalar L :=
  if i<3 then poZero L else if j<3 then poZero L
    else if poSide L i=poSide L j ∧ poDegree L i=poDegree L j ∧ poSide L j=d
      then poRoute L (poSide L j) (poSlot L j) (poSlot L i) else poZero L

theorem poAdjacent_run (x : Context L) (d : Bool) (i j : ℕ) :
    ComputesBits (poAdjacent L d i j) (positiveContextBits x) (code
      (CBuildBlocks.nextTo L d x (positiveLane L i) (positiveLane L j))) := by sorry

theorem poAdjacent_cap (B : PositiveWeights) (L : ℕ) (d : Bool) (i j : ℕ) :
    (poAdjacent L d i j).count ≤ B.cap L := by sorry

theorem poAdjacent_print (hl : Fast l) (d : Bool) (hi : Fast i') (hj : Fast j') :
    BinaryPrinted (fun q => poAdjacent (l q) d (i' q) (j' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Unit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact rounded exp(1/2) word is computable in polynomial time using an integer square root. -/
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

open EffectiveLibraryBinary (nat_cast positive posPart)
open A2TM (Ix)

theorem floor_square (x : ℝ) (hx : 0 ≤ x) : ⌊x⌋ = (Nat.sqrt (⌊x^2⌋.toNat) : ℤ) := by sorry

theorem floor_half (p : ℕ) :
    ⌊Real.exp (1/2)*(2:ℝ)^p⌋ =
      (Nat.sqrt (⌊partialE (2*(p*2+1)) * (2:ℝ)^(p*2)⌋.toNat) : ℤ) := by sorry

theorem partialE_exact (hn : Small N) : Exact (fun q => partialE (N q)) := by sorry

theorem unit_fast (hp : Small P) :
    Fast (fun q => (quant (P q) (Real.exp (1/2))).toNat) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Powers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact dyadic powers and binomial terms -/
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

def powerMap (L k : ℕ) : BinaryMap (widthOf L) (widthOf L) :=
  (constant (widthOf L) L (quant (p L) 1)).fold
    (fun _ => positiveMul L) (positiveMul L).count k (fun _ => le_rfl)

theorem powerMap_run (x : Word L) (k : ℕ) :
    ComputesBits (powerMap L k) (code x) (code (CBuildFixed.powerWord L x k)) := by sorry

theorem powerMap_print (hL : Small L') (hk : Fast K') :
    WordPrinted (fun q => powerMap (L' q) (K' q)) := by sorry

def powerFee (L : ℕ) := 2+((positiveMul L).count+4*widthOf L)*CFourNumeric.degree L

theorem powerFee_mono {k : ℕ} (hk : k ≤ CFourNumeric.degree L) :
    (powerMap L k).count ≤ powerFee L := by sorry

theorem powerFee_cost : IsPolynomial powerFee := by sorry

theorem powerFee_fast (hL : Small L') : Fast (fun q => powerFee (L' q)) := by sorry

def negMap (L : ℕ) : BinaryMap (doubleWidth L) (widthOf L) :=
  (subMap L).comp ((constant (doubleWidth L) L 0).pair
    (BinaryMap.fst (width_pos L) (widthOf L)))

def invMap (L : ℕ) : BinaryMap (doubleWidth L) (widthOf L) :=
  (positiveInv L).comp (BinaryMap.snd (widthOf L) (width_pos L))

def monoMap (L k a : ℕ) : BinaryMap (doubleWidth L) (widthOf L) :=
  let u := (powerMap L (k-a)).comp (negMap L)
  let v := constant (doubleWidth L) L (quant (p L) (k.choose a))
  let w := (powerMap L k).comp (invMap L)
  (positiveMul L).comp (((positiveMul L).comp (u.pair v)).pair w)

theorem monoMap_run (x d : Word L) (k a : ℕ) :
    ComputesBits (monoMap L k a) (join (code x) (code d)) (code (monomial L x d k a)) := by sorry

theorem monoMap_print (hL : Small L') (hk : Small K') (ha : Small A') :
    WordPrinted (fun q => monoMap (L' q) (K' q) (A' q)) := by sorry

def monoFee (L : ℕ) :=
  ((negMap L).count+powerFee L+2+(positiveMul L).count) +
    ((invMap L).count+powerFee L) + (positiveMul L).count

theorem monoMap_bound (hk : k ≤ CFourNumeric.degree L) (a : ℕ) :
    (monoMap L k a).count ≤ monoFee L := by sorry

theorem monoFee_cost : IsPolynomial monoFee := by sorry

theorem monoFee_fast (hL : Small L') : Fast (fun q => monoFee (L' q)) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform constants and branch selection -/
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

def positiveBool (b : Bool) : Bits 1 := fun _ => b
def positiveConst (n : ℕ) (hw : 0<w) (k : ℕ) : BinaryMap n w :=
  ⟨2,firstPair,fixedWord n k,hw,firstPair_safe n,fixedWord_safe n k w⟩

theorem positiveConst_run (x : Bits n) (hw : 0<w) (k : ℕ) :
    ComputesBits (positiveConst n hw k) x (code (BitVec.ofNat w k)) := by sorry

theorem positiveConst_print (hf : Fast f) (hg : ∀ q, 0<g q) (hk : Fast h) :
    BinaryPrinted (fun q => positiveConst (f q) (hg q) (h q)) := by sorry

def positiveFlag (n : ℕ) (b : Bool) := positiveConst n (show 0<1 by decide) b.toNat
theorem positiveFlag_run (x : Bits n) (b : Bool) :
    ComputesBits (positiveFlag n b) x (positiveBool b) := by sorry

theorem positiveFlag_print (hf : Fast f) (b : Bool) :
    BinaryPrinted (fun q => positiveFlag (f q) b) := by sorry

def positiveMux (hw : 0<w) : BinaryMap (1+(w+w)) w where
  count := 4*w
  rows := moveRows (1+(w+w)) 0 (fun i => 1+i) (fun i => 1+w+i)
  out := moved (1+(w+w))
  pos := hw
  safe := move_safe ((seq_at 1 w).weaken (by omega)) ((seq_at (1+w) w).weaken (by omega)) (by omega)
  ready := moved_before _ _

theorem positiveMux_run (hw : 0<w) (b : Bool) (x y : Bits w) :
    ComputesBits (positiveMux hw) (join (positiveBool b) (join x y)) (if b then x else y) := by sorry

theorem positiveMux_print (hf : Fast f) (hw : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveMux (hw q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Answer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Terminal probability read at any requested matrix position -/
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

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}
open CTwoRound (wide)
open CTwoRoundWords (scale State num)
open CTwoRoundMatrix (triple)

def pmAFee (r w L : ℕ) := pmIFee r w + pmFinalFee (pmV r w) (12*L+1)
def pmAWord (n r w L : ℕ) := pmFinalWord (n+pmIFee r w) (pmV r w) (12*L+1)
def pmAnswer (n z r w L i j : ℕ) (D E F : PMat) :=
  concatAt (pmIFee r w) (pmInverse n z r w D E F)
    (pmFinal (n+pmIFee r w) z (pmV r w) (12*L+1)
      (pmShift z (pmP r w) w (pmINum n r w i j))
      (pmShift z (pmP r w) 1 (pmIDen n z r w)))

theorem pmAnswer_before (n r w L : ℕ) :
    Accepts (n+pmAFee r w L) (12*L+2) (pmAWord n r w L) := by sorry

theorem pmAnswer_safe (hz : z+2≤n)
    (hd : PMReady n r (2*w+4) D) (he : PMReady n r (2*w+4) E)
    (hf : PMReady n r (2*w+4) F) (L : ℕ) (a b : Fin r) :
    Live n (pmAFee r w L) (pmAnswer n z r w L a.val b.val D E F) := by sorry

theorem pmAnswer_run (Q : CTwoRoundMatrix.Last (Fin r) w) (L : ℕ) (a b : Fin r)
    (hz : FixedPair v z) (hd : PMRead v D Q.1) (he : PMRead v E Q.2.1) (hf : PMRead v F Q.2.2)
    (hh : Runs n (pmAFee r w L) (pmAnswer n z r w L a.val b.val D E F) v) :
    Stores v (pmAWord n r w L) (CTwoRound.finish L a b Q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed NAND sweep for rounded signed products -/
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

variable {B : ℕ → ℕ → ℕ}

def rfUnit (w : ℕ) := exprFee w rfTop+(exprFee w rfBottom+quotientFee w 0)
def rfBase (N w j : ℕ) := N+rfUnit w*j
def rfPart (N z w j : ℕ) :=
  quotientWord (rfBase N w j+exprFee w rfTop+exprFee w rfBottom) z w 0

def rfPort (N z w b j : ℕ) :=
  if j=0 then powerWord z b else rfPart N z w (j-1)

def rfFields (X Y P : ℕ → ℕ) : RfArg → ℕ → ℕ
  | .value => X
  | .probe => Y
  | .prior => P

def rfLayer (N z w b : ℕ) (B : ℕ → ℕ → ℕ) (Y : ℕ → ℕ) (j : ℕ) :=
  let U := rfFields (B j) Y (rfPort N z w b j)
  let u := rfBase N w j
  let m := u+exprFee w rfTop
  concatAt (exprFee w rfTop) (exprRows z w U u rfTop)
    (concatAt (exprFee w rfBottom) (exprRows z w U m rfBottom)
      (quotientRows (m+exprFee w rfBottom) z w 0 (exprPort z w U u rfTop)
        (exprPort z w U m rfBottom)))

def rfRows (N z w b : ℕ) (B : ℕ → ℕ → ℕ) (Y : ℕ → ℕ) :=
  tile (rfUnit w) (rfLayer N z w b B Y)

theorem rfBase_next (N w j : ℕ) :
    rfBase N w (j+1) =
      rfBase N w j+exprFee w rfTop+exprFee w rfBottom+quotientFee w 0 := by sorry

theorem rfPort_before (hz : z+2≤N) (w b j : ℕ) :
    Accepts (rfBase N w j) w (rfPort N z w b j) := by sorry

theorem rfRows_safe (hz : z+2≤N) (hw : 0<w) (b : ℕ)
    (hB : ∀ j<n, Accepts N w (B j)) (hY : Accepts N w Y) :
    Live N (rfUnit w*n) (rfRows N z w b B Y) := by sorry

theorem rfLow_stores {x : BitVec m} (h : Stores v X x) (hw : w≤m) :
    Stores v X (BitVec.ofNat w x.toNat) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact two-level tabulation and padding of all matrix entries -/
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

inductive PositiveBlock
  | diagonal : Option Bool → PositiveBlock
  | edge : Bool → PositiveBlock

def PositiveBlock.values (b : PositiveBlock) (x : Context L) : Lane L → Lane L → Scalar L :=
  match b with
  | .diagonal h => PositiveFixed.home L h x
  | .edge d => CBuildBlocks.nextTo L d x

abbrev poRegister (L : ℕ) := 2*CTwoSystem.precision L+4
abbrev poRowWidth (L : ℕ) := positiveLanes L * poRegister L
abbrev poMatWidth (L : ℕ) := pmWidth (positiveLanes L) (CTwoSystem.precision L)
abbrev positiveOracleWidth (L : ℕ) := psDataWidth (positiveLanes L) (CTwoSystem.precision L)

namespace PositiveWeights
variable (B : PositiveWeights) (b₀ : PositiveBlock)

def entry (b₀ : PositiveBlock) (L i j : ℕ) : BinaryMap (positiveContextWidth L) (poRegister L) :=
  (poPromote L).comp (match b₀ with
    | .diagonal h => B.home L h i j
    | .edge d => poAdjacent L d i j)

theorem entry_cap (L i j : ℕ) : (B.entry b₀ L i j).count ≤ B.cap L+2 := by sorry

theorem entry_run (x : Context L) (i j : Fin (positiveLanes L)) :
    ComputesBits (B.entry b₀ L i.val j.val) (positiveContextBits x)
      (code (PositiveFixed.matrix (b₀.values x) i j)) := by sorry

def row (b₀ : PositiveBlock) (L i : ℕ) : BinaryMap (positiveContextWidth L) (poRowWidth L) :=
  BinaryMap.tab (B.entry b₀ L i) (B.cap L+2) (B.entry_cap b₀ L i) (positiveLanes_pos L)

theorem row_count (L i : ℕ) :
    (B.row b₀ L i).count = (B.cap L+2)*positiveLanes L := by sorry

theorem row_run (x : Context L) (i : Fin (positiveLanes L)) :
    ComputesBits (B.row b₀ L i.val) (positiveContextBits x)
      (pack (fun j => code (PositiveFixed.matrix (b₀.values x) i j))) := by sorry

def matrix (b₀ : PositiveBlock) (L : ℕ) : BinaryMap (positiveContextWidth L) (poMatWidth L) :=
  BinaryMap.tab (B.row b₀ L) ((B.cap L+2)*positiveLanes L)
    (fun _ => le_rfl) (positiveLanes_pos L)

theorem matrix_count (L : ℕ) :
    (B.matrix b₀ L).count = (B.cap L+2)*positiveLanes L*positiveLanes L := by sorry

theorem matrix_run (x : Context L) :
    ComputesBits (B.matrix b₀ L) (positiveContextBits x) (pmBits (PositiveFixed.matrix (b₀.values x))) := by sorry

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Word projections and physical product codes, including the two components of a complex number. -/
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

theorem pair_code {X Y : Type} [BitCircuit.Encoding X] [BitCircuit.Encoding Y] (x : X) (y : Y) :
    code (x,y) = join (code x) (code y) := by sorry

theorem code_joined {X Y : Type} [BitCircuit.Encoding X] [BitCircuit.Encoding Y]
    {x : X} {y : Y} {A : BinaryMap n (width X)} {B : BinaryMap n (width Y)}
    {z : Bits n} (ha : ComputesBits A z (code x)) (hb : ComputesBits B z (code y)) :
    ComputesBits (A.pair B) z (code (x,y)) := by sorry

theorem assemble {x y : W p} {A B : BinaryMap n (widthOf p)}
    {z : Bits n} (ha : ComputesBits A z (code x)) (hb : ComputesBits B z (code y)) :
    ComputesBits (A.pair B) z (code (x,y)) := by sorry

def realMap (p : ℕ) := BinaryMap.fst (width_pos p) (widthOf p)
def imagMap (p : ℕ) := BinaryMap.snd (widthOf p) (width_pos p)

theorem realMap_run (x : C p) : ComputesBits (realMap p) (code x) (code x.1) := by sorry

theorem imagMap_run (x : C p) : ComputesBits (imagMap p) (code x) (code x.2) := by sorry

theorem realMap_print (hp : Small P) : WordPrinted (fun q => realMap (P q)) := by sorry

theorem imagMap_print (hp : Small P) : WordPrinted (fun q => imagMap (P q)) := by sorry

theorem wordMul_word (hp : Small P) : WordPrinted (fun q => wordMul (P q)) := by sorry

def constC (n p : ℕ) (x : C p) := (constant n p x.1).pair (constant n p x.2)

theorem constC_run (z : Bits n) (x : C p) :
    ComputesBits (constC n p x) z (code x) := by sorry

theorem one_print (hn : Fast N) (hp : Small P) :
    WordPrinted (fun q => constC (N q) (P q) (ElementaryPower.one (P q))) := by sorry

theorem unit_print (hn : Fast N) (hp : Small P) :
    WordPrinted (fun q => constC (N q) (P q)
      (LinearOccupationError.round (P q) LinearOccupation.unit)) := by sorry

theorem factor_print (hn : Fast N) (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => constC (N q) (P q)
      (LinearOccupationError.round (P q) (LinearOccupationEval.factor (L q)))) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Raw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Expansion sums and raw coefficients -/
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

def expansionMap (L a : ℕ) : BinaryMap (doubleWidth L) (widthOf L) :=
  sumMap (doubleWidth_pos L) (fun k => monoMap L (min k (CFourNumeric.degree L)) a)
    (monoFee L) (positiveDegrees L) (fun _ => monoMap_bound (min_le_right ..) a)

def expansionFee (L : ℕ) := sumCost L (monoFee L) (positiveDegrees L)

theorem expansionMap_count (L a : ℕ) : (expansionMap L a).count = expansionFee L := by sorry

theorem expansionMap_run (x d : Word L) (a : ℕ) :
    ComputesBits (expansionMap L a) (join (code x) (code d))
      (code (CBuildFixed.expansion L x d a)) := by sorry

theorem expansionMap_print (hL : Small L') (ha : Small A') :
    WordPrinted (fun q => expansionMap (L' q) (A' q)) := by sorry

theorem expansionFee_cost : IsPolynomial expansionFee := by sorry

def rawMap (L : ℕ) (a : Deg L) : BinaryMap (rawWidth L) (widthOf L) :=
  let fg := BinaryMap.fst (width_pos L) (tripleWidth L)
  let rest := BinaryMap.snd (widthOf L) (tripleWidth_pos L)
  let offset := (BinaryMap.fst (width_pos L) (doubleWidth L)).comp rest
  let pair := (BinaryMap.snd (widthOf L) (doubleWidth_pos L)).comp rest
  let inv := (invMap L).comp pair
  let exp := (expansionMap L a.val).comp pair
  let u := (positiveMul L).comp (offset.pair inv)
  let v := (positiveMul L).comp (u.pair exp)
  (positiveMul L).comp (fg.pair v)

theorem rawMap_run (a : Deg L) (x : rawInput L) :
    ComputesBits (rawMap L a) (rawBits x) (code (CBuildFixed.raw L a x)) := by sorry

theorem rawMap_print (hL : Small L') (ha : Fast (fun q => (a' q).val)) :
    WordPrinted (fun q => rawMap (L' q) (a' q)) := by sorry

def rawFee (L : ℕ) :=
  let d := (0+0 : ℕ)
  let v := d+(0+(positiveInv L).count)
  let u := d+v+(positiveMul L).count
  let t := u+(d+expansionFee L)+(positiveMul L).count
  0+t+(positiveMul L).count

theorem rawMap_count (L : ℕ) (a : Deg L) : (rawMap L a).count = rawFee L := by sorry

theorem rawFee_cost : IsPolynomial rawFee := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Choice, conjunction and constant zero registers over shared data -/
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

def positiveChoose (A : BinaryMap n 1) (P Q : BinaryMap n m) : BinaryMap n m :=
  (positiveMux P.pos).comp (A.pair (P.pair Q))

theorem positiveChoose_run {x : Bits n} {y z : Bits m} {b : Bool}
    {A : BinaryMap n 1} {P Q : BinaryMap n m} (ha : ComputesBits A x (positiveBool b))
    (hp : ComputesBits P x y) (hq : ComputesBits Q x z) :
    ComputesBits (positiveChoose A P Q) x (if b then y else z) := by sorry

theorem positiveChoose_print {A : ∀ q, BinaryMap (f q) 1} {P Q : ∀ q, BinaryMap (f q) (g q)}
    (hf : Fast f) (hg : Fast g) (ha : BinaryPrinted A) (hp : BinaryPrinted P) (hq : BinaryPrinted Q) :
    BinaryPrinted (fun q => positiveChoose (A q) (P q) (Q q)) := by sorry

def positiveAnd (A B : BinaryMap n 1) :=
  positiveChoose A B (positiveFlag n false)

theorem positiveAnd_run {x : Bits n} {b c : Bool} {A B : BinaryMap n 1}
    (ha : ComputesBits A x (positiveBool b)) (hb : ComputesBits B x (positiveBool c)) :
    ComputesBits (positiveAnd A B) x (positiveBool (b && c)) := by sorry

theorem positiveAnd_print {A B : ∀ q, BinaryMap (f q) 1} (hf : Fast f)
    (ha : BinaryPrinted A) (hb : BinaryPrinted B) :
    BinaryPrinted (fun q => positiveAnd (A q) (B q)) := by sorry

def positiveId (hn : 0<n) : BinaryMap n n := BinaryMap.wiring hn id (fun _ hi => hi)
theorem positiveId_run (hn : 0<n) (x : Bits n) : ComputesBits (positiveId hn) x x := by sorry

theorem positiveId_print (hn : ∀ q, 0<f q) : BinaryPrinted (fun q => positiveId (hn q)) := by sorry

def positiveZeros (n : ℕ) (hm : 0<m) := positiveConst n hm 0
theorem positiveZeros_run (x : Bits n) (hm : 0<m) {y : Bits m} (hy : ∀ i, y i = false) :
    ComputesBits (positiveZeros n hm) x y := by sorry

theorem positiveZeros_print (hf : Fast f) (hm : ∀ q, 0<g q) :
    BinaryPrinted (fun q => positiveZeros (f q) (hm q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Outputs TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform outputs of both matrix routines, with variable requested coordinates -/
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

variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}
open CTwoRound (wide)
open CTwoRoundWords (scale State num)
open CTwoRoundMatrix (triple)

theorem pmCFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmCFee (f q) (e q)) := by sorry

theorem pmCBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmCBank (l q) (f q) (e q)) := by sorry

theorem pmCombine_fast {P' : ℕ → PMat} (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') (hp : PMFast P') :
    TableRows (fun q => pmCombine (l q) (g q) (f q) (e q) (D' q) (E' q) (F' q) (P' q)) := by sorry

theorem pmPrecision_fast (hu : Fast u) : Fast (fun q => 12*u q+1) := by sorry

theorem pmAFee_fast (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => pmAFee (f q) (e q) (u q)) := by sorry

theorem pmAWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    TableBits (fun q => pmAWord (l q) (f q) (e q) (u q)) := by sorry

theorem pmAnswer_fast {a b : ℕ → ℕ} (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hu : Fast u) (ha : Fast a) (hb : Fast b)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') :
    TableRows (fun q => pmAnswer (l q) (g q) (f q) (e q) (u q) (a q) (b q) (D' q) (E' q) (F' q)) := by sorry

end FourierSchur.SmallUniform

end
end
