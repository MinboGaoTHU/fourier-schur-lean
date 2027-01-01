import Reference.MatrixMultiplication.EndAggregate
import Reference.Uniformity.PositiveFixedValidity
import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.GridOffset
import Reference.Uniformity.BranchBchRate
import Reference.Encodings.RectCreateRoute
import Reference.Uniformity.DenseIOLayoutMap
import Reference.CircuitAssembly.Dyadic
import Reference.Uniformity.PositiveElementaryArgsPorts

-- Small Uniform Chronology Positive Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-size uniform fixed-point weight maps -/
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

def rawArgsMap (L : ℕ) (c b : Bool) (s : Code L) :
    BinaryMap (positiveContextWidth L) (rawWidth L) :=
  let args := (argPair L).comp (positiveEvalArgs L true c b s)
  (positiveBase L c).pair ((positiveOffset L c b).pair args)

def rawArgsFee (L : ℕ) :=
  positiveBaseFee L+(positiveOffsetFee L+(positiveEvalArgsFee L+0))

theorem rawArgsMap_count (L : ℕ) (c b : Bool) (s : Code L) :
    (rawArgsMap L c b s).count = rawArgsFee L := by sorry

theorem rawArgsFee_cost : IsPolynomial rawArgsFee := by sorry

theorem rawArgsMap_run (L : ℕ) (c b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (rawArgsMap L c b s) (positiveContextBits x) (rawBits (argsRaw L c b s x)) := by sorry

theorem rawArgsMap_print (hL : Small L') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => rawArgsMap (L' q) (c' q) (b' q) (s' q)) := by sorry

end PositiveFixed

open PositiveFixed

def positiveCoeff (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    BinaryMap (positiveContextWidth L) (CBuildFixed.w L) :=
  (positiveGridGuard L).comp ((positiveEnabled L b s).pair
    ((rawMap L a).comp (rawArgsMap L c b s)))

def positiveCoeffFee (L : ℕ) :=
  positiveEnabledFee L+(rawArgsFee L+rawFee L)+(positiveGridGuard L).count

theorem positiveCoeff_count (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    (positiveCoeff L c b s a).count = positiveCoeffFee L := by sorry

theorem positiveCoeff_cost : IsPolynomial positiveCoeffFee := by sorry

theorem positiveCoeff_run (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) (x : Context L) :
    ComputesBits (positiveCoeff L c b s a) (positiveContextBits x)
      (code (PositiveFixed.coeff L c b s a x)) := by sorry

theorem positiveCoeff_print (hL : Small L') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) (ha : Fast (fun q => (a' q).val)) :
    BinaryPrinted (fun q => positiveCoeff (L' q) (c' q) (b' q) (s' q) (a' q)) := by sorry

theorem positiveCoeffFee_fast (hL : Small L') : Fast (fun q => positiveCoeffFee (L' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Routes and hit predicates from the same packed input and source slots -/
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

open CBuildScan (route hit)
def inputBits (z : SiteInfo L) (q : SlotState L) := join (positiveSiteBits z) (positiveStateBits q)
def source (L i : ℕ) :=
  (positiveAt (slot_pos L) (codes_pos L) i).comp (BinaryMap.snd (positiveSiteWidth L) (state_pos L))
def current (L : ℕ) := BinaryMap.fst (site_pos L) (positiveStateWidth L)

theorem source_run (z : SiteInfo L) (q : SlotState L) (i : Fin (positiveCodes L)) :
    ComputesBits (source L i.val) (inputBits z q) (positiveSlotBits (q (positiveCode i))) := by sorry

theorem current_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (current L) (inputBits z q) (positiveSiteBits z) := by sorry

def routeOne (L i : ℕ) :=
  (positiveCellTile L).comp (((readTick L).comp (current L)).pair
    ((readTick L).comp ((info L).comp (source L i))))

theorem routeOne_run (z : SiteInfo L) (q : SlotState L) (i : Fin (positiveCodes L)) :
    ComputesBits (routeOne L i.val) (inputBits z q)
      (fun j : Fin (positiveCodes L) => route L (q,z) (positiveCode i) (positiveCode j)) := by sorry

def routeAll (L : ℕ) := positiveTab (routeOne L) (codes_pos L)

theorem routeAll_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (routeAll L) (inputBits z q) (positiveRouteBits (route L (q,z))) := by sorry

def bitRead (hn : 0<n) (t : ℕ) : BinaryMap n 1 :=
  BinaryMap.wiring (Nat.succ_pos 0) (fun _ => (positiveClamp hn t).val)
    (fun _ _ => (positiveClamp hn t).isLt)

theorem bitRead_run (hn : 0<n) (t : Fin n) (x : Bits n) :
    ComputesBits (bitRead hn t.val) x (positiveBool (x t)) := by sorry

def hitOne (L t i : ℕ) :=
  positiveAnd ((live L).comp (source L i))
    ((bitRead (codes_pos L) t).comp (routeOne L i))

theorem hitOne_run (z : SiteInfo L) (q : SlotState L) (t i : Fin (positiveCodes L)) :
    ComputesBits (hitOne L t.val i.val) (inputBits z q)
      (positiveBool (hit L (q,z) (positiveCode t) (positiveCode i))) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matrix selection by the retained forward-sweep bit -/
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

open CTwoBase (diag side)
variable {Q : psBand m r w} {j₀ : Fin m} {V : psM r w} {b₀ : Bool}

def psChooseFee (r w : ℕ) := pmFee r (4*(2*w+4))
def psChosen (n r w i j : ℕ) := moved (pmAt n r (4*(2*w+4)) i j)
def psChoose (n b r w : ℕ) (D E : PMat) :=
  pmGrid r (4*(2*w+4)) (fun i j =>
    moveRows (pmAt n r (4*(2*w+4)) i j) b (D i j) (E i j))

theorem psChoose_before (n r w : ℕ) :
    PMReady (n+psChooseFee r w) r (2*w+4) (psChosen n r w) := by sorry

theorem psChoose_safe (hb : b<n) (hd : PMReady n r (2*w+4) D) (he : PMReady n r (2*w+4) E) :
    Live n (psChooseFee r w) (psChoose n b r w D E) := by sorry

theorem psChoose_run (Q : psBand m r w) (j : Fin m) (hb : v b=b₀)
    (hd : PMRead v D (Q j).2.2.1) (he : PMRead v E (Q j).2.1)
    (hh : Runs n (psChooseFee r w) (psChoose n b r w D E) v) :
    PMRead v (psChosen n r w) (diag Q j (some b₀)) := by sorry

theorem psChoiceWidth_fast (he : Fast e) :
    Fast (fun q => 4*(2*e q+4)) := by sorry

theorem psChooseFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => psChooseFee (f q) (e q)) := by sorry

theorem psChosen_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => psChosen (l q) (f q) (e q)) := by sorry

theorem psChoose_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') :
    TableRows (fun q => psChoose (l q) (g q) (f q) (e q) (D' q) (E' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Judge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The Boolean phase decision on the same physical tape as the product scan -/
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

variable {B : ℕ → ℕ → ℕ} {I J T F : ℕ → ℕ}

def rfExamFields (N z w n b p : ℕ) (J T F : ℕ → ℕ) : RfExam → ℕ → ℕ
  | .probe => rfProbe N z w n
  | .prior => rfAmount N z w n b
  | .count => rfSize N z w n
  | .base => powerWord z b
  | .register => J
  | .trial => T
  | .limit => powerWord z p
  | .coin => F

def rfTestPrice (n w : ℕ) := rfMeterFee n w+exprFee w rfFlag
def rfTestRows (N z w n b p : ℕ) (B : ℕ → ℕ → ℕ) (I J T F : ℕ → ℕ) :=
  concatAt (rfMeterFee n w) (rfMeter N z w n b B I)
    (exprRows z w (rfExamFields N z w n b p J T F) (rfFinal N w n) rfFlag)
def rfTestOutput (N z w n b p : ℕ) (J T F : ℕ → ℕ) :=
  exprPort z w (rfExamFields N z w n b p J T F) (rfFinal N w n) rfFlag 0

theorem rfExamFields_ready (hz : z+2≤N) (hJ : Accepts N w J)
    (hT : Accepts N w T) (hF : Accepts N w F) (n b p : ℕ) :
    ∀ r, Accepts (rfFinal N w n) w (rfExamFields N z w n b p J T F r) := by sorry

theorem rfTest_safe (hz : z+2≤N) (hw : 0<w)
    (hB : ∀ j<n, Accepts N w (B j)) (hI : Accepts N w I)
    (hJ : Accepts N w J) (hT : Accepts N w T) (hF : Accepts N w F) (b p : ℕ) :
    Live N (rfTestPrice n w) (rfTestRows N z w n b p B I J T F) ∧
    rfTestOutput N z w n b p J T F < N+rfTestPrice n w := by sorry

theorem rfTest_run (hv : StripColumn n a V) (hz : FixedPair v z)
    (hi : i<2^a) (hj : j<2^a) (ht : t<2^p) (f : Bool)
    (hB : ∀ r<n, Stores v (B r) (BitVec.ofNat (rfWidth a b p) (V r)))
    (hI : Stores v I (BitVec.ofNat (rfWidth a b p) i))
    (hJ : Stores v J (BitVec.ofNat (rfWidth a b p) j))
    (hT : Stores v T (BitVec.ofNat (rfWidth a b p) t))
    (hF : Stores v F (BitVec.ofNat (rfWidth a b p) (if f then 1 else 0)))
    (hr : Runs N (rfTestPrice n (rfWidth a b p))
      (rfTestRows N z (rfWidth a b p) n b p B I J T F) v) :
    v (rfTestOutput N z (rfWidth a b p) n b p J T F)=rfBit V n b p i j t f := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Contiguous payload and row registers for the two tensor shuffles -/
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

abbrev mbInput (l a : ℕ) := digitLength l a + digitLength l (a+1)
abbrev mbOutput (l a : ℕ) := digitLength l ((a+1)*a)

def mbRow (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) : Bits (mbInput l a) :=
  join (code (Packed.mk y)) (code (Packed.mk u))

def mbSorted (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :=
  Coset.move (Coset.sorter u) y
def mbUndo (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :=
  Coset.move (Coset.sorter u)⁻¹ y

theorem mbCancel (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :
    mbSorted (mbUndo y u) u = y := by sorry

def mbY (a : ℕ) := wordAt 0 (bits a)
def mbW (l a : ℕ) := wordAt (0+digitLength l a) (bits (a+1))

theorem mbY_ready (l a : ℕ) : Available (mbInput l a) l (bits a) (mbY a) := by sorry

theorem mbW_ready (l a : ℕ) : Available (mbInput l a) l (bits (a+1)) (mbW l a) := by sorry

theorem mbRow_read (h : AtBits v 0 (mbRow y u₀)) :
    storesLetters v (mbY a) y ∧ storesLetters v (mbW l a) u₀ := by sorry

theorem mbY_word (h : storesLetters v A y) :
    WordBank v A (fun i => LabelRank.letter (y i)) := by sorry

theorem mbY_letter {σ : Equiv.Perm (Fin l)}
    (h : WordBank v A ((fun i => LabelRank.letter (y i)) ∘ σ)) :
    storesLetters v A (y ∘ σ) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Joiner Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent reversal of an arbitrary compact decoding block -/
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
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Tableaux (SchurLabel SYT)
open SchurBack (UnitInput)
open GateBounds (load)
variable {δ η : ℝ} {R : BlockFlow N} {C : Circuit N} {F₀ : Circuit (W n+a)}
variable {n' d' q' a' N' : ℕ → ℕ}

abbrev JoinerColumns (n d : ℕ) (R : BlockFlow N) : Prop :=
  ∀ l : SchurLabel n d, R.step (basisPad N (SchurCode.output l))
    (∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
      basisPad N (decodeSrcBit l T))

def joinerInput (x : UnitInput n d) : Space (SchurCode.wires n d) :=
  load (SchurCode.code n d).input x.val
def joinerOutput (x : UnitInput n d) : Space (SchurCode.wires n d) :=
  load (SchurCode.code n d).output (Canonical.transform x.val)

theorem joinerOutput_expansion (x : UnitInput n d) :
    joinerOutput x = ∑ l, Canonical.transform x.val l • ket (SchurCode.output l) := by sorry

theorem joinerOutput_norm (x : UnitInput n d) : ‖joinerOutput x‖ = 1 := by sorry

theorem joinerBack_step (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (he : JoinerColumns n d R) (x : UnitInput n d) :
    R.step (ReachPad ha (joinerOutput x)) (ReachPad hb (packedMiddleOutput x)) := by sorry

theorem joinerBack_run (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R) (x : UnitInput n d) :
    ‖run (dagger C) (ReachPad hb (packedMiddleOutput x)) -
      ReachPad ha (joinerOutput x)‖ ≤ η := by sorry

theorem joinerFourier_nonneg (hf : Krovi.Fourier n a F₀ δ) : 0≤δ := by sorry

theorem joinerWiden {x : Space n} {y : Space m} (ha : n≤N) (hb : m≤N) (h : N≤k)
    (hc : ‖run C (ReachPad ha x) - ReachPad hb y‖ ≤ δ) :
    ‖run (widen h C) (ReachPad (ha.trans h) x) - ReachPad (hb.trans h) y‖ ≤ δ := by sorry

theorem joinerAppend {A B : Circuit N} {x y z : Space N}
    (ha : ‖run A x - y‖ ≤ δ) (hb : ‖run B y - z‖ ≤ η) :
    ‖run (A++B) x - z‖ ≤ δ+η := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # No cross-talk between distinct input words -/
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
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitCoin (join_eq)
variable {x u : BitVec w} {t : Word p} {f c : Bool} {v : ℕ → Bool}

theorem pcBits_surj (u : Bits w) : ∃ x : BitVec w, code x = u := by sorry

theorem pcLabel_eq (x u : BitVec w) (f g : Bool) :
    pcLabel x f = pcLabel u g ↔ x=u ∧ f=g := by sorry

theorem pcLabel_surj (u : Bits (w+1)) : ∃ x : BitVec w, ∃ f, pcLabel x f = u := by sorry

theorem pcStart_run (x : BitVec w) :
    run (carry w (BinaryQFT.transform 1)) (ket (join (code x) (zeros 1))) =
      drawScale 1 • ∑ f : Bool, ket (pcLabel x f) := by sorry

theorem pcStart_entry (x u : BitVec w) (f : Bool) :
    run (carry w (BinaryQFT.transform 1)) (ket (join (code x) (zeros 1))) (pcLabel u f) =
      if u=x then drawScale 1 else 0 := by sorry

def pcRate (x : BitVec w) (f : Bool) (p : ℕ) := pcRad x f p * (Real.sqrt 2)⁻¹

theorem pcWave_entry (x u : BitVec w) (f : Bool) (p : ℕ) :
    ⟪basisPad (pcRoom w p) (pcLabel u f),run (pcWave w p)
      (basisPad (pcRoom w p) (code x))⟫_ℂ =
    if u=x then (pcRate x f p:ℂ) else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The input layout uses the prescribed pair code for the two coordinates, the label and the three retained auxiliary words. -/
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

abbrev lengthIn (n b p : ℕ) := n+n + (b+(widthOf p + span p))

theorem lengthIn_fast (hn : Fast N) (hb : Fast B) (hp : Small P) :
    Fast (fun q => lengthIn (N q) (B q) (P q)) := by sorry

theorem fields {z : Input n b p} {v : ℕ → Bool} (h : AtBits v 0 (code z)) :
    AtBits v 0 (code z.1.1) ∧ AtBits v n (code z.1.2) ∧
    AtBits v (n+n) (code z.2.1) ∧ AtBits v (n+n+b) (code z.2.2.1) ∧
    AtBits v (n+n+b+widthOf p) (code z.2.2.2) := by sorry

theorem x_room (n b p : ℕ) : 0+n ≤ lengthIn n b p := by sorry

theorem y_room (n b p : ℕ) : n+n ≤ lengthIn n b p := by sorry

theorem u_room (n b p : ℕ) : n+n+b ≤ lengthIn n b p := by sorry

theorem s_room (n b p : ℕ) : n+n+b+widthOf p ≤ lengthIn n b p := by sorry

theorem g_room (n b p : ℕ) : n+n+b+widthOf p+span p ≤ lengthIn n b p := by sorry

def coords (n b p : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  (embed (digitMap n p) 0 (x_room n b p)).pair (embed (digitMap n p) n (y_room n b p))

theorem coords_run (z : Input n b p) :
    ComputesBits (coords n b p) (code z) (code (LinearOccupationDAG.digits p z.1)) := by sorry

theorem coords_print (hn : Small N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => coords (N q) (B q) (P q)) := by sorry

def digitFee (p : ℕ) := 4+(addMap p).count+2+(subMap p).count

theorem digitFee_cost : IsPolynomial digitFee := by sorry

theorem coords_count (n b p : ℕ) : (coords n b p).count = digitFee p+digitFee p := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printed turned controls, odd grid centers and rounded displacements -/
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

def turnMap (hn : 0<n) (hw : 0<w) (t : Bool) : BinaryMap (size n w) (size n w) :=
  let hs := sp hn hw
  if t then duo hs hs (transpose hn hw) (transpose hn hw)
  else duo hs hs (minus hn hw) (positiveId hs)

theorem turnMap_run (hn : 0<n) (hw : 0<w) (t : Bool) (x : Block n w) :
    ComputesBits (turnMap hn hw t) (block x) (block (pack w (turned t (read x)))) := by sorry

theorem turnMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (t : Bool) :
    WordPrinted (fun a => turnMap (hn a) (hw a) t) := by sorry

def center (hn : 0<n) (hq : 0<q) (hw : 0<w) : BinaryMap (size n q) (size n w) :=
  let X := duo (sp hn hq) (sp hn hq) (extend hn hq hw) (extend hn hq hw)
  let O := fill hn hw (size n q) (fun _ _ => 1)
  let A := vector .plus hn hw
  A.comp ((A.comp (X.pair X)).pair (O.pair O))

theorem offset_pack (n w : ℕ) : pack w (offset n) =
    ((fun _ _ => BitVec.ofNat w 1),(fun _ _ => BitVec.ofNat w 1)) := by sorry

theorem extended_run (hn : 0<n) (hq : 0<q) (hw : 0<w) (x : Block n q) :
    ComputesBits (duo (sp hn hq) (sp hn hq) (extend hn hq hw) (extend hn hq hw))
      (block x) (block (pack w (read x))) := by sorry

theorem center_run (hn : 0<n) (hq : 0<q) (hw : 0<w) (x : Block n q) :
    ComputesBits (center hn hq hw) (block x) (block (pack w (oddTable x))) := by sorry

theorem center_print (hf : Fast f) (hq : Fast h) (hw : Fast g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a) :
    WordPrinted (fun a => center (hn a) (h₁ a) (h₂ a)) := by sorry

def shift (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    BinaryMap (size n w + size n q) (size n q) :=
  let A := trim hn hw hq hb
  (duo (sp hn hw) (sp hn hw) A A).comp ((mult F hn hw).comp
    (duo (sz hn hw) (sz hn hq) (turnMap hn hw t) (center hn hq hw)))

theorem shift_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (a : Block n w) (x : Block n q) :
    ComputesBits (shift F hn hw hq hb t) (join (block a) (block x)) (block (shiftWords w b t a x)) := by sorry

theorem shift_print (F : Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    WordPrinted (fun a => shift F (hn a) (hw a) (hq a) (hb a) t) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear End Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent occupation preparation on the physical packed arrays -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux Finset CountLayout
open ExactThree (zeroBits ket ket_norm)
open ShearGatesWords (Block)
open ShearGatesReference (Levels)
open ShearEndLayout
open MainHorner (block)
open ShearGatesTensor (Joint)
open ShearGatesDecode (lift)
open scoped Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p κ t a : ℕ} {δ : ℝ}

theorem start_norm (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (x : Levels n → ℂ) :
    ‖start κ t s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 := by sorry

def registered (κ t a : ℕ) (s : Finset (Levels n))
    (μ : R → Block n p → ℂ) (x : R → Block n p → Levels n → ℂ) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => clean _ a (register κ t s (μ r) (x r)))

theorem norm_one (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖registered κ t a s μ x‖ = 1 := by sorry

def activeLayout (n p κ t a : ℕ) :
    Layout (widthAll n p κ t + a) (regSize n p (2*κ)) (t + B (modes n) + a) :=
  logical (d:=N (modes n) κ) (w:=controlWidth n p) (arrange n p (2*κ)) t (B (modes n)) a

def staged (n p κ t a : ℕ) (v : R → Space (regSize n p (2*κ))) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => embed (activeLayout n p κ t a) (v r))

def prepareGate (n p κ t a : ℕ) (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t + a) :=
  insert (d:=N (modes n) κ) (t:=t) (b:=B (modes n)) (controlWidth n p) a J

theorem prepare_cost (J : Circuit (SumWidth n κ t)) :
    (prepareGate n p κ t a J).length = J.length := by sorry

theorem preparation (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (J : Circuit (SumWidth n κ t)) (hJ : Tested (κ:=κ) (t:=t) s δ J) (hδ : 0 ≤ δ)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖lift (prepareGate n p κ t a J) (registered κ t a s μ x) -
      staged n p κ t a (prepared (2*κ) s μ x)‖ ≤ δ := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Zero padding and signed extension into the root board -/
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

def port (n p i j u : ℕ) := p*(n*i+j)+u

theorem port_bound {i j : ℕ} (hi : i<n) (hj : j<n) (p : ℕ) :
    Accepts (span n p+2) p (port n p i j) := by sorry

theorem port_read (X : Words n p) {V : ℕ → Bool} (ha : AtBits V 0 (table X))
    (i j : Fin n) :
    Stores V (port n p i.val j.val) (X i j) := by sorry

def padPort (n p i j : ℕ) (u : ℕ) :=
  if i<n then if j<n then signHigh p (port n p i j) u else span n p else span n p

def padCell (n : ℕ) (hp : 0<p) (hw : 0<w) (i j : ℕ) : BinaryMap (span n p) w where
  count := 2
  rows := firstPair
  out := padPort n p i j
  pos := hw
  safe := firstPair_safe _
  ready := by
    intro u hu
    unfold padPort
    split
    · rename_i hi
      split
      · rename_i hj
        exact signHigh_safe hp (port_bound hi hj p) w u hu
      · omega
    · omega

def extendCell (w : ℕ) (X : Words n p) (i j : ℕ) : BitVec w :=
  if hi : i<n then if hj : j<n then (X ⟨i,hi⟩ ⟨j,hj⟩).signExtend w else 0 else 0

theorem padCell_run (hp : 0<p) (hw : 0<w) (X : Words n p) (i j : ℕ) :
    ComputesBits (padCell n hp hw i j) (table X) (code (extendCell w X i j)) := by sorry

theorem padCell_print (hf : Fast f) (he : Fast e) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q)
    (hi : Fast h) (hj : Fast l) :
    BinaryPrinted (fun q => padCell (f q) (hp q) (hw q) (h q) (l q)) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Oracle Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unconditional uniform generation of the five band matrices and the whole deck -/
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

def positiveWeights : PositiveWeights where
  base := positiveBase
  coeff := positiveCoeff
  base_eval x c := positiveBase_run _ c x
  coeff_eval x c b s a := positiveCoeff_run _ c b s a x
  base_print := positiveBase_print
  coeff_print := positiveCoeff_print
  base_count L c := (positiveBase_count L c).trans (positiveBase_count L false).symm
  coeff_count L c b s a := (positiveCoeff_count L c b s a).trans
    (positiveCoeff_count L false false none 0).symm
  base_poly := positiveBase_cost
  coeff_poly := by
    simp only [positiveCoeff_count]
    exact positiveCoeff_cost

def positiveOracle (L : ℕ) : BinaryMap (positiveContextWidth L) (positiveOracleWidth L) :=
  positiveWeights.oracle L

def positiveOracleFee : ℕ → ℕ := positiveWeights.fee

theorem positiveOracle_run (x : Context L) :
    ComputesBits (positiveOracle L) (positiveContextBits x) (positiveOracleBits x) := by sorry

theorem positiveOracle_print (hl : Small l) :
    BinaryPrinted (fun q => positiveOracle (l q)) := by sorry

theorem positiveOracle_count (L : ℕ) : (positiveOracle L).count = positiveOracleFee L := by sorry

theorem positiveOracle_cost : ElementarySize.IsPolynomial positiveOracleFee := by sorry

theorem positiveOracleFee_fast (hl : Small l) : Fast (fun q => positiveOracleFee (l q)) := by sorry

def positiveDeck (hm : 0<m) (L : ℕ) :
    BinaryMap (m*positiveContextWidth L) (m*positiveOracleWidth L) :=
  positiveWeights.deck hm L

theorem positiveDeck_count (hm : 0<m) (L : ℕ) :
    (positiveDeck hm L).count = positiveOracleFee L*m := by sorry

theorem positiveDeck_run (hm : 0<m) (x : Fin m → Context L) :
    ComputesBits (positiveDeck hm L) (positiveContextsBits x) (psDeck (positiveBandData x)) := by sorry

theorem positiveDeck_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveDeck (hm q) (l q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Route TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform row and column access to the dyadic route matrix -/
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

theorem current_print (f : ℕ → ℕ) : BinaryPrinted (fun q => current (f q)) := by sorry

theorem source_print (hf : Fast f) (hi : Fast h) :
    BinaryPrinted (fun q => source (f q) (h q)) := by sorry

theorem routeOne_print (hf : Fast f) (hi : Fast h) :
    BinaryPrinted (fun q => routeOne (f q) (h q)) := by sorry

theorem routeAll_print (hf : Fast f) : BinaryPrinted (fun q => routeAll (f q)) := by sorry

theorem bitRead_print (hf : Fast f) (ht : Fast g) (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => bitRead (hn q) (g q)) := by sorry

theorem hitOne_print (hf : Fast f) (ht : Fast g) (hi : Fast h) :
    BinaryPrinted (fun q => hitOne (f q) (g q) (h q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end
