import FourierSchur.MatrixMultiplication.EndAggregate
import FourierSchur.Uniformity.PositiveFixedValidity
import FourierSchur.Uniformity.PositiveMatrixSign
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Uniformity.DenseIOLayoutMap
import FourierSchur.CircuitAssembly.Dyadic
import FourierSchur.Uniformity.PositiveElementaryArgsPorts

-- Small Uniform Chronology Positive Fixed
section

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
    (rawArgsMap L c b s).count = rawArgsFee L := by
  change (positiveBase L c).count+((positiveOffset L c b).count+
    ((positiveEvalArgs L true c b s).count+0)) = _
  rw [positiveBase_count,positiveOffset_count,positiveEvalArgs_count]
  rfl

theorem rawArgsFee_cost : IsPolynomial rawArgsFee :=
  positiveBase_cost.add (positiveOffset_cost.add (positiveEvalArgs_cost.add (const 0)))

theorem rawArgsMap_run (L : ℕ) (c b : Bool) (s : Code L) (x : Context L) :
    ComputesBits (rawArgsMap L c b s) (positiveContextBits x) (rawBits (argsRaw L c b s x)) :=
  (positiveBase_run L c x).pair ((positiveOffset_run L c b x).pair
    ((argPair_run (CBuildPower.evalArgs L c b s (x b).1)).comp
      (positiveEvalArgs_run L true c b s x)))

theorem rawArgsMap_print (hL : Small L') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    WordPrinted (fun q => rawArgsMap (L' q) (c' q) (b' q) (s' q)) := by
  have hu : WordPrinted (fun q => positiveBase (L' q) (c' q)) :=
    ⟨PS.context_fast hL.binary,(width_small hL).binary,positiveBase_print hL hc⟩
  exact hu.pair ((positiveOffset_print hL hc hb).pair
    ((argPair_print hL).comp (positiveEvalArgs_print hL (fast_const true) hc hb hs)))

end PositiveFixed

open PositiveFixed

def positiveCoeff (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    BinaryMap (positiveContextWidth L) (CBuildFixed.w L) :=
  (positiveGridGuard L).comp ((positiveEnabled L b s).pair
    ((rawMap L a).comp (rawArgsMap L c b s)))

def positiveCoeffFee (L : ℕ) :=
  positiveEnabledFee L+(rawArgsFee L+rawFee L)+(positiveGridGuard L).count

theorem positiveCoeff_count (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) :
    (positiveCoeff L c b s a).count = positiveCoeffFee L := by
  change (positiveEnabled L b s).count+
    ((rawArgsMap L c b s).count+(rawMap L a).count)+(positiveGridGuard L).count = _
  rw [positiveEnabled_count,rawArgsMap_count,rawMap_count]
  rfl

theorem positiveCoeff_cost : IsPolynomial positiveCoeffFee :=
  (positiveEnabled_cost.add (rawArgsFee_cost.add rawFee_cost)).add positiveGridGuard_cost

theorem positiveCoeff_run (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) (x : Context L) :
    ComputesBits (positiveCoeff L c b s a) (positiveContextBits x)
      (code (PositiveFixed.coeff L c b s a x)) := by
  have hu := (rawMap_run a (argsRaw L c b s x)).comp (rawArgsMap_run L c b s x)
  let e := if s = none then false else ((x b).1.2 s).1
  have he : PositiveFixed.coeff L c b s a x =
      if e then CBuildFixed.raw L a (argsRaw L c b s x) else 0 := by
    by_cases h : s = none <;> simp only [PositiveFixed.coeff,e,h,if_true,if_false,Bool.false_eq_true]
  rw [he]
  exact (positiveGridGuard_run L e _).comp ((positiveEnabled_run L b s x).pair hu)

theorem positiveCoeff_print (hL : Small L') (hc : Fast c') (hb : Fast b')
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) (ha : Fast (fun q => (a' q).val)) :
    BinaryPrinted (fun q => positiveCoeff (L' q) (c' q) (b' q) (s' q) (a' q)) := by
  have hu := (rawMap_print hL ha).comp (rawArgsMap_print hL hc hb hs)
  have h := (positiveEnabled_print hL hb hs).pair hu
  exact (positiveGridGuard_print hL).comp h.printed h.input h.output

theorem positiveCoeffFee_fast (hL : Small L') : Fast (fun q => positiveCoeffFee (L' q)) := by
  have hs : Fast (fun q => (positiveIndex (L:=L' q) none).val) :=
    nprod (nplus hL.binary (fast_const 1)) (fast_const 3)
  have ha : Fast (fun q => (CBuildFixed.index (L' q) 0).val) :=
    PositiveFixed.min_fast (fast_const 0) (degree_small hL).binary
  have hh := (positiveCoeff_print (s':=fun _ => none) (a':=fun q => CBuildFixed.index (L' q) 0)
    hL (fast_const false) (fast_const false) hs ha).count
  simpa only [positiveCoeff_count] using hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Route
section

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
    ComputesBits (source L i.val) (inputBits z q) (positiveSlotBits (q (positiveCode i))) :=
  (positiveAt_run (slot_pos L) (codes_pos L) i
    (fun j => positiveSlotBits (q (positiveCode j)))).comp
      (ComputesBits.snd (state_pos L) (positiveSiteBits z) (positiveStateBits q))

theorem current_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (current L) (inputBits z q) (positiveSiteBits z) := ComputesBits.fst _ _ _

def routeOne (L i : ℕ) :=
  (positiveCellTile L).comp (((readTick L).comp (current L)).pair
    ((readTick L).comp ((info L).comp (source L i))))

theorem routeOne_run (z : SiteInfo L) (q : SlotState L) (i : Fin (positiveCodes L)) :
    ComputesBits (routeOne L i.val) (inputBits z q)
      (fun j : Fin (positiveCodes L) => route L (q,z) (positiveCode i) (positiveCode j)) :=
  (positiveCellTile_run z.1 (q (positiveCode i)).2.1).comp
    (((readTick_run z).comp (current_run z q)).pair ((readTick_run _).comp
      ((info_run _).comp (source_run z q i))))

def routeAll (L : ℕ) := positiveTab (routeOne L) (codes_pos L)

theorem routeAll_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (routeAll L) (inputBits z q) (positiveRouteBits (route L (q,z))) :=
  positiveTab_run _ (routeOne_run z q) _

def bitRead (hn : 0<n) (t : ℕ) : BinaryMap n 1 :=
  BinaryMap.wiring (Nat.succ_pos 0) (fun _ => (positiveClamp hn t).val)
    (fun _ _ => (positiveClamp hn t).isLt)

theorem bitRead_run (hn : 0<n) (t : Fin n) (x : Bits n) :
    ComputesBits (bitRead hn t.val) x (positiveBool (x t)) := by
  apply ComputesBits.wiring
  intro i
  change x (positiveClamp hn t.val) = x t
  rw [positiveClamp_eq]

def hitOne (L t i : ℕ) :=
  positiveAnd ((live L).comp (source L i))
    ((bitRead (codes_pos L) t).comp (routeOne L i))

theorem hitOne_run (z : SiteInfo L) (q : SlotState L) (t i : Fin (positiveCodes L)) :
    ComputesBits (hitOne L t.val i.val) (inputBits z q)
      (positiveBool (hit L (q,z) (positiveCode t) (positiveCode i))) := by
  exact positiveAnd_run ((live_run _).comp (source_run z q i))
    ((bitRead_run (codes_pos L) t _).comp (routeOne_run z q i))

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Choice
section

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
    PMReady (n+psChooseFee r w) r (2*w+4) (psChosen n r w) :=
  pmGrid_before (fun _ _ _ _ => moved_before _ _)

theorem psChoose_safe (hb : b<n) (hd : PMReady n r (2*w+4) D) (he : PMReady n r (2*w+4) E) :
    Live n (psChooseFee r w) (psChoose n b r w D E) := by
  apply pmGrid_safe
  intro i hi j hj
  have hp := pmAt_le n r (4*(2*w+4)) i j
  exact move_safe ((hd i hi j hj).weaken hp) ((he i hi j hj).weaken hp) (hb.trans_le hp)

theorem psChoose_run (Q : psBand m r w) (j : Fin m) (hb : v b=b₀)
    (hd : PMRead v D (Q j).2.2.1) (he : PMRead v E (Q j).2.1)
    (hh : Runs n (psChooseFee r w) (psChoose n b r w D E) v) :
    PMRead v (psChosen n r w) (diag Q j (some b₀)) := by
  intro i k
  have ht := move_stores (pmGrid_run hh i k) (hd i k) (he i k)
  cases b₀ <;> simp only [hb,Bool.false_eq_true,if_false,if_true] at ht <;> exact ht

theorem psChoiceWidth_fast (he : Fast e) :
    Fast (fun q => 4*(2*e q+4)) := nprod (fast_const 4) (pmWordWidth_fast he)

theorem psChooseFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => psChooseFee (f q) (e q)) := pmFee_fast hf (psChoiceWidth_fast he)

theorem psChosen_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => psChosen (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb => moved_fast (pmAt_fast hl hf (psChoiceWidth_fast he) hi hj) hb

theorem psChoose_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') :
    TableRows (fun q => psChoose (l q) (g q) (f q) (e q) (D' q) (E' q)) := by
  intro t ht
  apply pmGrid_fast hf (psChoiceWidth_fast he) _ ht
  intro i j hi hj b hb
  exact move_fast (pmAt_fast hl hf (psChoiceWidth_fast he) hi hj) hg (hd hi hj) (hx hi hj) hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Judge
section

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
    ∀ r, Accepts (rfFinal N w n) w (rfExamFields N z w n b p J T F r) := by
  have hl : N≤rfFinal N w n := (rfMeter_end N n w) ▸ Nat.le_add_right _ _
  obtain ⟨h₁,h₂,h₃⟩ := rfMeter_ready hz n w b
  intro r
  cases r
  · exact h₁
  · exact h₃
  · exact h₂
  · exact power_safe (hz.trans hl) _ _
  · exact hJ.weaken hl
  · exact hT.weaken hl
  · exact power_safe (hz.trans hl) _ _
  · exact hF.weaken hl

theorem rfTest_safe (hz : z+2≤N) (hw : 0<w)
    (hB : ∀ j<n, Accepts N w (B j)) (hI : Accepts N w I)
    (hJ : Accepts N w J) (hT : Accepts N w T) (hF : Accepts N w F) (b p : ℕ) :
    Live N (rfTestPrice n w) (rfTestRows N z w n b p B I J T F) ∧
    rfTestOutput N z w n b p J T F < N+rfTestPrice n w := by
  have hl : N≤rfFinal N w n := by rw [← rfMeter_end];exact Nat.le_add_right _ _
  have he := rfExamFields_ready hz hJ hT hF n b p
  constructor
  · apply concat_safe (rfMeter_safe hz hw b hB hI)
    rw [rfMeter_end]
    exact expr_safe _ hw (hz.trans hl) he
  rw [rfTestPrice,← Nat.add_assoc,rfMeter_end]
  exact expr_before _ (hz.trans hl) he 0 hw

theorem rfTest_run (hv : StripColumn n a V) (hz : FixedPair v z)
    (hi : i<2^a) (hj : j<2^a) (ht : t<2^p) (f : Bool)
    (hB : ∀ r<n, Stores v (B r) (BitVec.ofNat (rfWidth a b p) (V r)))
    (hI : Stores v I (BitVec.ofNat (rfWidth a b p) i))
    (hJ : Stores v J (BitVec.ofNat (rfWidth a b p) j))
    (hT : Stores v T (BitVec.ofNat (rfWidth a b p) t))
    (hF : Stores v F (BitVec.ofNat (rfWidth a b p) (if f then 1 else 0)))
    (hr : Runs N (rfTestPrice n (rfWidth a b p))
      (rfTestRows N z (rfWidth a b p) n b p B I J T F) v) :
    v (rfTestOutput N z (rfWidth a b p) n b p J T F)=rfBit V n b p i j t f := by
  obtain ⟨hm,h⟩ := concat_run hr
  rw [rfMeter_end] at h
  have hw := rfWidth_fit hv.fits b p
  obtain ⟨hp,hc,ha⟩ := rfMeter_run hv hz hw
    (hi.trans_le (Nat.pow_le_pow_right (by decide) (rfReg_fits _ _ _))) hB hI hm
  have he (r : RfExam) : Stores v (rfExamFields N z (rfWidth a b p) n b p J T F r)
      (rfExamInputs V n a b p i j t f r) := by
    cases r
    · exact hp
    · exact ha
    · exact hc
    · exact power_stores hz _ _
    · exact hJ
    · exact hT
    · exact power_stores hz _ _
    · exact hF
  have hw' : 0<rfWidth a b p := by have := hw.size;omega
  have hx := flagAt hw' (rfFlag_value hv i b f ht hj) (expr_run rfFlag hw' hz he h)
  rw [Bool.decide_eq_true] at hx
  unfold rfTestOutput
  exact hx

end FourierSchur.SmallUniform

end
end

-- Main Bundle Rows
section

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
    mbSorted (mbUndo y u) u = y := by
  rw [mbSorted,mbUndo,←Coset.move_mul,mul_inv_cancel]
  rfl

def mbY (a : ℕ) := wordAt 0 (bits a)
def mbW (l a : ℕ) := wordAt (0+digitLength l a) (bits (a+1))

theorem mbY_ready (l a : ℕ) : Available (mbInput l a) l (bits a) (mbY a) :=
  cosetLetters_safe (Nat.le_add_right ..)

theorem mbW_ready (l a : ℕ) : Available (mbInput l a) l (bits (a+1)) (mbW l a) := by
  have h := wordAt_before (0+digitLength l a) l (bits (a+1))
  unfold mbW mbInput
  exact lift_bank h (by simp [digitLength])

theorem mbRow_read (h : AtBits v 0 (mbRow y u₀)) :
    storesLetters v (mbY a) y ∧ storesLetters v (mbW l a) u₀ :=
  ⟨digitLetters_read (at_join.mp h).1,digitLetters_read (at_join.mp h).2⟩

theorem mbY_word (h : storesLetters v A y) :
    WordBank v A (fun i => LabelRank.letter (y i)) :=
  fun i => h i

theorem mbY_letter {σ : Equiv.Perm (Fin l)}
    (h : WordBank v A ((fun i => LabelRank.letter (y i)) ∘ σ)) :
    storesLetters v A (y ∘ σ) :=
  fun i => h i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Joiner Back
section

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
    joinerOutput x = ∑ l, Canonical.transform x.val l • ket (SchurCode.output l) := by
  apply Finset.sum_congr rfl
  intro l _
  apply PiLp.ext
  intro z
  by_cases h : z = SchurCode.output l
  · subst z
    change (EuclideanSpace.single (SchurCode.output l) (Canonical.transform x.val l)) (SchurCode.output l) = _
    simp [ket]
  change (EuclideanSpace.single (SchurCode.output l) (Canonical.transform x.val l)) z = _
  simp [ket,h]

theorem joinerOutput_norm (x : UnitInput n d) : ‖joinerOutput x‖ = 1 :=
  (Coherent.load_norm (SchurCode.code n d).output _).trans (SchurBack.norm_transform x)

theorem joinerBack_step (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (he : JoinerColumns n d R) (x : UnitInput n d) :
    R.step (ReachPad ha (joinerOutput x)) (ReachPad hb (packedMiddleOutput x)) := by
  have ht := BlockFlow.weighted (Canonical.transform x.val) he
  simp only [basisPad_eq ha,basisPad_eq hb] at ht
  simp only [packedMiddleOutput_expansion,joinerOutput_expansion,map_sum,map_smul]
  exact ht

theorem joinerBack_run (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R) (x : UnitInput n d) :
    ‖run (dagger C) (ReachPad hb (packedMiddleOutput x)) -
      ReachPad ha (joinerOutput x)‖ ≤ η := by
  have ht := hc _ _ (joinerBack_step ha hb he x)
  rw [LinearIsometry.norm_map,joinerOutput_norm,mul_one] at ht
  rw [run_dagger,← (run C).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact ht

theorem joinerFourier_nonneg (hf : Krovi.Fourier n a F₀ δ) : 0≤δ := by
  let y := fun p : Perm n => if p=1 then (1:ℂ) else 0
  have hx : ‖Krovi.source y‖ = 1 := by
    rw [Krovi.image_list]
    simp [y,ket]
  exact (norm_nonneg _).trans (hf y hx)

theorem joinerWiden {x : Space n} {y : Space m} (ha : n≤N) (hb : m≤N) (h : N≤k)
    (hc : ‖run C (ReachPad ha x) - ReachPad hb y‖ ≤ δ) :
    ‖run (widen h C) (ReachPad (ha.trans h) x) - ReachPad (hb.trans h) y‖ ≤ δ := by
  rw [← ReachPad_comp ha h,← ReachPad_comp hb h,widen_run,← map_sub,LinearIsometry.norm_map]
  exact hc

theorem joinerAppend {A B : Circuit N} {x y z : Space N}
    (ha : ‖run A x - y‖ ≤ δ) (hb : ‖run B y - z‖ ≤ η) :
    ‖run (A++B) x - z‖ ≤ δ+η := by
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run B y) _).trans (add_le_add ?_ hb)
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact ha

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Entry
section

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

theorem pcBits_surj (u : Bits w) : ∃ x : BitVec w, code x = u := by
  obtain ⟨i,hi⟩ := (UniformDigitPhase.bits_bijective w).2 u
  exact ⟨BitVec.ofFin i,(fisherCode i).trans hi⟩

theorem pcLabel_eq (x u : BitVec w) (f g : Bool) :
    pcLabel x f = pcLabel u g ↔ x=u ∧ f=g := by
  rw [pcLabel,pcLabel,join_eq]
  exact and_congr (show Function.Injective (@code (BitVec w) _) from BitCircuit.Encoding.inj).eq_iff
    ⟨fun h => congrFun h 0,fun h => by rw [h]⟩

theorem pcLabel_surj (u : Bits (w+1)) : ∃ x : BitVec w, ∃ f, pcLabel x f = u := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (sampleLabel_bijective w 1).2 u
  obtain ⟨x,rfl⟩ := pcBits_surj b
  refine ⟨x,code (BitVec.ofFin j) 0,(join_eq _ _ _ _).2 ⟨rfl,?_⟩⟩
  funext i
  exact congrArg (code (BitVec.ofFin j)) (Subsingleton.elim 0 i)

theorem pcStart_run (x : BitVec w) :
    run (carry w (BinaryQFT.transform 1)) (ket (join (code x) (zeros 1))) =
      drawScale 1 • ∑ f : Bool, ket (pcLabel x f) := by
  have he := fisherFourier (code x) 0
  rw [Fintype.sum_prod_type] at he
  change run (carry w (BinaryQFT.transform 1)) _ =
    drawScale 1 • ∑ i : Fin 1, ∑ f : Bool, ket (join (code x) (fisherDrawCode 0 (i,f))) at he
  rw [Fin.sum_univ_one] at he
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [fisherDrawCode_value]
  unfold pcLabel
  congr 2
  funext i
  change Fin 1 at i
  obtain rfl := Subsingleton.elim i 0
  cases f <;> rfl

theorem pcStart_entry (x u : BitVec w) (f : Bool) :
    run (carry w (BinaryQFT.transform 1)) (ket (join (code x) (zeros 1))) (pcLabel u f) =
      if u=x then drawScale 1 else 0 := by
  rw [pcStart_run]
  by_cases h : u=x <;> cases f <;> simp [PiLp.smul_apply,ket,pcLabel_eq,h]

def pcRate (x : BitVec w) (f : Bool) (p : ℕ) := pcRad x f p * (Real.sqrt 2)⁻¹

theorem pcWave_entry (x u : BitVec w) (f : Bool) (p : ℕ) :
    ⟪basisPad (pcRoom w p) (pcLabel u f),run (pcWave w p)
      (basisPad (pcRoom w p) (code x))⟫_ℂ =
    if u=x then (pcRate x f p:ℂ) else 0 := by
  rw [pcWave,run_append,run_append,run_append,
    ← basisPad_trailing (code x) 1,basisPad_eq (pcDataFit w p).le (join (code x) (zeros 1)),widen_run,
    pcBlock u f p,pcStart_entry]
  by_cases h : u=x <;> simp [h,drawScale,pcRate]

end FourierSchur.SmallUniform

end
end

-- Main Dag Layout
section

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
    Fast (fun q => lengthIn (N q) (B q) (P q)) :=
  nplus (nplus hn hn) (nplus hb (nplus (width_small hp).binary (span_fast hp)))

theorem fields {z : Input n b p} {v : ℕ → Bool} (h : AtBits v 0 (code z)) :
    AtBits v 0 (code z.1.1) ∧ AtBits v n (code z.1.2) ∧
    AtBits v (n+n) (code z.2.1) ∧ AtBits v (n+n+b) (code z.2.2.1) ∧
    AtBits v (n+n+b+widthOf p) (code z.2.2.2) := by
  rcases z with ⟨⟨a,d⟩,u,s,g⟩
  obtain ⟨h₁,h₂⟩ := at_pair.mp h
  obtain ⟨ha,hd⟩ := at_pair.mp h₁
  obtain ⟨hu,h₃⟩ := at_pair.mp h₂
  obtain ⟨hs,hg⟩ := at_pair.mp h₃
  rw [Nat.zero_add] at hd hu hs hg
  exact ⟨ha,hd,hu,hs,hg⟩

theorem x_room (n b p : ℕ) : 0+n ≤ lengthIn n b p := by unfold lengthIn; omega
theorem y_room (n b p : ℕ) : n+n ≤ lengthIn n b p := Nat.le_add_right ..
theorem u_room (n b p : ℕ) : n+n+b ≤ lengthIn n b p := by unfold lengthIn; omega
theorem s_room (n b p : ℕ) : n+n+b+widthOf p ≤ lengthIn n b p := by unfold lengthIn; omega
theorem g_room (n b p : ℕ) : n+n+b+widthOf p+span p ≤ lengthIn n b p := by unfold lengthIn; omega

def coords (n b p : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  (embed (digitMap n p) 0 (x_room n b p)).pair (embed (digitMap n p) n (y_room n b p))

theorem coords_run (z : Input n b p) :
    ComputesBits (coords n b p) (code z) (code (LinearOccupationDAG.digits p z.1)) :=
  assemble (p:=p)
    (embed_run (digitMap_run p z.1.1) (x_room n b p) (fun _ h => (fields (z:=z) h).1))
    (embed_run (digitMap_run p z.1.2) (y_room n b p) (fun _ h => (fields (z:=z) h).2.1))

theorem coords_print (hn : Small N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => coords (N q) (B q) (P q)) := by
  have h := lengthIn_fast hn.binary hb hp
  have d := digitMap_print hn hp
  exact (embed_print d h (fast_const 0) (fun _ => x_room _ _ _)).pair
    (embed_print d h hn.binary (fun _ => y_room _ _ _))

def digitFee (p : ℕ) := 4+(addMap p).count+2+(subMap p).count

theorem digitFee_cost : IsPolynomial digitFee :=
  (((const 4).add addMap_cost).add (const 2)).add subMap_cost

theorem coords_count (n b p : ℕ) : (coords n b p).count = digitFee p+digitFee p := rfl

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Shift
section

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
    ComputesBits (turnMap hn hw t) (block x) (block (pack w (turned t (read x)))) := by
  have hs := sp hn hw
  cases t
  · have he : pack w (turned false (read x)) = (-x.1,x.2) := by
      apply Prod.ext
      · funext i j; change BitVec.ofInt w (-(x.1 i j).toInt) = -(x.1 i j)
        rw [BitVec.ofInt_neg,BitVec.ofInt_toInt]
      · funext i j; exact BitVec.ofInt_toInt
    rw [he]
    exact duo_run hs hs (minus_run hn hw x.1) (positiveId_run hs _)
  · have he : pack w (turned true (read x)) =
        ((fun i j => x.1 j i),(fun i j => x.2 j i)) := by
      apply Prod.ext <;> funext i j <;> exact BitVec.ofInt_toInt
    rw [he]
    exact duo_run hs hs (transpose_run hn hw x.1) (transpose_run hn hw x.2)

theorem turnMap_print (hf : Fast f) (hg : Fast g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (t : Bool) :
    WordPrinted (fun a => turnMap (hn a) (hw a) t) := by
  have h : ∀ a, 0<span (f a) (g a) := fun a => sp (hn a) (hw a)
  have I : WordPrinted (fun a => positiveId (h a)) := ⟨sf hf hg,sf hf hg,positiveId_print h⟩
  have T := transpose_print hf hg hn hw
  cases t
  · exact duo_print h h (minus_print hf hg hn hw) I
  · exact duo_print h h T T

def center (hn : 0<n) (hq : 0<q) (hw : 0<w) : BinaryMap (size n q) (size n w) :=
  let X := duo (sp hn hq) (sp hn hq) (extend hn hq hw) (extend hn hq hw)
  let O := fill hn hw (size n q) (fun _ _ => 1)
  let A := vector .plus hn hw
  A.comp ((A.comp (X.pair X)).pair (O.pair O))

theorem offset_pack (n w : ℕ) : pack w (offset n) =
    ((fun _ _ => BitVec.ofNat w 1),(fun _ _ => BitVec.ofNat w 1)) := by
  apply Prod.ext <;> funext i j <;> change BitVec.ofInt w 1 = _ <;> simp

theorem extended_run (hn : 0<n) (hq : 0<q) (hw : 0<w) (x : Block n q) :
    ComputesBits (duo (sp hn hq) (sp hn hq) (extend hn hq hw) (extend hn hq hw))
      (block x) (block (pack w (read x))) :=
  duo_run (sp hn hq) (sp hn hq) (extend_run hn hq hw x.1) (extend_run hn hq hw x.2)

theorem center_run (hn : 0<n) (hq : 0<q) (hw : 0<w) (x : Block n q) :
    ComputesBits (center hn hq hw) (block x) (block (pack w (oddTable x))) := by
  let a := pack w (read x)
  have hr := extended_run hn hq hw x
  have ho := fill_run hn hw (block x) (fun _ _ => 1)
  rw [oddTable,pack_add,pack_add,offset_pack]
  exact (plus_run hn hw (a+a) ((fun _ _ => BitVec.ofNat w 1),(fun _ _ => BitVec.ofNat w 1))).comp
    (((plus_run hn hw a a).comp (hr.pair hr)).pair (ho.pair ho))

theorem center_print (hf : Fast f) (hq : Fast h) (hw : Fast g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a) :
    WordPrinted (fun a => center (hn a) (h₁ a) (h₂ a)) := by
  have he := extend_print hf hq hw hn h₁ h₂
  have hs : ∀ a, 0<span (f a) (h a) := fun a => sp (hn a) (h₁ a)
  have hx := duo_print hs hs he he
  have ho : WordPrinted (fun a => fill (hn a) (h₂ a) (size (f a) (h a)) (fun _ _ => 1)) := by
    apply fill_print hf hw (zf hf hq)
    exact fun _ _ _ => fast_const 1
  have ha := vector_print .plus hf hw hn h₂
  exact ha.comp ((ha.comp (hx.pair hx)).pair (ho.pair ho))

def shift (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    BinaryMap (size n w + size n q) (size n q) :=
  let A := trim hn hw hq hb
  (duo (sp hn hw) (sp hn hw) A A).comp ((mult F hn hw).comp
    (duo (sz hn hw) (sz hn hq) (turnMap hn hw t) (center hn hq hw)))

theorem shift_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (a : Block n w) (x : Block n q) :
    ComputesBits (shift F hn hw hq hb t) (join (block a) (block x)) (block (shiftWords w b t a x)) := by
  let v := bmul (pack w (turned t (read a))) (pack w (oddTable x))
  exact (duo_run (sp hn hw) (sp hn hw) (trim_run hn hw hq hb v.1) (trim_run hn hw hq hb v.2)).comp
    ((mult_run F hn hw _ _).comp (duo_run (sz hn hw) (sz hn hq) (turnMap_run hn hw t a)
      (center_run hn hq hw x)))

theorem shift_print (F : Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    WordPrinted (fun a => shift F (hn a) (hw a) (hq a) (hb a) t) := by
  have ha := trim_print hf hg.binary hh hl hn hw hq hb
  have hs : ∀ a, 0<span (f a) (g a) := fun a => sp (hn a) (hw a)
  exact (duo_print hs hs ha ha).comp ((mult_print F hf hg hn hw).comp
    (duo_print (fun a => sz (hn a) (hw a)) (fun a => sz (hn a) (hq a))
      (turnMap_print hf hg.binary hn hw t) (center_print hf hh hg.binary hn hq hw)))

end FourierSchur.MainHorner

end
end

-- Main Shear End Register
section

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
    ‖start κ t s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 := by
  let f := fun u : Levels n => MainCount.label (label u)
  have hf : Set.InjOn f s := by
    intro u hu v hv h
    exact inject hn hs hu hv (MainCount.label_inj h)
  let D := N (modes n) κ+t
  let C := B (modes n)
  have hh (i : Bits C) : split (flat D C) (start κ t s x) i =
      ∑ u ∈ s, x u • if i = f u then ket (zeroBits D) else 0 := by
    rw [start, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul,PiLp.smul_apply,branch_at]
    rfl
  rw [← (split (flat D C)).norm_map,PiLp.norm_sq_eq_of_L2]
  rw [← sum_subset (subset_univ (s.image f)) ?_,sum_image hf]
  · refine sum_congr rfl fun u hu => ?_
    rw [hh,sum_eq_single_of_mem u hu]
    · rw [if_pos rfl,norm_smul,ket_norm,mul_one]
    · exact fun v hv hne => by rw [if_neg (fun e => hne (hf hv hu e.symm)),smul_zero]
  · intro i _ hi
    rw [hh,sum_eq_zero]
    · simp
    · intro u hu
      rw [if_neg (fun h => hi (mem_image.mpr ⟨u,hu,h.symm⟩)),smul_zero]

def registered (κ t a : ℕ) (s : Finset (Levels n))
    (μ : R → Block n p → ℂ) (x : R → Block n p → Levels n → ℂ) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => clean _ a (register κ t s (μ r) (x r)))

theorem norm_one (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖registered κ t a s μ x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, PiLp.norm_sq_eq_of_L2, ← hμ]
  refine sum_congr rfl fun r _ => ?_
  change ‖clean _ a (register κ t s (μ r) (x r))‖^2 = _
  rw [LinearIsometry.norm_map,← (split (flat (SumWidth n κ t) (controlWidth n p))).norm_map,
    PiLp.norm_sq_eq_of_L2, ← (controls n p).sum_comp]
  refine sum_congr rfl fun h _ => ?_
  change ‖split _ (register κ t s (μ r) (x r)) (MainHorner.block h)‖^2 = _
  rw [read_register,norm_smul,mul_pow,start_norm hn s hs]
  by_cases hz : μ r h = 0
  · simp [hz]
  · rw [hx r h hz, mul_one]

def activeLayout (n p κ t a : ℕ) :
    Layout (widthAll n p κ t + a) (regSize n p (2*κ)) (t + B (modes n) + a) :=
  logical (d:=N (modes n) κ) (w:=controlWidth n p) (arrange n p (2*κ)) t (B (modes n)) a

def staged (n p κ t a : ℕ) (v : R → Space (regSize n p (2*κ))) :
    Joint R (widthAll n p κ t + a) :=
  WithLp.toLp 2 (fun r => embed (activeLayout n p κ t a) (v r))

def prepareGate (n p κ t a : ℕ) (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t + a) :=
  insert (d:=N (modes n) κ) (t:=t) (b:=B (modes n)) (controlWidth n p) a J

theorem prepare_cost (J : Circuit (SumWidth n κ t)) :
    (prepareGate n p κ t a J).length = J.length := by
  exact insert_length _ _ _

theorem preparation (hn : 1 ≤ n) (s : Finset (Levels n)) (hs : ∀ u ∈ s, ∑ i, u i ≤ n^2)
    (J : Circuit (SumWidth n κ t)) (hJ : Tested (κ:=κ) (t:=t) s δ J) (hδ : 0 ≤ δ)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖^2 = 1) :
    ‖lift (prepareGate n p κ t a J) (registered κ t a s μ x) -
      staged n p κ t a (prepared (2*κ) s μ x)‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ r, ∑ h, ‖μ r h‖^2 * δ^2 := by
      refine sum_le_sum fun r _ => ?_
      rw [PiLp.sub_apply]
      change ‖run (prepareGate n p κ t a J) (clean _ a (register κ t s (μ r) (x r))) -
        embed (activeLayout n p κ t a) (atCell (2*κ) s (μ r) (x r))‖^2 ≤ _
      rw [activeLayout,prepareGate,insert_bound, ← (controls n p).sum_comp]
      refine sum_le_sum fun h _ => ?_
      change ‖run J (split (flat _ _) _ (MainHorner.block h)) -
        branch (zeroBits _) (clean _ _ (split (flat _ _) _ (MainHorner.block h)))‖^2 ≤ _
      rw [read_register, match_cells hn s hs, map_smul, map_smul, map_smul, ← smul_sub,
        norm_smul, mul_pow]
      by_cases hz : μ r h = 0
      · simp [hz]
      · have hu := hJ (x r h)
        rw [hx r h hz, Real.sqrt_one, mul_one] at hu
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _)
    _ = _ := by simp only [← Finset.sum_mul, hμ, one_mul]

end FourierSchur.MainShearEnd

end
end

-- Main Shear Pad
section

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
    Accepts (span n p+2) p (port n p i j) := by
  intro u hu
  have ht : n*i+j < n*n :=
    (Nat.add_lt_add_left hj (n*i)).trans_le (by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n hi)
  refine (Nat.add_lt_add_left hu (p*(n*i+j))).trans_le ?_
  rw [← Nat.mul_succ,show span n p=p*(n*n) by unfold span;ring]
  exact (Nat.mul_le_mul_left p ht).trans (Nat.le_add_right ..)

theorem port_read (X : Words n p) {V : ℕ → Bool} (ha : AtBits V 0 (table X))
    (i j : Fin n) :
    Stores V (port n p i.val j.val) (X i j) := by
  intro u hu
  have h := ha (finProdFinEquiv (i,finProdFinEquiv (j,(⟨u,hu⟩ : Fin p))))
  rw [table,SchurCode.pack_bit,SchurCode.pack_bit,Nat.zero_add] at h
  have he : port n p i.val j.val u =
      (finProdFinEquiv (i,finProdFinEquiv (j,(⟨u,hu⟩ : Fin p)))).val := by
    change p*(n*i.val+j.val)+u=u+p*j.val+n*p*i.val
    ring
  rw [he,h]
  rfl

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
    ComputesBits (padCell n hp hw i j) (table X) (code (extendCell w X i j)) := by
  intro V hv hs
  have hz := (firstPair_run hs).1
  apply stores_code.mp
  change Stores V (padPort n p i j) _
  unfold extendCell
  split
  · rename_i hi
    split
    · rename_i hj
      rw [show padPort n p i j = signHigh p (port n p i j) from
        funext fun _ => by simp only [padPort,hi,hj,if_true]]
      exact signHigh_stores hp (port_read X hv ⟨i,hi⟩ ⟨j,hj⟩) w
    · rename_i hj
      intro u hu
      simp [padPort,hj,hz]
  · rename_i hi
    intro u hu
    simp [padPort,hi,hz]

theorem padCell_print (hf : Fast f) (he : Fast e) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q)
    (hi : Fast h) (hj : Fast l) :
    BinaryPrinted (fun q => padCell (f q) (hp q) (hw q) (h q) (l q)) := by
  have hr := TMPair.unpair.fst
  have hn := hf.comp hr
  have hz := he.comp hr
  have hx := hi.comp hr
  have hy := hj.comp hr
  have hb := nprod hn (nprod hn hz)
  have ht : TableBits (fun q : ℕ => port (f q.unpair.1) (e q.unpair.1)
      (h q.unpair.1) (l q.unpair.1)) :=
    fun {_} hu => nplus (nprod hz (nplus (nprod hn hx) hy)) hu
  refine ⟨fast_const 2,firstPair_fast,?_⟩
  intro i hi
  exact A2TM.choose (p:=fun q : ℕ => h q.unpair.1 < f q.unpair.1) (nat_lt.comp (hx.pair hn))
    (A2TM.choose (p:=fun q : ℕ => l q.unpair.1 < f q.unpair.1) (nat_lt.comp (hy.pair hn))
      (signHigh_fast hz ht hi) hb) hb

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Oracle Circuit
section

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
    ComputesBits (positiveOracle L) (positiveContextBits x) (positiveOracleBits x) :=
  positiveWeights.oracle_run x

theorem positiveOracle_print (hl : Small l) :
    BinaryPrinted (fun q => positiveOracle (l q)) :=
  positiveWeights.oracle_print hl

theorem positiveOracle_count (L : ℕ) : (positiveOracle L).count = positiveOracleFee L :=
  positiveWeights.oracle_count L

theorem positiveOracle_cost : ElementarySize.IsPolynomial positiveOracleFee :=
  positiveWeights.fee_poly

theorem positiveOracleFee_fast (hl : Small l) : Fast (fun q => positiveOracleFee (l q)) :=
  positiveWeights.fee_fast hl

def positiveDeck (hm : 0<m) (L : ℕ) :
    BinaryMap (m*positiveContextWidth L) (m*positiveOracleWidth L) :=
  positiveWeights.deck hm L

theorem positiveDeck_count (hm : 0<m) (L : ℕ) :
    (positiveDeck hm L).count = positiveOracleFee L*m := rfl

theorem positiveDeck_run (hm : 0<m) (x : Fin m → Context L) :
    ComputesBits (positiveDeck hm L) (positiveContextsBits x) (psDeck (positiveBandData x)) :=
  positiveWeights.deck_run hm x

theorem positiveDeck_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveDeck (hm q) (l q)) :=
  positiveWeights.deck_print hf hl hm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Route TM
section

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

theorem current_print (f : ℕ → ℕ) : BinaryPrinted (fun q => current (f q)) :=
  BinaryPrinted.fst (fun q => site_pos (f q)) _

theorem source_print (hf : Fast f) (hi : Fast h) :
    BinaryPrinted (fun q => source (f q) (h q)) :=
  (positiveAt_print (positiveCodes_fast hf) (slot_fast hf) hi
    (fun _ => slot_pos _) (fun _ => codes_pos _)).comp
    (BinaryPrinted.snd (site_fast hf) (fun _ => state_pos _)) (frame_fast hf) (state_fast hf)

theorem routeOne_print (hf : Fast f) (hi : Fast h) :
    BinaryPrinted (fun q => routeOne (f q) (h q)) := by
  have hm := frame_fast hf
  have hs := site_fast hf
  have hu := (info_print f).comp (source_print hf hi) hm (slot_fast hf)
  exact (positiveCellTile_print hf).comp
    (((readTick_print f).comp (current_print f) hm hs).pair
      ((readTick_print f).comp hu hm hs) hm (tick_fast hf)) hm (positiveTimeWidth_fast hf)

theorem routeAll_print (hf : Fast f) : BinaryPrinted (fun q => routeAll (f q)) := by
  apply positiveTab_print (frame_fast hf) (positiveCodes_fast hf) (positiveCodes_fast hf)
  intro a b ha hb
  exact routeOne_print (hf.comp ha) hb

theorem bitRead_print (hf : Fast f) (ht : Fast g) (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => bitRead (hn q) (g q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} _ => (min_binary ht
    (nat_sub.comp (hf.pair (fast_const 1)))).comp TMPair.unpair.fst⟩

theorem hitOne_print (hf : Fast f) (ht : Fast g) (hi : Fast h) :
    BinaryPrinted (fun q => hitOne (f q) (g q) (h q)) := by
  have hu := frame_fast hf
  exact positiveAnd_print hu ((live_print f).comp (source_print hf hi) hu (slot_fast hf))
    ((bitRead_print (positiveCodes_fast hf) ht (fun _ => codes_pos _)).comp
      (routeOne_print hf hi) hu (positiveCodes_fast hf))

end PS

end FourierSchur.SmallUniform

end
end
