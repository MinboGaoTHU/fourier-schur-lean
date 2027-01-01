import FourierSchur.Uniformity.PositiveScanStep
import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Uniformity.PositiveFixedAtoms
import FourierSchur.Uniformity.PositiveMatrixSign

-- Small Uniform Chronology Positive Scan Iter
section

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
    ComputesBits (positiveTab D ht hk) x (pack Z) :=
  ComputesBits.tab hk ht hp

theorem positiveLoop_run (hp : ComputesBits P x (u' 0))
    (hd : ∀ i<t, ComputesBits (A i) (join x (u' i)) (u' (i+1)))
    (hk : ∀ i, (A i).count≤(A 0).count) :
    ComputesBits (positiveLoop P A t hk) x (u' t) :=
  hp.fold hd hk

theorem positiveTab_print {D' : ∀ q, ℕ → BinaryMap (f q) (g q)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (ht : ∀ q, 0<h q)
    (hp : ∀ {a b}, Fast a → Fast b → BinaryPrinted (fun q => D' (a q) (b q)))
    (hk : ∀ q i, (D' q i).count≤(D' q 0).count) :
    BinaryPrinted (fun q => positiveTab (D' q) (ht q) (hk q)) :=
  BinaryPrinted.tab hf hg (hp fast_id (fast_const 0)).count hh hk ht
    (hp TMPair.unpair.fst TMPair.unpair.snd)

theorem positiveLoop_print {P' : ∀ q, BinaryMap (f q) (g q)}
    {A' : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hp : BinaryPrinted P')
    (hd : ∀ {a b}, Fast a → Fast b → BinaryPrinted (fun q => A' (a q) (b q)))
    (hk : ∀ q i, (A' q i).count≤(A' q 0).count) :
    BinaryPrinted (fun q => positiveLoop (P' q) (A' q) (h q) (hk q)) :=
  BinaryPrinted.fold hp hf hg (hd fast_id (fast_const 0)).count hh hk
    (hd TMPair.unpair.fst TMPair.unpair.snd)

def positiveAt (hm : 0<m) (ht : 0<t) (i : ℕ) := BinaryMap.entry hm (positiveClamp ht i)

theorem positiveAt_run (hm : 0<m) (ht : 0<t) (i : Fin t) (Z : Fin t → Bits m) :
    ComputesBits (positiveAt hm ht i.val) (pack Z) (Z i) := by
  rw [positiveAt,positiveClamp_eq]
  exact ComputesBits.entry hm i Z

theorem positiveAt_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hm : ∀ q, 0<g q) (ht : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveAt (hm q) (ht q) (h q)) :=
  BinaryPrinted.entry hm hg (min_binary hh (nat_sub.comp (hf.pair (fast_const 1))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Combine
section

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
    PMReady (n+pmCFee r w) r (2*w+4) (pmCBank n r w) := by
  rw [pmCFee,← Nat.add_assoc,← Nat.add_assoc]
  exact pmTable_before _ _ _

theorem pmCombine_safe (hz : z+2≤n)
    (hd : PMReady n r (2*w+4) D) (he : PMReady n r (2*w+4) E)
    (hf : PMReady n r (2*w+4) F) (hp : PMReady n r (2*w+4) P) :
    Live n (pmCFee r w) (pmCombine n z r w D E F P) := by
  have ht : z<n := by omega
  have ha := Nat.le_add_right n (pmIFee r w)
  have hb := Nat.le_add_right (n+pmIFee r w) (pmTripleFee r w)
  obtain ⟨h₁,h₂⟩ := pmInverse_before ht r w
  have hh := ht.trans_le ha
  exact concat_safe (pmInverse_safe hz hd he (fun _ _ _ _ _ _ => ht))
    (concat_safe (pmTriple_safe hh (hf.lift ha) h₁ (hp.lift ha))
      (pmTable_safe ((hz.trans ha).trans hb) (pmTriple_before hh _ _) (h₂.weaken hb)))

theorem pmCombine_run (Q : CTwoRoundMatrix.Data (Fin r) w) (hr : 0<r) (hz : FixedPair v z)
    (hd : PMRead v D Q.1) (he : PMRead v E Q.2.1)
    (hf : PMRead v F Q.2.2.1) (hp : PMRead v P Q.2.2.2)
    (hh : Runs n (pmCFee r w) (pmCombine n z r w D E F P) v) :
    PMRead v (pmCBank n r w) (CTwoRound.product Q) := by
  obtain ⟨ha,hb⟩ := concat_run hh
  obtain ⟨hc,ht⟩ := concat_run hb
  let O : CTwoRound.M (Fin r) w := fun _ _ => 0
  have hzero : PMRead v (fun _ _ _ => z) O := fun _ _ => zero_stores hz _
  have hu : CTwoRoundMatrix.triple Q.1 Q.2.1 O = CTwoRoundMatrix.pair Q.1 Q.2.1 := by
    funext i j
    simp [CTwoRoundMatrix.triple,CTwoRoundMatrix.pair,O]
  have hm := pmInverse_run hr hz hd he hzero ha
  rw [hu] at hm
  let Z₀ : State (Fin r) w := (Q,CTwoDet.compute (CTwoRoundMatrix.pair Q.1 Q.2.1))
  exact pmTable_run Z₀ hz (pmTriple_run Z₀ hz hf hm.1 hp hc) hm.2 ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Factor
section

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
    exprEval (rfInputs x y P w) rfBottom = BitVec.ofInt w (rfDenPart x y) := by
  let U := rfInputs x y P w
  have hv : ExprVal U (.var .value) (x:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hp : ExprVal U (.var .probe) (y:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hm : ExprVal U (.var .prior) (P:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hx' := (Nat.le_succ _).trans_lt hw.short
  have hz : 0<w := by have := hw.size;omega
  have h : ExprFlag U rfActive (0<x ∧ ¬x=y) :=
    eAnd_val (eNat_lt (I:=0) hz (eZero U) hv (by positivity) (hx.trans_lt hx'))
      (eNot_val (eNat_eq hz hv hp (hx.trans_lt hx') (hy.trans_lt hx')))
  have hd := eSub hv hp
  have he := eChoose h hd (eOne U)
  have hf := eMul hm (eChoose h (eAdd hd (eOne U)) (eOne U))
  have h₁ : (if 0<x ∧ ¬x=y then (x:ℤ)-y+1 else 1) = rfNumPart x y := by
    unfold rfNumPart;split_ifs <;> omega
  have h₂ : (if 0<x ∧ ¬x=y then (x:ℤ)-y else 1) = rfDenPart x y := by
    unfold rfDenPart;split_ifs <;> omega
  rw [h₂] at he
  rw [h₁] at hf
  exact ⟨hf,he⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Adjacent
section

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
      (CBuildBlocks.nextTo L d x (positiveLane L i) (positiveLane L j))) := by
  unfold poAdjacent positiveLane
  by_cases hi : i<3
  · simp only [if_pos hi]
    split_ifs <;> exact poZero_run x
  simp only [if_neg hi,if_neg (show i≠0 by omega)]
  by_cases hj : j<3
  · simp only [if_pos hj]
    split_ifs <;> exact poZero_run x
  simp only [if_neg hj,if_neg (show j≠0 by omega),CBuildBlocks.nextTo]
  split
  · exact poRoute_run _ _ _ _
  · exact poZero_run x

theorem poAdjacent_cap (B : PositiveWeights) (L : ℕ) (d : Bool) (i j : ℕ) :
    (poAdjacent L d i j).count ≤ B.cap L := by
  unfold poAdjacent
  split_ifs
  all_goals first
    | exact B.cap_zero L
    | rw [poRoute_count]; unfold PositiveWeights.cap
      have := wordOp_fee .diff (CBuildFixed.w L)
      omega

theorem poAdjacent_print (hl : Fast l) (d : Bool) (hi : Fast i') (hj : Fast j') :
    BinaryPrinted (fun q => poAdjacent (l q) d (i' q) (j' q)) := by
  have hzero := poZero_print hl
  have hu := poSide_fast hl hi
  have hv := poSide_fast hl hj
  have ha := poDegree_fast hl hi
  have hb := poDegree_fast hl hj
  unfold poAdjacent
  exact poChoose (p':=fun q => i' q<3) (nat_lt.comp (hi.pair (fast_const 3))) hzero
    (poChoose (p':=fun q => j' q<3) (nat_lt.comp (hj.pair (fast_const 3))) hzero
      (poChoose (poAnd (poBool_eq hu hv)
        (poAnd (poDegree_eq ha hb) (poBool_eq hv (fast_const d))))
        (poRoute_print hl hv (poSlot_fast hl hj) (poSlot_fast hl hi)) hzero))

end FourierSchur.SmallUniform

end
end

-- Main Dag Unit
section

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

theorem floor_square (x : ℝ) (hx : 0 ≤ x) : ⌊x⌋ = (Nat.sqrt (⌊x^2⌋.toNat) : ℤ) := by
  rw [Int.floor_toNat,Int.floor_eq_iff]
  let n := ⌊x^2⌋₊
  have h1 : ((Nat.sqrt n:ℝ))^2 ≤ x^2 := by
    apply le_trans _ (Nat.floor_le (sq_nonneg x))
    exact_mod_cast Nat.sqrt_le' n
  have h2 : x^2 < ((Nat.sqrt n:ℝ)+1)^2 := by
    apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
    exact_mod_cast Nat.lt_succ_sqrt' n
  push_cast
  exact ⟨(sq_le_sq₀ (by positivity) hx).mp h1, (sq_lt_sq₀ hx (by positivity)).mp h2⟩

theorem floor_half (p : ℕ) :
    ⌊Real.exp (1/2)*(2:ℝ)^p⌋ =
      (Nat.sqrt (⌊partialE (2*(p*2+1)) * (2:ℝ)^(p*2)⌋.toNat) : ℤ) := by
  rw [floor_square _ (by positivity),mul_pow,← pow_mul,← Real.exp_nat_mul]
  norm_num
  rw [scaled_floor]

theorem partialE_exact (hn : Small N) : Exact (fun q => partialE (N q)) :=
  Exact.sum (hn.add (Small.const 1)) (fun _ i => 1 / (i.factorial:ℝ))
    (Exact.one.div (Small.of_fast (fast_id (α:=ℕ × Ix)).snd).factorial)

theorem unit_fast (hp : Small P) :
    Fast (fun q => (quant (P q) (Real.exp (1/2))).toNat) := by
  have hi := hp.mul (Small.const 2)
  have hj := (Small.const 2).mul (hi.add (Small.const 1))
  have hu := ((partialE_exact hj).mul (Exact.two.pow hi)).floor
  have h (z : ℤ) : z.toNat = EffectiveLibraryBinary.posPart z := by unfold EffectiveLibraryBinary.posPart; split <;> omega
  apply intWord_fast (width_small hp)
  simp only [floor_half,h]
  exact nat_cast.comp (TMPair.nat_sqrt.comp (positive.comp hu))

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Powers
section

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
    ComputesBits (powerMap L k) (code x) (code (CBuildFixed.powerWord L x k)) := by
  apply ComputesBits.fold (u:=fun i => code (CBuildFixed.powerWord L x i))
  · rw [CBuildFixed.powerWord]
    exact constant_run _ _
  · intro i _
    have h : mul x (CBuildFixed.powerWord L x i) = mul (CBuildFixed.powerWord L x i) x := by
      unfold mul
      rw [Int.mul_comm]
    rw [CBuildFixed.powerWord,← h]
    exact positiveMul_run _ _ _

theorem powerMap_print (hL : Small L') (hk : Fast K') :
    WordPrinted (fun q => powerMap (L' q) (K' q)) := by
  have hw := (width_small hL).binary
  have hm := mul_print hL
  exact ⟨hw,hw,BinaryPrinted.fold (D:=fun q _ => positiveMul (L' q))
    (quant_print hw hL Exact.one).printed hw hw hm.printed.count hk _
      (hm.printed.reindex TMPair.unpair.fst)⟩

def powerFee (L : ℕ) := 2+((positiveMul L).count+4*widthOf L)*CFourNumeric.degree L

theorem powerFee_mono {k : ℕ} (hk : k ≤ CFourNumeric.degree L) :
    (powerMap L k).count ≤ powerFee L :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _

theorem powerFee_cost : IsPolynomial powerFee :=
  (const 2).add ((positiveMul_cost.add ((const 4).mul width_cost)).mul degree_cost)

theorem powerFee_fast (hL : Small L') : Fast (fun q => powerFee (L' q)) :=
  (powerMap_print hL (degree_small hL).binary).printed.count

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
    ComputesBits (monoMap L k a) (join (code x) (code d)) (code (monomial L x d k a)) := by
  have hn : ComputesBits (negMap L) (join (code x) (code d)) (code (0-x)) :=
    (subMap_run 0 x).comp ((constant_run _ _).pair (ComputesBits.fst (width_pos L) _ _))
  have hi : ComputesBits (invMap L) (join (code x) (code d)) (code (invWord L d)) :=
    (positiveInv_run L d).comp (ComputesBits.snd (width_pos L) _ _)
  exact (positiveMul_run L _ _).comp (((positiveMul_run L _ _).comp
    (((powerMap_run _ _).comp hn).pair (constant_run _ _))).pair ((powerMap_run _ _).comp hi))

theorem monoMap_print (hL : Small L') (hk : Small K') (ha : Small A') :
    WordPrinted (fun q => monoMap (L' q) (K' q) (A' q)) := by
  have hw := (width_small hL).binary
  have hn := (subMap_print hL).comp ((zero_print (doubleWidth_fast hL) hL).pair
    (WordPrinted.fst hw hw (fun _ => width_pos _)))
  have hi := (inv_print hL).comp (WordPrinted.snd hw hw (fun _ => width_pos _))
  have hu := (powerMap_print hL (hk.sub ha).binary).comp hn
  have hv := quant_print (doubleWidth_fast hL) hL (hk.choose ha)
  have hz := (powerMap_print hL hk.binary).comp hi
  exact (mul_print hL).comp (((mul_print hL).comp (hu.pair hv)).pair hz)

def monoFee (L : ℕ) :=
  ((negMap L).count+powerFee L+2+(positiveMul L).count) +
    ((invMap L).count+powerFee L) + (positiveMul L).count

theorem monoMap_bound (hk : k ≤ CFourNumeric.degree L) (a : ℕ) :
    (monoMap L k a).count ≤ monoFee L :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (powerFee_mono ((Nat.sub_le k a).trans hk)) _) _) _)
    (Nat.add_le_add_left (powerFee_mono hk) _)) _

theorem monoFee_cost : IsPolynomial monoFee :=
  ((((((const 2).add (const 0)).add subMap_cost).add powerFee_cost).add (const 2)).add
    positiveMul_cost).add (((const 0).add positiveInv_cost).add powerFee_cost) |>.add positiveMul_cost

theorem monoFee_fast (hL : Small L') : Fast (fun q => monoFee (L' q)) :=
  (monoMap_print hL (degree_small hL) (Small.const 0)).printed.count

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Control
section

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
    ComputesBits (positiveConst n hw k) x (code (BitVec.ofNat w k)) :=
  fun _ _ hr => stores_code.mp (const_stores (firstPair_run hr) _ _)

theorem positiveConst_print (hf : Fast f) (hg : ∀ q, 0<g q) (hk : Fast h) :
    BinaryPrinted (fun q => positiveConst (f q) (hg q) (h q)) :=
  ⟨fast_const 2,firstPair_fast,fixedWord_fast (hf.comp TMPair.unpair.fst)
    (hk.comp TMPair.unpair.fst)⟩

def positiveFlag (n : ℕ) (b : Bool) := positiveConst n (show 0<1 by decide) b.toNat
theorem positiveFlag_run (x : Bits n) (b : Bool) :
    ComputesBits (positiveFlag n b) x (positiveBool b) := by
  have he : code (BitVec.ofNat 1 b.toNat) = positiveBool b := by
    funext i
    fin_cases i
    cases b <;> rfl
  rw [← he]
  exact positiveConst_run _ _ _

theorem positiveFlag_print (hf : Fast f) (b : Bool) :
    BinaryPrinted (fun q => positiveFlag (f q) b) :=
  positiveConst_print hf (fun _ => Nat.succ_pos _) (fast_const b.toNat)

def positiveMux (hw : 0<w) : BinaryMap (1+(w+w)) w where
  count := 4*w
  rows := moveRows (1+(w+w)) 0 (fun i => 1+i) (fun i => 1+w+i)
  out := moved (1+(w+w))
  pos := hw
  safe := move_safe ((seq_at 1 w).weaken (by omega)) ((seq_at (1+w) w).weaken (by omega)) (by omega)
  ready := moved_before _ _

theorem positiveMux_run (hw : 0<w) (b : Bool) (x y : Bits w) :
    ComputesBits (positiveMux hw) (join (positiveBool b) (join x y)) (if b then x else y) := by
  intro v hx hr
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  have he : v 0=b := ha 0
  obtain ⟨hu,hv⟩ := at_join.mp hb
  have hh := move_reads (c:=0) (reads_at hu) (reads_at hv) hr
  rw [he] at hh
  exact hh

theorem positiveMux_print (hf : Fast f) (hw : ∀ q, 0<f q) :
    BinaryPrinted (fun q => positiveMux (hw q)) := by
  have hh := hf.comp TMPair.unpair.fst
  have hr := nplus (fast_const 1) (nplus hh hh)
  refine ⟨nprod (fast_const 4) hf,?_,moved_fast hr⟩
  intro i hi
  exact move_fast (a:=fun _ j => 1+j) (b:=fun q : ℕ => fun j => 1+f q.unpair.1+j) hr (fast_const 0)
    (fun {_} hj => nplus (fast_const 1) hj)
    (fun {_} hj => nplus (nplus (fast_const 1) hh) hj) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Answer
section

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
    Accepts (n+pmAFee r w L) (12*L+2) (pmAWord n r w L) := by
  rw [pmAFee,← Nat.add_assoc]
  exact pmFinal_before _ _ _

theorem pmAnswer_safe (hz : z+2≤n)
    (hd : PMReady n r (2*w+4) D) (he : PMReady n r (2*w+4) E)
    (hf : PMReady n r (2*w+4) F) (L : ℕ) (a b : Fin r) :
    Live n (pmAFee r w L) (pmAnswer n z r w L a.val b.val D E F) := by
  have ht : z<n := by omega
  have ha := Nat.le_add_right n (pmIFee r w)
  obtain ⟨h₁,h₂⟩ := pmInverse_before ht r w
  have hh := ht.trans_le ha
  exact concat_safe (pmInverse_safe hz hd he hf)
    (pmFinal_safe (pmV_pos _ _) (hz.trans ha)
      (pmShift_safe (pmP_pos r w) hh (h₁ _ a.isLt _ b.isLt) _ _)
      (pmShift_safe (pmP_pos r w) hh h₂ _ _) _)

theorem pmAnswer_run (Q : CTwoRoundMatrix.Last (Fin r) w) (L : ℕ) (a b : Fin r)
    (hz : FixedPair v z) (hd : PMRead v D Q.1) (he : PMRead v E Q.2.1) (hf : PMRead v F Q.2.2)
    (hh : Runs n (pmAFee r w L) (pmAnswer n z r w L a.val b.val D E F) v) :
    Stores v (pmAWord n r w L) (CTwoRound.finish L a b Q) := by
  obtain ⟨ha,hb⟩ := concat_run hh
  obtain ⟨hu,hv⟩ := pmInverse_run (Nat.zero_le a.val |>.trans_lt a.isLt) hz hd he hf ha
  have h₁ := pmShift_run (pmP_pos r w) hz (hu a b) w (pmV r w)
  have h₂ := pmShift_run (pmP_pos r w) hz hv 1 (pmV r w)
  rw [pow_one] at h₂
  exact pmFinal_run (pmV_pos _ _) hz h₁ h₂ hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Sweep
section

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
      rfBase N w j+exprFee w rfTop+exprFee w rfBottom+quotientFee w 0 := by
  simp only [rfBase,Nat.mul_succ,rfUnit,Nat.add_assoc]

theorem rfPort_before (hz : z+2≤N) (w b j : ℕ) :
    Accepts (rfBase N w j) w (rfPort N z w b j) := by
  cases j with
  | zero =>
    rw [rfPort,if_pos rfl,rfBase,Nat.mul_zero,Nat.add_zero]
    exact power_safe hz _ _
  | succ j =>
    rw [rfPort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,rfBase_next]
    have hu : z<rfBase N w j+exprFee w rfTop+exprFee w rfBottom := by unfold rfBase;omega
    exact fun i hi => quotient_before hu w 0 i (by omega)

theorem rfRows_safe (hz : z+2≤N) (hw : 0<w) (b : ℕ)
    (hB : ∀ j<n, Accepts N w (B j)) (hY : Accepts N w Y) :
    Live N (rfUnit w*n) (rfRows N z w b B Y) := by
  apply tile_safe
  intro j hj
  let U := rfFields (B j) Y (rfPort N z w b j)
  have hl : N≤rfBase N w j := Nat.le_add_right _ _
  have he (i : RfArg) : Accepts (rfBase N w j) w (U i) := by
    cases i
    · exact (hB j hj).weaken hl
    · exact hY.weaken hl
    · exact rfPort_before hz _ _ _
  have hf (i : RfArg) := (he i).weaken (Nat.le_add_right _ (exprFee w rfTop))
  apply concat_safe (expr_safe rfTop hw (hz.trans hl) he)
  apply concat_safe (expr_safe rfBottom hw (by omega) hf)
  exact quotient_safe hw (by omega)
    ((expr_before rfTop (hz.trans hl) he).weaken (Nat.le_add_right _ _))
    (expr_before rfBottom (by omega) hf) _

theorem rfLow_stores {x : BitVec m} (h : Stores v X x) (hw : w≤m) :
    Stores v X (BitVec.ofNat w x.toNat) := by
  intro i hi
  rw [h i (hi.trans_le hw),BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and,
    BitVec.testBit_toNat]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Table
section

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

theorem entry_cap (L i j : ℕ) : (B.entry b₀ L i j).count ≤ B.cap L+2 := by
  cases b₀ with
  | diagonal h => exact Nat.add_le_add_right (B.home_cap L h i j) _
  | edge d => exact Nat.add_le_add_right (poAdjacent_cap B L d i j) _

theorem entry_run (x : Context L) (i j : Fin (positiveLanes L)) :
    ComputesBits (B.entry b₀ L i.val j.val) (positiveContextBits x)
      (code (PositiveFixed.matrix (b₀.values x) i j)) := by
  cases b₀ with
  | diagonal h => exact (poPromote_run _).comp (B.home_run x h i.val j.val)
  | edge d => exact (poPromote_run _).comp (poAdjacent_run x d i.val j.val)

def row (b₀ : PositiveBlock) (L i : ℕ) : BinaryMap (positiveContextWidth L) (poRowWidth L) :=
  BinaryMap.tab (B.entry b₀ L i) (B.cap L+2) (B.entry_cap b₀ L i) (positiveLanes_pos L)

theorem row_count (L i : ℕ) :
    (B.row b₀ L i).count = (B.cap L+2)*positiveLanes L := rfl

theorem row_run (x : Context L) (i : Fin (positiveLanes L)) :
    ComputesBits (B.row b₀ L i.val) (positiveContextBits x)
      (pack (fun j => code (PositiveFixed.matrix (b₀.values x) i j))) :=
  ComputesBits.tab (B.entry_cap b₀ L i.val) (positiveLanes_pos L) (B.entry_run b₀ x i)

def matrix (b₀ : PositiveBlock) (L : ℕ) : BinaryMap (positiveContextWidth L) (poMatWidth L) :=
  BinaryMap.tab (B.row b₀ L) ((B.cap L+2)*positiveLanes L)
    (fun _ => le_rfl) (positiveLanes_pos L)

theorem matrix_count (L : ℕ) :
    (B.matrix b₀ L).count = (B.cap L+2)*positiveLanes L*positiveLanes L := rfl

theorem matrix_run (x : Context L) :
    ComputesBits (B.matrix b₀ L) (positiveContextBits x) (pmBits (PositiveFixed.matrix (b₀.values x))) :=
  ComputesBits.tab (D:=B.row b₀ L) (k:=(B.cap L+2)*positiveLanes L)
    (fun _ => le_rfl) (positiveLanes_pos L) (B.row_run b₀ x)

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Fields
section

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
    code (x,y) = join (code x) (code y) := by
  apply NandCompiler.bits_ext
  · intro i
    rw [NandCompiler.join_left]
    exact Fin.append_left _ _ i
  · intro i
    rw [NandCompiler.join_right]
    exact Fin.append_right _ _ i

theorem code_joined {X Y : Type} [BitCircuit.Encoding X] [BitCircuit.Encoding Y]
    {x : X} {y : Y} {A : BinaryMap n (width X)} {B : BinaryMap n (width Y)}
    {z : Bits n} (ha : ComputesBits A z (code x)) (hb : ComputesBits B z (code y)) :
    ComputesBits (A.pair B) z (code (x,y)) := by
  rw [pair_code]
  exact ha.pair hb

theorem assemble {x y : W p} {A B : BinaryMap n (widthOf p)}
    {z : Bits n} (ha : ComputesBits A z (code x)) (hb : ComputesBits B z (code y)) :
    ComputesBits (A.pair B) z (code (x,y)) := by
  rw [pair_code]
  exact ha.pair hb

def realMap (p : ℕ) := BinaryMap.fst (width_pos p) (widthOf p)
def imagMap (p : ℕ) := BinaryMap.snd (widthOf p) (width_pos p)

theorem realMap_run (x : C p) : ComputesBits (realMap p) (code x) (code x.1) := by
  rw [← Prod.eta x,pair_code]
  exact ComputesBits.fst (width_pos p) _ _

theorem imagMap_run (x : C p) : ComputesBits (imagMap p) (code x) (code x.2) := by
  rw [← Prod.eta x,pair_code]
  exact ComputesBits.snd (width_pos p) _ _

theorem realMap_print (hp : Small P) : WordPrinted (fun q => realMap (P q)) :=
  WordPrinted.fst (width_small hp).binary (width_small hp).binary (fun _ => width_pos _)

theorem imagMap_print (hp : Small P) : WordPrinted (fun q => imagMap (P q)) :=
  WordPrinted.snd (width_small hp).binary (width_small hp).binary (fun _ => width_pos _)

theorem wordMul_word (hp : Small P) : WordPrinted (fun q => wordMul (P q)) :=
  ⟨span_fast hp,(width_small hp).binary,wordMul_print hp⟩

def constC (n p : ℕ) (x : C p) := (constant n p x.1).pair (constant n p x.2)

theorem constC_run (z : Bits n) (x : C p) :
    ComputesBits (constC n p x) z (code x) :=
  assemble (p:=p) (constant_run z x.1) (constant_run z x.2)

theorem one_print (hn : Fast N) (hp : Small P) :
    WordPrinted (fun q => constC (N q) (P q) (ElementaryPower.one (P q))) :=
  (quant_print hn hp Exact.one).pair (quant_print hn hp Exact.zero)

theorem unit_print (hn : Fast N) (hp : Small P) :
    WordPrinted (fun q => constC (N q) (P q)
      (LinearOccupationError.round (P q) LinearOccupation.unit)) :=
  (constant_print (X:=fun q => quant (P q) (Real.exp (1/2))) hn hp (unit_fast hp)).pair
    (quant_print hn hp Exact.zero)

theorem factor_print (hn : Fast N) (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => constC (N q) (P q)
      (LinearOccupationError.round (P q) (LinearOccupationEval.factor (L q)))) :=
  (quant_print hn hp (Exact.one.div (Exact.two.mul (Exact.two.pow hl)))).pair
    (quant_print hn hp Exact.zero)

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Raw
section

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

theorem expansionMap_count (L a : ℕ) : (expansionMap L a).count = expansionFee L := rfl

theorem expansionMap_run (x d : Word L) (a : ℕ) :
    ComputesBits (expansionMap L a) (join (code x) (code d))
      (code (CBuildFixed.expansion L x d a)) := by
  apply sumMap_run (u:=fun k => monomial L x d k a)
  intro k hk
  rw [min_eq_left (show k ≤ CFourNumeric.degree L from Nat.le_of_lt_succ hk)]
  exact monoMap_run _ _ _ _

theorem expansionMap_print (hL : Small L') (ha : Small A') :
    WordPrinted (fun q => expansionMap (L' q) (A' q)) := by
  have hu := TMPair.unpair.fst
  apply sumMap_print (D:=fun q i => monoMap (L' q) (min i (CFourNumeric.degree (L' q))) (A' q))
    hL (doubleWidth_fast hL) (fun _ => doubleWidth_pos _) (monoFee_fast hL)
    (degrees_small hL).binary
  exact monoMap_print (hL.comp hu)
    (min_small TMPair.unpair.snd ((degree_small hL).comp hu)) (ha.comp hu)

theorem expansionFee_cost : IsPolynomial expansionFee := sumCost_poly monoFee_cost degrees_cost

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
    ComputesBits (rawMap L a) (rawBits x) (code (CBuildFixed.raw L a x)) := by
  let U := join (code x.2.2.1) (code x.2.2.2)
  let V := join (code x.2.1) U
  have fg := ComputesBits.fst (width_pos L) (code x.1) V
  have rest := ComputesBits.snd (tripleWidth_pos L) (code x.1) V
  have offset := (ComputesBits.fst (width_pos L) (code x.2.1) U).comp rest
  have pair := (ComputesBits.snd (doubleWidth_pos L) (code x.2.1) U).comp rest
  have inv := ((positiveInv_run L x.2.2.2).comp (ComputesBits.snd (width_pos L)
    (code x.2.2.1) (code x.2.2.2))).comp pair
  have exp := (expansionMap_run x.2.2.1 x.2.2.2 a.val).comp pair
  have u := (positiveMul_run L _ _).comp (offset.pair inv)
  have v := (positiveMul_run L _ _).comp (u.pair exp)
  exact (positiveMul_run L _ _).comp (fg.pair v)

theorem rawMap_print (hL : Small L') (ha : Fast (fun q => (a' q).val)) :
    WordPrinted (fun q => rawMap (L' q) (a' q)) := by
  have hw := (width_small hL).binary
  have hd := doubleWidth_fast hL
  have ht := tripleWidth_fast hL
  have fg := WordPrinted.fst hw ht (fun _ => width_pos _)
  have rest := WordPrinted.snd hw ht (fun _ => tripleWidth_pos _)
  have offset := (WordPrinted.fst hw hd (fun _ => width_pos _)).comp rest
  have pair := (WordPrinted.snd hw hd (fun _ => doubleWidth_pos _)).comp rest
  have inv := ((inv_print hL).comp (WordPrinted.snd hw hw (fun _ => width_pos _))).comp pair
  have exp := (expansionMap_print hL
    (bounded_small ha (degrees_small hL) (fun q => (a' q).isLt.le))).comp pair
  have u := (mul_print hL).comp (offset.pair inv)
  have v := (mul_print hL).comp (u.pair exp)
  exact (mul_print hL).comp (fg.pair v)

def rawFee (L : ℕ) :=
  let d := (0+0 : ℕ)
  let v := d+(0+(positiveInv L).count)
  let u := d+v+(positiveMul L).count
  let t := u+(d+expansionFee L)+(positiveMul L).count
  0+t+(positiveMul L).count

theorem rawMap_count (L : ℕ) (a : Deg L) : (rawMap L a).count = rawFee L := rfl

theorem rawFee_cost : IsPolynomial rawFee := by
  have h := const 0
  have d := h.add h
  have v := d.add (h.add positiveInv_cost)
  have u := (d.add v).add positiveMul_cost
  have t := (u.add (d.add expansionFee_cost)).add positiveMul_cost
  exact (h.add t).add positiveMul_cost

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Choice
section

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
    ComputesBits (positiveChoose A P Q) x (if b then y else z) :=
  (positiveMux_run P.pos b y z).comp (ha.pair (hp.pair hq))

theorem positiveChoose_print {A : ∀ q, BinaryMap (f q) 1} {P Q : ∀ q, BinaryMap (f q) (g q)}
    (hf : Fast f) (hg : Fast g) (ha : BinaryPrinted A) (hp : BinaryPrinted P) (hq : BinaryPrinted Q) :
    BinaryPrinted (fun q => positiveChoose (A q) (P q) (Q q)) :=
  (positiveMux_print hg (fun q => (P q).pos)).comp
    (ha.pair (hp.pair hq hf hg) hf (fast_const 1)) hf (nplus (fast_const 1) (nplus hg hg))

def positiveAnd (A B : BinaryMap n 1) :=
  positiveChoose A B (positiveFlag n false)

theorem positiveAnd_run {x : Bits n} {b c : Bool} {A B : BinaryMap n 1}
    (ha : ComputesBits A x (positiveBool b)) (hb : ComputesBits B x (positiveBool c)) :
    ComputesBits (positiveAnd A B) x (positiveBool (b && c)) := by
  have he := positiveChoose_run ha hb (positiveFlag_run x false)
  cases b <;> exact he

theorem positiveAnd_print {A B : ∀ q, BinaryMap (f q) 1} (hf : Fast f)
    (ha : BinaryPrinted A) (hb : BinaryPrinted B) :
    BinaryPrinted (fun q => positiveAnd (A q) (B q)) :=
  positiveChoose_print hf (fast_const 1) ha hb (positiveFlag_print hf false)

def positiveId (hn : 0<n) : BinaryMap n n := BinaryMap.wiring hn id (fun _ hi => hi)
theorem positiveId_run (hn : 0<n) (x : Bits n) : ComputesBits (positiveId hn) x x :=
  fun _ hx _ => reads_seq hx
theorem positiveId_print (hn : ∀ q, 0<f q) : BinaryPrinted (fun q => positiveId (hn q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hi => hi⟩

def positiveZeros (n : ℕ) (hm : 0<m) := positiveConst n hm 0
theorem positiveZeros_run (x : Bits n) (hm : 0<m) {y : Bits m} (hy : ∀ i, y i = false) :
    ComputesBits (positiveZeros n hm) x y := by
  have he : code (BitVec.ofNat m 0)=y := by
    funext i
    rw [hy]
    change (BitVec.ofNat m 0).getLsbD i = false
    simp
  rw [← he]
  exact positiveConst_run x hm 0
theorem positiveZeros_print (hf : Fast f) (hm : ∀ q, 0<g q) :
    BinaryPrinted (fun q => positiveZeros (f q) (hm q)) :=
  positiveConst_print hf hm (fast_const 0)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Outputs TM
section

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
    Fast (fun q => pmCFee (f q) (e q)) :=
  nplus (pmIFee_fast hf he) (nplus (pmTripleFee_fast hf he) (pmTableFee_fast hf he))

theorem pmCBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmCBank (l q) (f q) (e q)) :=
  fun {_} hi {_} hj {_} hb =>
    pmTableBank_fast (nplus (nplus hl (pmIFee_fast hf he)) (pmTripleFee_fast hf he)) hf he hi hj hb

theorem pmCombine_fast {P' : ℕ → PMat} (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') (hp : PMFast P') :
    TableRows (fun q => pmCombine (l q) (g q) (f q) (e q) (D' q) (E' q) (F' q) (P' q)) := by
  intro i hi
  have ha := pmIFee_fast hf he
  have hb := pmTripleFee_fast hf he
  have hn := nplus hl ha
  exact concat_fast ha (pmInverse_fast hl hg hf he hd hx (fun {_} _ {_} _ {_} _ => hg))
    (concat_fast hb (pmTriple_fast hn hg hf he hy (pmINum_fast hl hf he) hp)
      (pmTable_fast (nplus hn hb) hg hf he (pmTripleBank_fast hn hg hf he)
        (pmIDen_fast hl hg hf he))) hi

theorem pmPrecision_fast (hu : Fast u) : Fast (fun q => 12*u q+1) :=
  nplus (nprod (fast_const 12) hu) (fast_const 1)

theorem pmAFee_fast (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => pmAFee (f q) (e q) (u q)) :=
  nplus (pmIFee_fast hf he) (pmFinalFee_fast (pmV_fast hf he) (pmPrecision_fast hu))

theorem pmAWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    TableBits (fun q => pmAWord (l q) (f q) (e q) (u q)) :=
  fun {_} hi => pmFinalWord_fast (nplus hl (pmIFee_fast hf he))
    (pmV_fast hf he) (pmPrecision_fast hu) hi

theorem pmAnswer_fast {a b : ℕ → ℕ} (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hu : Fast u) (ha : Fast a) (hb : Fast b)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') :
    TableRows (fun q => pmAnswer (l q) (g q) (f q) (e q) (u q) (a q) (b q) (D' q) (E' q) (F' q)) := by
  intro i hi
  have hm := pmIFee_fast hf he
  have hp := pmP_fast hf he
  exact concat_fast hm (pmInverse_fast hl hg hf he hd hx hy)
    (pmFinal_fast (nplus hl hm) hg (pmV_fast hf he) (pmPrecision_fast hu)
      (pmShift_fast hg hp he (pmINum_fast hl hf he ha hb))
      (pmShift_fast hg hp (fast_const 1) (pmIDen_fast hl hg hf he))) hi

end FourierSchur.SmallUniform

end
end
