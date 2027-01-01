import Reference.Uniformity.PositiveMatrixDifference
import Reference.Uniformity.PositiveFixedAtoms
import Reference.Uniformity.LetterEncoding
import Reference.CircuitAssembly.Dyadic

-- Small Uniform Chronology Positive Scan Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Correctness of deterministic slot merging at the next occupied site -/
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

open CBuildScan (Good bucket prior hit hit_iff hit_slot total_eq mem_bucket bucket_none)
open CFourSlots (slot own)
open CFourKernel (Sites rank)
variable {A : Sites m L} {b' : Bool} {i' j' : Fin m} {q : SlotState L}

theorem positiveStep_slot (z : SiteInfo L) (h : Good A b' j' q)
    (hij : rank b' i'=rank b' j'+1) (hz : z.1.toNat = A.tick b' i') (t : Code L) :
    ((positiveStep q z t).1 = true ↔ (bucket A b' i' t).Nonempty) ∧
    ∃ k, rank b' k ≤ rank b' i' ∧ A.tick b' k = (positiveStep q z t).2.1.toNat ∧
      (if (positiveStep q z t).1 then slot A b' i' k = t else k = i') := by sorry

theorem positiveStep_good (z : SiteInfo L) (h : Good A b' j' q)
    (hij : rank b' i'=rank b' j'+1) (hz : z.1.toNat = A.tick b' i')
    (hp : ∀ a, (z.2 a).toNat = A.tick b' i' ^ a.val) :
    Good A b' i' (positiveStep q z) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All output entries from one common inverse computation -/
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

def pmTableFee (r w : ℕ) := pmFee r (pmRatioFee (pmV r w) w)
def pmTableBank (n r w i j : ℕ) :=
  pmRatioWord (pmAt n r (pmRatioFee (pmV r w) w) i j) (pmV r w) w
def pmTable (n z r w : ℕ) (D : PMat) (X : ℕ → ℕ) :=
  let t := pmV r w
  let a := pmRatioFee t w
  pmGrid r a (fun i j =>
    pmRatio (pmAt n r a i j) z t w (D i j) (pmShift z (pmP r w) w X))

theorem pmTable_before (n r w : ℕ) :
    PMReady (n+pmTableFee r w) r (2*w+4) (pmTableBank n r w) := by sorry

theorem pmTable_safe (hz : z+2≤n) (hd : PMReady n r (pmV r w) D) (hx : Accepts n (pmP r w) X) :
    Live n (pmTableFee r w) (pmTable n z r w D X) := by sorry

theorem pmTable_run (Q : State (Fin r) w) (hz : FixedPair v z)
    (hd : PMRead v D (fun i j => CTwoRoundWords.num i j Q)) (hx : Stores v X Q.2.2)
    (hr : Runs n (pmTableFee r w) (pmTable n z r w D X) v) :
    PMRead v (pmTableBank n r w) (fun i j => CTwoRound.entry i j Q) := by sorry

theorem pmTableFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmTableFee (f q) (e q)) := by sorry

theorem pmTableBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmTableBank (l q) (f q) (e q)) := by sorry

theorem pmTable_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : TableBits S) :
    TableRows (fun q => pmTable (l q) (g q) (f q) (e q) (D' q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Divide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical division primitive computes every rounded factor exactly -/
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

open ElementaryRatio ElementaryBits

theorem rfQuotient_floor (p : ℕ) (z : Pair w) (hy : z.2.toInt ≠ 0) :
    (division p z).2.toNat = ⌊abs ((z.1.toInt:ℝ)/z.2.toInt)*2^p⌋₊ := by sorry

def rfDenPart (x y : ℕ) : ℤ := if x=0 ∨ x=y then 1 else (x:ℤ)-y
def rfNumPart (x y : ℕ) : ℤ := if x=0 ∨ x=y then 1 else (x:ℤ)-y+1

theorem rfDenPart_ne (x y : ℕ) : rfDenPart x y ≠ 0 := by sorry

theorem rfFraction (x y : ℕ) : (rfNumPart x y:ℝ) / rfDenPart x y = rfFactor x y := by sorry

theorem rfDivide (hw : 0<w) (x y P : ℕ)
    (h₁ : SmallInt w ((P:ℤ)*rfNumPart x y)) (h₂ : SmallInt w (rfDenPart x y)) :
    (division 0 (BitVec.ofInt w ((P:ℤ)*rfNumPart x y),BitVec.ofInt w (rfDenPart x y))).2.toNat =
      ⌊(P:ℝ)*rfFactor x y⌋₊ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Home
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dispatch and evaluation for the three diagonal blocks -/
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

def poVote (L : ℕ) (h : Option Bool) (c : Bool) :=
  if h=none then poHalf L else if h=some c then poOne L else poZero L

theorem poVote_run (x : Context L) (h : Option Bool) (c : Bool) :
    ComputesBits (poVote L h c) (positiveContextBits x) (code
      (if h=none then CBuildBlocks.half L else if h=some c then CBuildBlocks.one L else 0)) := by sorry

theorem poVote_print (hl : Fast l) (h : Option Bool) {c : ℕ → Bool} (hc : Fast c) :
    BinaryPrinted (fun q => poVote (l q) h (c q)) := by sorry

theorem poVote_count (L : ℕ) (h : Option Bool) (c : Bool) :
    (poVote L h c).count = 2 := by sorry

namespace PositiveWeights
variable (B : PositiveWeights)

def home (L : ℕ) (h : Option Bool) (i j : ℕ) : poScalar L :=
  if i=0 then
    if j=0 then poZero L else if j<3 then poVote L h (poBit j) else poZero L
  else if i<3 then
    if j=0 then poMinus (B.base L (poBit i)) else
      if j<3 then if poBit i=poBit j then poOne L else poZero L
      else poMinus (B.coeff L (poBit i) (poSide L j) (poSlot L j) (poDegree L j))
  else if j=0 then
    if poSlot L i = none then poInitial L (poSide L i) (poDegree L i) else poZero L
  else if j<3 then poZero L
  else if poSide L i=poSide L j ∧ poSlot L i=poSlot L j ∧ poDegree L i=poDegree L j
    then poOne L else poZero L

theorem home_run (x : Context L) (h : Option Bool) (i j : ℕ) :
    ComputesBits (B.home L h i j) (positiveContextBits x) (code
      (PositiveFixed.home L h x (positiveLane L i) (positiveLane L j))) := by sorry

theorem home_cap (L : ℕ) (h : Option Bool) (i j : ℕ) :
    (B.home L h i j).count ≤ B.cap L := by sorry

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Atoms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed-point bit family for arbitrary fractional precision. -/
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

abbrev widthOf (p : ℕ) := 2*p+4
abbrev span (p : ℕ) := widthOf p + widthOf p

theorem width_pos (p : ℕ) : 0 < widthOf p := by sorry

theorem span_pos (p : ℕ) : 0 < span p := by sorry

theorem width_small (hp : Small P) : Small (fun q => widthOf (P q)) := by sorry

theorem span_fast (hp : Small P) : Fast (fun q => span (P q)) := by sorry

theorem width_cost : IsPolynomial widthOf := by sorry

variable {L : ℕ} {L' f : ℕ → ℕ}
def constant (n L : ℕ) (x : W L) : BinaryMap n (widthOf L) :=
  ⟨2,firstPair,fixedWord n x.toNat,width_pos L,firstPair_safe n,fixedWord_safe _ _ _⟩

theorem constant_run (z : Bits n) (x : W L) :
    ComputesBits (constant n L x) z (code x) := by sorry

theorem constant_print {X : ∀ q, W (L' q)} (hf : Fast f) (hL : Small L')
    (hx : Fast (fun q => (X q).toNat)) :
    WordPrinted (fun q => constant (f q) (L' q) (X q)) := by sorry

theorem zero_print (hf : Fast f) (hL : Small L') :
    WordPrinted (fun q => constant (f q) (L' q) 0) := by sorry

theorem quant_print {X : ℕ → ℝ} (hf : Fast f) (hL : Small L') (hx : Exact X) :
    WordPrinted (fun q => constant (f q) (L' q) (quant (L' q) (X q))) := by sorry

def addMap (L : ℕ) : BinaryMap (widthOf L+widthOf L) (widthOf L) :=
  let w := widthOf L
  ⟨sumFee w,sumRows (w+w) id (fun i => w+i),sumWord (w+w),width_pos L,
    sum_safe (fun _ hi => hi.trans_le (Nat.le_add_right ..)) (seq_at w w),sum_before _ _⟩

def subMap (L : ℕ) : BinaryMap (widthOf L+widthOf L) (widthOf L) :=
  let w := widthOf L
  let z := w+w
  ⟨2+diffFee w,concatAt 2 firstPair (diffRows (z+2) z w id (fun i => w+i)),diffWord (z+2) w,
    width_pos L,concat_safe (firstPair_safe _) (diff_safe le_rfl
      (fun i hi => hi.trans_le ((Nat.le_add_right w w).trans (Nat.le_add_right ..)))
      ((seq_at w w).weaken (Nat.le_add_right ..))),
    by rw [← Nat.add_assoc];exact diff_before _ _⟩

theorem addMap_run (x y : W L) :
    ComputesBits (addMap L) (join (code x) (code y)) (code (x+y)) := by sorry

theorem subMap_run (x y : W L) :
    ComputesBits (subMap L) (join (code x) (code y)) (code (x-y)) := by sorry

theorem addMap_print (hL : Small L') : WordPrinted (fun q => addMap (L' q)) := by sorry

theorem subMap_print (hL : Small L') : WordPrinted (fun q => subMap (L' q)) := by sorry

theorem addMap_cost : IsPolynomial (fun L => (addMap L).count) := by sorry

theorem subMap_cost : IsPolynomial (fun L => (subMap L).count) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan History
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both directional histories restart at the exact list boundaries -/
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

open CBuildScan (Good first route rank_range position position_rank)
open CBuildLists (chain)
open CFourKernel (rank)

def positiveAdvance (z : SiteInfo L) (b : Bool) (q : SlotState L) : Half L :=
  ((z,if b then positiveStep q z else first L z),
    if b then route L (q,z) else fun _ _ => false)

def positiveZero (L : ℕ) : Half L :=
  (((0,fun _ => 0),CBuildScan.blank L),fun _ _ => false)

noncomputable def positiveHistory (x : RawInput m L) (b : Bool) : ℕ → Half L
  | 0 => positiveZero L
  | k+1 =>
    let u := CBuildScan.feed b (chain m L b x) k
    positiveAdvance u.1 u.2 (positiveHistory x b k).1.2

def positiveContexts (x : RawInput m L) (i : Fin m) (b : Bool) : Half L :=
  positiveHistory x b (rank b i+1)

theorem positiveContexts_eq (x : RawInput m L) (i : Fin m) (b : Bool) :
    positiveContexts x i b =
      positiveAdvance (chain m L b x i).1 (chain m L b x i).2
        (positiveHistory x b (rank b i)).1.2 := by sorry

open COneLaw (Lists)
open CBuildLists (sites encoded flag encoded_tick encoded_powers link rank_prev Valid)
open CBuildScan (first_good route_good)

variable (p : Lists m n) (hN : 32*n ≤ 2^L) (a : Fin p.count)
theorem positiveGood (b : Bool) (i : Fin (p.len a)) :
    Good (sites p hN a) b i (positiveContexts (encoded p L) (p.ix ⟨a,i⟩) b).1.2 := by sorry

theorem positiveValid (i : Fin (p.len a)) :
    Valid (sites p hN a) i (positiveContexts (encoded p L) (p.ix ⟨a,i⟩)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact binary wire order of both matrix coordinates -/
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

def pmPorts (n r w i : ℕ) := wordAt (n+(r*(2*w+4))*i) (2*w+4)
def pmWrite (r w : ℕ) (D : PMat) :=
  interleave (r*(2*w+4)) (fun i => interleave (2*w+4) (D i))

theorem pmPorts_before (n r w : ℕ) :
    PMReady (n+pmWidth r w) r (2*w+4) (pmPorts n r w) := by sorry

theorem pmPorts_read {M : CTwoRound.M (Fin r) w} (hx : AtBits v n (pmBits M)) :
    PMRead v (pmPorts n r w) M := by sorry

theorem pmWrite_safe (hh : PMReady n r (2*w+4) D) :
    Accepts n (pmWidth r w) (pmWrite r w D) := by sorry

theorem pmWrite_read {M : CTwoRound.M (Fin r) w} (hh : PMRead v D M) :
    Reads v (pmWrite r w D) (pmBits M) := by sorry

theorem pmPorts_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmPorts (l q) (f q) (e q)) := by sorry

theorem pmWrite_fast (hf : Fast f) (he : Fast e) (hd : PMFast D') :
    TableBits (fun q => pmWrite (f q) (e q) (D' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single short register width suffices for signed factors and the entire product -/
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

def rfSpan (a b : ℕ) := b+2*(a+1)
def rfWidth (a b p : ℕ) := judgeWidth 1 (rfSpan a b) p

theorem rfSpan_cap (hn : n<2^a) (b : ℕ) :
    2^b*(2*n+1)*(2*n+1) ≤ 2^rfSpan a b := by sorry

theorem rfWidth_large (a b p : ℕ) :
    3<rfWidth a b p ∧ a≤rfWidth a b p ∧ p≤rfWidth a b p ∧ rfSpan a b < rfWidth a b p-1 := by sorry

structure StripWidth (n b w : ℕ) : Prop where
  size : 3<w
  bound : 2^b*(2*n+1)*(2*n+1)<2^(w-1)

theorem rfWidth_fit (hn : n<2^a) (b p : ℕ) :
    StripWidth n b (rfWidth a b p) := by sorry

theorem StripWidth.mid (hw : StripWidth n b w) : 2^b*(2*n+1)<2^(w-1) := by sorry

theorem StripWidth.short (hw : StripWidth n b w) : 2*n+1<2^(w-1) := by sorry

theorem rfDivide_step (hw : StripWidth n b w) (hv : StripTape n V)
    (hy : r≤2*n) (hj : j<n) :
    (ElementaryRatio.division 0
      (BitVec.ofInt w ((rfAcc V r b j:ℤ)*rfNumPart (V j) r),
       BitVec.ofInt w (rfDenPart (V j) r))).2.toNat = rfAcc V r b (j+1) := by sorry

theorem rfAcc_fits (hw : StripWidth n b w) (hv : StripTape n V)
    (y : ℕ) (hj : j≤n) : rfAcc V y b j < 2^w := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Home TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One generator for all diagonal matrix entries -/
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

theorem poDegree_eq {a b : ∀ q, Deg (l q)}
    (ha : Fast (fun q => (a q).val)) (hb : Fast (fun q => (b q).val)) :
    Fast (fun q => decide (a q=b q)) := by sorry

theorem poNone_fast (hl : Fast l) :
    Fast (fun q => (positiveIndex (L:=l q) none).val) := by sorry

namespace PositiveWeights
variable (B : PositiveWeights)

theorem home_print (hl : Small l) (h : Option Bool) (hi : Fast i') (hj : Fast j') :
    BinaryPrinted (fun q => B.home (l q) h (i' q) (j' q)) := by sorry

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Euler
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact dyadic floors of exp(1). The partial sum through n has denominator dividing n!, and its positive remainder is strictly below one unit of that denominator. -/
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

def partialE (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), 1 / (i.factorial:ℝ)

theorem partialE_int (n : ℕ) : ∃ m : ℤ, partialE n * n.factorial = (m:ℝ) := by sorry

theorem partialE_floor (hn : 2 ≤ n) :
    ⌊Real.exp 1 * (n.factorial:ℝ)⌋ = ⌊partialE n * n.factorial⌋ := by sorry

theorem pow_factor (n : ℕ) : 2^n ∣ (2*n).factorial := by sorry

theorem scaled_floor (p : ℕ) :
    ⌊Real.exp 1 * (2:ℝ)^p⌋ = ⌊partialE (2*(p+1)) * (2:ℝ)^p⌋ := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Dag Mul
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A double-width signed product followed by the fixed-point arithmetic shift. -/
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

open PositiveElementary (package initial_fast signedSlice_stores mulFee_poly)
def wordMul (L : ℕ) : BinaryMap (widthOf L + widthOf L) (widthOf L) :=
  let n := widthOf L+widthOf L
  let d := 2*widthOf L+2
  let hl : Accepts (n+2) (widthOf L) id := fun _ hi => hi.trans_le (by unfold n; omega)
  let hr : Accepts (n+2) (widthOf L) (fun i => widthOf L+i) :=
    fun i hi => (Nat.add_lt_add_left hi (widthOf L)).trans_le (Nat.le_add_right ..)
  package (L) (mul_safe (by omega : n < n+2)
    (signHigh_safe (width_pos L) hl d) (signHigh_safe (width_pos L) hr d))
    (beyond_safe (a:=L) (mul_before (n+2) d) (by unfold d widthOf; omega))

theorem wordMul_run (L : ℕ) (x y : W L) :
    ComputesBits (wordMul L) (join (code x) (code y)) (code (mul x y)) := by sorry

theorem wordMul_print_fast {L : ℕ → ℕ} (hL : Fast L) :
    BinaryPrinted (fun a => wordMul (L a)) := by sorry

theorem wordMul_print {L : ℕ → ℕ} (hL : Small L) :
    BinaryPrinted (fun a => wordMul (L a)) := by sorry

theorem wordMul_cost : IsPolynomial (fun L => (wordMul L).count) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end
