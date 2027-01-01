import Reference.Uniformity.RefinementEnvelope
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Uniformity.LetterEncoding
import Reference.TensorPowers.ControlledTransform

-- Small Uniform Chronology Positive Matrix Difference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two diagonal subtractions, followed by signed extension -/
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

def pmDiffFee (r w : ℕ) := pmFee r (diffFee w)
def pmDBank (n r w i j : ℕ) := diffWord (pmAt n r (diffFee w) i j) w
def pmDiff (n z r w : ℕ) (D E : PMat) :=
  pmGrid r (diffFee w) (fun i j => diffRows (pmAt n r (diffFee w) i j) z w (D i j) (E i j))

theorem pmDiff_before (n r w : ℕ) :
    PMReady (n+pmDiffFee r w) r w (pmDBank n r w) := by sorry

theorem pmDiff_safe (hz : z+2≤n) (hd : PMReady n r w D) (he : PMReady n r w E) :
    Live n (pmDiffFee r w) (pmDiff n z r w D E) := by sorry

theorem pmDiff_run (hz : FixedPair v z) (hd : PMRead v D M) (he : PMRead v E U)
    (hr : Runs n (pmDiffFee r w) (pmDiff n z r w D E) v) :
    PMRead v (pmDBank n r w) (fun i j => M i j - U i j) := by sorry

theorem pmDiffFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmDiffFee (f q) (e q)) := by sorry

theorem pmDBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmDBank (l q) (f q) (e q)) := by sorry

theorem pmDiff_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') :
    TableRows (fun q => pmDiff (l q) (g q) (f q) (e q) (D' q) (E' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact agreement with the normalized conditional branch law, including dead branches -/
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

open SchurCode (rowMajor)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open StripLaw (pool branch next_mem mem_pool content_separates branch_sum)

theorem rfTape_partial (ha : rfSeparated A) {c : Cell μ} (hc : c∈A) :
    rfPartial (rfTape A) (rfCode c) n =
      ∏ e ∈ A.erase c, (1+((content e:ℝ)-content c)⁻¹) := by sorry

theorem rfTape_probability (ha : rfSeparated A) {c : Cell μ} (hc : c∈A) :
    rfProb (rfTape A) n (rfTape A (rfIndex c)) = branch A c := by sorry

theorem rfTape_amplitude (ha : rfSeparated A) {c : Cell μ} (hc : c∈A) :
    rfAmp (rfTape A) n (rfIndex c) = Real.sqrt (branch A c) := by sorry

theorem rfTape_column (ha : rfSeparated A) (hp : A.Nonempty) (hn : n<2^a) :
    StripColumn n a (rfTape A) := by sorry

theorem rfPool_column (ht : Refines G T) (l : Fin n) :
    StripColumn n (bits n) (rfTape (pool G T l)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Static
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed-point constants and nonnegative integer embedding -/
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

abbrev poScalar (L : ℕ) := BinaryMap (positiveContextWidth L) (CBuildFixed.w L)

theorem poWidth_pos (L : ℕ) : 0<CBuildFixed.w L := by sorry

def poZero (L : ℕ) : poScalar L :=
  poWire (poWidth_pos L) (X:=fun _ => positiveContextWidth L) (fun _ _ => by dsimp;omega)

def poPower (L j : ℕ) : poScalar L := poWire (poWidth_pos L) (power_safe le_rfl j _)

def poOne (L : ℕ) := poPower L (CBuildFixed.p L)
def poHalf (L : ℕ) := poPower L (CBuildFixed.p L - 1)

theorem poZero_run (x : Context L) :
    ComputesBits (poZero L) (positiveContextBits x) (code (0 : Scalar L)) := by sorry

theorem poPower_run (x : Context L) (j : ℕ) :
    ComputesBits (poPower L j) (positiveContextBits x)
      (code (BitVec.ofInt (CBuildFixed.w L) (2^j))) := by sorry

theorem poOne_run (x : Context L) :
    ComputesBits (poOne L) (positiveContextBits x) (code (CBuildBlocks.one L)) := by sorry

theorem poHalf_run (x : Context L) :
    ComputesBits (poHalf L) (positiveContextBits x) (code (CBuildBlocks.half L)) := by sorry

theorem poZero_print (hl : Fast l) : BinaryPrinted (fun q => poZero (l q)) := by sorry

theorem poPower_print (hl : Fast l) (he : Fast e) :
    BinaryPrinted (fun q => poPower (l q) (e q)) := by sorry

theorem poOne_print (hl : Fast l) : BinaryPrinted (fun q => poOne (l q)) := by sorry

theorem poHalf_print (hl : Fast l) : BinaryPrinted (fun q => poHalf (l q)) := by sorry

def poEncode (L n : ℕ) : BinaryMap n (CBuildFixed.w L) :=
  poWire (poWidth_pos L)
    (shifted_safe (z:=n) (by omega) (zeroHigh_safe (z:=n) (by omega)
      ((seq_safe n).weaken (Nat.le_add_right _ _)) _) (CBuildFixed.p L))

theorem poEncode_run (L : ℕ) (x : BitVec n) :
    ComputesBits (poEncode L n) (code x) (code (ElementaryFixed.ofNatWord (CBuildFixed.p L) x)) := by sorry

theorem poEncode_print (hl : Fast l) (hf : Fast f) :
    BinaryPrinted (fun q => poEncode (l q) (f q)) := by sorry

theorem poEncode_bool (L : ℕ) (b : Bool) :
    ComputesBits (poEncode L 1) (fun _ : Fin 1 => b) (code (if b then CBuildBlocks.one L else 0)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform construction of the scaled inverse for a Schur complement -/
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

def pmIFee (r w : ℕ) :=
  pmDiffFee r (wide w) + (pmDiffFee r (wide w) + pmDetFee r (pmP r w))
def pmIAt (n r w : ℕ) := n+pmDiffFee r (wide w)+pmDiffFee r (wide w)
def pmINum (n r w : ℕ) := pmNumBank (pmIAt n r w) r (pmP r w)
def pmIDen (n z r w : ℕ) := pmDenWord (pmIAt n r w) z r (pmP r w)
def pmInverse (n z r w : ℕ) (D E F : PMat) :=
  let t := wide w
  let u := pmDiffFee r t
  let a := n+u
  let high := pmHigh (2*w+4)
  concatAt u (pmDiff n z r t (high D) (high E))
    (concatAt u (pmDiff a z r t (pmDBank n r t) (high F))
      (pmDet (pmIAt n r w) z r (pmP r w) (pmHigh t (pmDBank a r t))))

theorem pmInverse_before (hz : z<n) (r w : ℕ) :
    PMReady (n+pmIFee r w) r (pmP r w) (pmINum n r w) ∧
      Accepts (n+pmIFee r w) (pmP r w) (pmIDen n z r w) := by sorry

theorem pmInverse_safe (hz : z+2≤n) (hd : PMReady n r (2*w+4) D)
    (he : PMReady n r (2*w+4) E) (hf : PMReady n r (2*w+4) F) :
    Live n (pmIFee r w) (pmInverse n z r w D E F) := by sorry

theorem pmInverse_run {D₀ E₀ F₀ : CTwoRound.M (Fin r) w} (hr : 0<r)
    (hz : FixedPair v z) (hd : PMRead v D D₀) (he : PMRead v E E₀) (hf : PMRead v F F₀)
    (hh : Runs n (pmIFee r w) (pmInverse n z r w D E F) v) :
    PMRead v (pmINum n r w) (CTwoDet.compute (CTwoRoundMatrix.triple D₀ E₀ F₀)).1 ∧
      Stores v (pmIDen n z r w) (CTwoDet.compute (CTwoRoundMatrix.triple D₀ E₀ F₀)).2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Positive prefix amplitudes without a choice of representative for prefix classes -/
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

open SchurCode (rowMajor)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open StripLaw (pool fibre child next_mem mem_pool content_separates branch_sum
  dead_branch mem_fibre prefixProb prefix_step prefix_eq pool_eq)
variable {R : BlockFlow N} {F : ℕ → SYT μ → Space N}

theorem BlockFlow.finite {α : Type} (s : Finset α) {x y : α → Space N}
    (h : ∀ i∈s, R.step (x i) (y i)) : R.step (∑ i∈s,x i) (∑ i∈s,y i) := by sorry

def rfPrefix (G : SSYT μ d) (T : SYT μ) (k : ℕ) := Real.sqrt (prefixProb G T k)

theorem rfPrefix_next (ht : Refines G T) {c : Cell μ} (hc : c∈pool G T l)
    (hu : U∈child G T l c) :
    rfPrefix G U (l.val+1) =
      rfPrefix G T l.val * rfAmp (rfTape (pool G T l)) n (rfIndex c) := by sorry

theorem rfPrefix_last (ht : Refines G T) :
    rfPrefix G T n = (Canonical.vectors μ G).coeff T := by sorry

def StripTransfer (G : SSYT μ d) (l : Fin n) (R : BlockFlow N)
    (F : ℕ → SYT μ → Space N) : Prop :=
  ∀ T, Refines G T → ∃ Y : Cell μ → Space N,
    R.step (F l.val T) (∑ c ∈ pool G T l, (rfAmp (rfTape (pool G T l)) n (rfIndex c):ℂ) • Y c)
      ∧ ∀ c, ∀ U∈child G T l c, Y c=F (l.val+1) U

def StripCompletion (G : SSYT μ d) (k : ℕ) (R : BlockFlow N)
    (F : ℕ → SYT μ → Space N) : Prop :=
  ∀ T, Refines G T → R.step ((rfPrefix G T k:ℂ) • F k T)
    (∑ U ∈ fibre G T k, ((Canonical.vectors μ G).coeff U:ℂ) • F n U)

theorem stripCompletion_last (G : SSYT μ d) (F : ℕ → SYT μ → Space N) :
    StripCompletion G n (BlockFlow.strict []) F := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Access
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Direct binary addresses into the two directional scan halves -/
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

variable {c : Bool} {s' t' : ∀ q, Code (l q)} {a' : ∀ q, Deg (l q)} {b' : ℕ → Bool}

def poHead (L : ℕ) (c : Bool) := if c then positiveHalfWidth L else 0

theorem poHead_fit (L : ℕ) (c : Bool) : poHead L c + positiveHalfWidth L ≤ positiveContextWidth L := by sorry

theorem poHead_at {x : Context L} (h : AtBits v 0 (positiveContextBits x)) (c : Bool) :
    AtBits v (poHead L c) (positiveHalfBits (x c)) := by sorry

theorem poHead_fast (hl : Fast l) (hb : Fast b') :
    Fast (fun q => poHead (l q) (b' q)) := by sorry

def poPowerStart (L : ℕ) (b : Bool) (a : Deg L) :=
  poHead L b + (L+2) + positivePowerWidth L*a.val

theorem poPowerStart_fit (L : ℕ) (b : Bool) (a : Deg L) :
    poPowerStart L b a + positivePowerWidth L ≤ positiveContextWidth L := by sorry

def poReadPower (L : ℕ) (b : Bool) (a : Deg L) :
    BinaryMap (positiveContextWidth L) (positivePowerWidth L) :=
  BinaryMap.slice (Nat.succ_pos _) (poPowerStart L b a) (poPowerStart_fit L b a)

theorem poReadPower_run (x : Context L) (b : Bool) (a : Deg L) :
    ComputesBits (poReadPower L b a) (positiveContextBits x) (code ((x b).1.1.2 a)) := by sorry

theorem poReadPower_print (hl : Fast l) (hb : Fast b') (ha : Fast (fun q => (a' q).val)) :
    BinaryPrinted (fun q => poReadPower (l q) (b' q) (a' q)) := by sorry

def poRouteStart (L : ℕ) (b : Bool) (t s : Code L) :=
  poHead L b + (positiveSiteWidth L + positiveStateWidth L) +
    ((positiveIndex s).val+positiveCodes L*(positiveIndex t).val)

theorem poRouteStart_fit (L : ℕ) (b : Bool) (t s : Code L) :
    poRouteStart L b t s + 1 ≤ positiveContextWidth L := by sorry

def poReadRoute (L : ℕ) (b : Bool) (t s : Code L) : BinaryMap (positiveContextWidth L) 1 :=
  BinaryMap.slice (by decide) (poRouteStart L b t s) (poRouteStart_fit L b t s)

theorem poReadRoute_run (x : Context L) (b : Bool) (t s : Code L) :
    ComputesBits (poReadRoute L b t s) (positiveContextBits x) (fun _ : Fin 1 => (x b).2 t s) := by sorry

theorem poReadRoute_print (hl : Fast l) (hb : Fast b')
    (ht : Fast (fun q => (positiveIndex (t' q)).val))
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    BinaryPrinted (fun q => poReadRoute (l q) (b' q) (t' q) (s' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Inverse TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing the inverse computation and both ports -/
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

theorem pmIFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmIFee (f q) (e q)) := by sorry

theorem pmIAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmIAt (l q) (f q) (e q)) := by sorry

theorem pmINum_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmINum (l q) (f q) (e q)) := by sorry

theorem pmIDen_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => pmIDen (l q) (g q) (f q) (e q)) := by sorry

theorem pmInverse_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') :
    TableRows (fun q => pmInverse (l q) (g q) (f q) (e q) (D' q) (E' q) (F' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Completion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent completion from any prefix by descending induction over the true refinement fibres -/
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

open SchurCode (rowMajor)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open StripLaw (pool fibre child next_mem mem_pool content_separates branch_sum
  dead_branch mem_fibre prefixProb prefix_step prefix_eq pool_eq)
variable {R : BlockFlow N} {F : ℕ → SYT μ → Space N}

theorem stripCompletion_step {S : BlockFlow N} (hr : StripTransfer G l R F)
    (hs : StripCompletion G (l.val+1) S F) :
    StripCompletion G l.val (R.joinStep S) F := by sorry

theorem stripCompletion_first (hr : StripCompletion G 0 R F) :
    R.step (F 0 (Tableaux.standardize G))
      (∑ U, ((Canonical.vectors μ G).coeff U:ℂ) • F n U) := by sorry

def refinementLoop (n k : ℕ) (H : ℕ → Circuit N) :=
  (List.range' k (n-k)).flatMap H

theorem refinementLoop_next (H : ℕ → Circuit N) (hk : k<n) :
    refinementLoop n k H = H k ++ refinementLoop n (k+1) H := by sorry

theorem refinementLoop_last (n : ℕ) (H : ℕ → Circuit N) : refinementLoop n n H = [] := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Local coefficient words and reading the scan powers and transport bits -/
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

variable {c' : ℕ → Bool} {s' t' : ∀ q, Code (l q)} {a' : ∀ q, Deg (l q)}

def poMinus (M : poScalar L) : poScalar L := (poNeg (poWidth_pos L)).comp M

theorem poMinus_run {M : poScalar L} {x : Context L} {y : Scalar L}
    (h : ComputesBits M (positiveContextBits x) (code y)) :
    ComputesBits (poMinus M) (positiveContextBits x) (code (0-y)) := by sorry

theorem poMinus_print (hl : Fast l) {M : ∀ q, poScalar (l q)} (h : BinaryPrinted M) :
    BinaryPrinted (fun q => poMinus (M q)) := by sorry

def poInitial (L : ℕ) (c : Bool) (a : Deg L) : poScalar L :=
  poMinus ((poEncode L (positivePowerWidth L)).comp (poReadPower L c a))

def poRoute (L : ℕ) (c : Bool) (t s : Code L) : poScalar L :=
  poMinus ((poEncode L 1).comp (poReadRoute L c t s))

theorem poInitial_run (x : Context L) (c : Bool) (a : Deg L) :
    ComputesBits (poInitial L c a) (positiveContextBits x)
      (code (0 - ElementaryFixed.ofNatWord (CBuildFixed.p L) ((x c).1.1.2 a))) := by sorry

theorem poRoute_run (x : Context L) (c : Bool) (t s : Code L) :
    ComputesBits (poRoute L c t s) (positiveContextBits x)
      (code (if (x c).2 t s then 0 - CBuildBlocks.one L else 0)) := by sorry

theorem poInitial_print (hl : Fast l) (hc : Fast c') (ha : Fast (fun q => (a' q).val)) :
    BinaryPrinted (fun q => poInitial (l q) (c' q) (a' q)) := by sorry

theorem poRoute_print (hl : Fast l) (hc : Fast c')
    (ht : Fast (fun q => (positiveIndex (t' q)).val))
    (hs : Fast (fun q => (positiveIndex (s' q)).val)) :
    BinaryPrinted (fun q => poRoute (l q) (c' q) (t' q) (s' q)) := by sorry

theorem poMinus_count (M : poScalar L) :
    (poMinus M).count = M.count + (2+wordOpFee .diff (CBuildFixed.w L)) := by sorry

theorem poInitial_count (L : ℕ) (c : Bool) (a : Deg L) :
    (poInitial L c a).count = 2 + (2+wordOpFee .diff (CBuildFixed.w L)) := by sorry

theorem poRoute_count (L : ℕ) (c : Bool) (t s : Code L) :
    (poRoute L c t s).count = 2 + (2+wordOpFee .diff (CBuildFixed.w L)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Scan Accum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit left-to-right merging of live representative and moment registers -/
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

open CBuildScan (hit total)

abbrev PositiveSlot (L : ℕ) := Bool × SiteInfo L

def positiveClamp (h : 0<n) (i : ℕ) : Fin n := ⟨min i (n-1),by omega⟩
theorem positiveClamp_eq (h : 0<n) (i : Fin n) : positiveClamp h i.val=i := by sorry

def positiveSlot (L i : ℕ) := positiveCode (positiveClamp (Nat.succ_pos _) i : Fin (positiveCodes L))
theorem positiveSlot_eq (i : Fin (positiveCodes L)) : positiveSlot L i.val=positiveCode i := by sorry

def positiveEmpty (z : SiteInfo L) : PositiveSlot L := (false,z.1,fun _ => 0)

def positiveMerge (b : Bool) (x y : PositiveSlot L) : PositiveSlot L :=
  if b then (true,x.2.1,fun a => y.2.2 a + x.2.2 a) else y

noncomputable def positiveAccum (q : SlotState L) (z : SiteInfo L) (t : Code L) : ℕ → PositiveSlot L
  | 0 => positiveEmpty z
  | i+1 => positiveMerge (hit L (q,z) t (positiveSlot L i)) (q (positiveSlot L i))
      (positiveAccum q z t i)

def positiveStep (q : SlotState L) (z : SiteInfo L) : SlotState L :=
  fun t => if t=none then (true,z) else positiveAccum q z t (positiveCodes L)

theorem positiveAccum_spec (q : SlotState L) (z : SiteInfo L) (t : Code L) (u : ℕ) :
    ((∀ i<u, hit L (q,z) t (positiveSlot L i)=false) ∧ positiveAccum q z t u=positiveEmpty z) ∨
    ∃ s, hit L (q,z) t s=true ∧ (positiveAccum q z t u).1=true ∧
      (positiveAccum q z t u).2.1=(q s).2.1 := by sorry

theorem positiveAccum_total (q : SlotState L) (z : SiteInfo L) (t : Code L) (a : Deg L) :
    (positiveAccum q z t (positiveCodes L)).2.2 a = total L (q,z) t a := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Numerator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two shared products for the numerator of every entry -/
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

def pmTripleFee (r w : ℕ) := pmMFee r (pmV r w)+pmMFee r (pmV r w)
def pmTripleBank (n z r w : ℕ) := pmMBank (n+pmMFee r (pmV r w)) z r (pmV r w)
def pmTriple (n z r w : ℕ) (D E F : PMat) :=
  let t := pmV r w
  concatAt (pmMFee r t) (pmMM n z r t (pmHigh (2*w+4) D) (pmHigh (pmP r w) E))
    (pmMM (n+pmMFee r t) z r t (pmMBank n z r t) (pmHigh (2*w+4) F))

theorem pmTriple_before (hz : z<n) (r w : ℕ) :
    PMReady (n+pmTripleFee r w) r (pmV r w) (pmTripleBank n z r w) := by sorry

theorem pmTriple_safe (hz : z<n) (ha : PMReady n r (2*w+4) D) (hb : PMReady n r (pmP r w) E)
    (hc : PMReady n r (2*w+4) F) :
    Live n (pmTripleFee r w) (pmTriple n z r w D E F) := by sorry

theorem pmTriple_run (Q : State (Fin r) w) (hz : FixedPair v z)
    (ha : PMRead v D Q.1.2.2.1) (hb : PMRead v E Q.2.1) (hc : PMRead v F Q.1.2.2.2)
    (hr : Runs n (pmTripleFee r w) (pmTriple n z r w D E F) v) :
    PMRead v (pmTripleBank n z r w) (fun i j => CTwoRoundWords.num i j Q) := by sorry

theorem pmTripleFee_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => pmTripleFee (f q) (e q)) := by sorry

theorem pmTripleBank_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e) :
    PMFast (fun q => pmTripleBank (l q) (g q) (f q) (e q)) := by sorry

theorem pmTriple_fast (hl : Fast l) (hg : Fast g) (hf : Fast f) (he : Fast e)
    (hd : PMFast D') (hx : PMFast E') (hy : PMFast F') :
    TableRows (fun q => pmTriple (l q) (g q) (f q) (e q) (D' q) (E' q) (F' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Roll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The entire positive refinement transform on arbitrary superpositions -/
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

open SchurCode (rowMajor)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open StripLaw (pool fibre child next_mem mem_pool content_separates branch_sum
  dead_branch mem_fibre prefixProb prefix_step prefix_eq pool_eq)
variable {R : BlockFlow N} {F : ℕ → SYT μ → Space N}

variable {H : ℕ → Circuit N}
variable {f : ∀ {μ : Shape n}, SSYT μ d → ℕ → SYT μ → Space N}

def StripStages (H : ℕ → Circuit N) (δ : ℝ)
    (f : ∀ {μ : Shape n}, SSYT μ d → ℕ → SYT μ → Space N) : Prop :=
  ∀ l : Fin n, ∃ R : BlockFlow N, R.Implements (H l.val) δ ∧
    ∀ {μ : Shape n} (G : SSYT μ d), StripTransfer G l R (f G)

theorem refinementLoop_action (h : StripStages H δ f) (hk : k≤n) :
    ∃ R : BlockFlow N, R.Implements (refinementLoop n k H) ((n-k:ℕ)*δ) ∧
      ∀ {μ : Shape n} (G : SSYT μ d), StripCompletion G k R (f G) := by sorry

theorem refinementRoll (h : StripStages H δ f) :
    ∃ R : BlockFlow N, R.Implements ((List.range n).flatMap H) (n*δ) ∧
      ∀ {μ : Shape n} (G : SSYT μ d), R.step (f G 0 (Tableaux.standardize G))
        (∑ T, ((Canonical.vectors μ G).coeff T:ℂ) • f G n T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Weights
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Combining uniformly generated local weights at a fixed polynomial cell budget -/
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

open ElementarySize (IsPolynomial const index)

structure PositiveWeights where
  base : ∀ L, Bool → poScalar L
  coeff : ∀ L, Bool → Bool → Code L → Deg L → poScalar L
  base_eval : ∀ {L} (x : Context L) c, ComputesBits (base L c) (positiveContextBits x)
    (code (PositiveFixed.base L c x))
  coeff_eval : ∀ {L} (x : Context L) c b s a, ComputesBits (coeff L c b s a) (positiveContextBits x)
    (code (PositiveFixed.coeff L c b s a x))
  base_print : ∀ {l : ℕ → ℕ} {c : ℕ → Bool}, Small l → Fast c →
    BinaryPrinted (fun q => base (l q) (c q))
  coeff_print : ∀ {l : ℕ → ℕ} {c b : ℕ → Bool} {s : ∀ q, Code (l q)} {a : ∀ q, Deg (l q)},
    Small l → Fast c → Fast b → Fast (fun q => (positiveIndex (s q)).val) →
    Fast (fun q => (a q).val) → BinaryPrinted (fun q => coeff (l q) (c q) (b q) (s q) (a q))
  base_count : ∀ L c, (base L c).count = (base L false).count
  coeff_count : ∀ L c b s a, (coeff L c b s a).count = (coeff L false false none 0).count
  base_poly : IsPolynomial (fun L => (base L false).count)
  coeff_poly : IsPolynomial (fun L => (coeff L false false none 0).count)

namespace PositiveWeights
variable (B : PositiveWeights)

def cap (L : ℕ) :=
  (B.base L false).count+(B.coeff L false false none 0).count+4+24*(CBuildFixed.w L+1)^2

theorem cap_fast (hl : Small l) : Fast (fun q => B.cap (l q)) := by sorry

theorem cap_poly : IsPolynomial B.cap := by sorry

theorem cap_zero (L : ℕ) : 2 ≤ B.cap L := by sorry

theorem cap_neg {M : poScalar L}
    (hm : M.count ≤ (B.base L false).count + (B.coeff L false false none 0).count + 2) :
    (poMinus M).count ≤ B.cap L := by sorry

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Readout Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary numerators for the dyadic scalar phases of the count readout. -/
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

abbrev Input := Ix × Ix
def angle (a : ℕ) := Real.pi / 2^a

theorem root_eq (j : Fin b) :
    CountPhase.root j = Complex.exp ((angle (b-j.val-1) : ℂ) * Complex.I) := by sorry

theorem angle_bound (a : ℕ) : |angle a| ≤ 4 := by sorry

theorem angle_print : Printable (fun x : Input => angle x.2.val) := by sorry

def part (a : ℕ) (im : Bool) := if im then Real.sin (angle a) else Real.cos (angle a)
theorem part_print (im : Bool) : Printable (fun x : Input => part x.2.val im) := by sorry

theorem part_machine (im : Bool) :
    ∃ z : Input → ℤ, Fast z ∧ ∀ x, AccurateReal (part x.2.val im) (z x) x.1.val := by sorry

def numerator (q : ℕ) (j : Fin b) (im : Bool) :=
  (part_machine im).choose (Ix.mk q,Ix.mk (b-j.val-1))

theorem numerator_fast (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (im : Bool) :
    Fast (fun i => numerator (f i) (j i) im) := by sorry

theorem part_eq (j : Fin b) (im : Bool) :
    part (b-j.val-1) im = (if im then (CountPhase.root j).im else (CountPhase.root j).re) := by sorry

theorem numerator_error (q : ℕ) (j : Fin b) (im : Bool) :
    |(numerator q j im:ℝ)/2^q - part (b-j.val-1) im| ≤ 1/2^q := by sorry

end FourierSchur.MainReadout

end
end
