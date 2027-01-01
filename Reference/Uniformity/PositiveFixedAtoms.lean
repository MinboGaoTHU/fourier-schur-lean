import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.CircuitAssembly.Dyadic

-- Small Uniform Chronology Positive Fixed Atoms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printing fixed-point constant, addition and subtraction programs -/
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

def constant (n L : ℕ) (x : Word L) : BinaryMap n (widthOf L) :=
  ⟨2,firstPair,fixedWord n x.toNat,width_pos L,firstPair_safe n,fixedWord_safe _ _ _⟩

theorem constant_run (z : Bits n) (x : Word L) :
    ComputesBits (constant n L x) z (code x) := by sorry

theorem constant_print {X : ∀ q, Word (L' q)} (hf : Fast f) (hL : Small L')
    (hx : Fast (fun q => (X q).toNat)) :
    WordPrinted (fun q => constant (f q) (L' q) (X q)) := by sorry

theorem zero_print (hf : Fast f) (hL : Small L') :
    WordPrinted (fun q => constant (f q) (L' q) 0) := by sorry

theorem quant_print {X : ℕ → ℝ} (hf : Fast f) (hL : Small L') (hx : Exact X) :
    WordPrinted (fun q => constant (f q) (L' q) (quant (p (L' q)) (X q))) := by sorry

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

theorem addMap_run (x y : Word L) :
    ComputesBits (addMap L) (join (code x) (code y)) (code (x+y)) := by sorry

theorem subMap_run (x y : Word L) :
    ComputesBits (subMap L) (join (code x) (code y)) (code (x-y)) := by sorry

theorem addMap_print (hL : Small L') : WordPrinted (fun q => addMap (L' q)) := by sorry

theorem subMap_print (hL : Small L') : WordPrinted (fun q => subMap (L' q)) := by sorry

theorem addMap_cost : IsPolynomial (fun L => (addMap L).count) := by sorry

theorem subMap_cost : IsPolynomial (fun L => (subMap L).count) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # General bounded sums on the common dyadic grid -/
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

def sumStep (hn : 0<n) (P : BinaryMap n (widthOf L)) :
    BinaryMap (n+widthOf L) (widthOf L) :=
  (addMap L).comp ((BinaryMap.snd n (width_pos L)).pair
    (P.comp (BinaryMap.fst hn (widthOf L))))

def sumMap (hn : 0<n) (D : ℕ → BinaryMap n (widthOf L)) (k t : ℕ)
    (hk : ∀ i, (D i).count ≤ k) : BinaryMap n (widthOf L) :=
  (constant n L 0).fold (fun i => sumStep hn (D i)) (k+(addMap L).count) t
    (fun i => by
      change 0+(0+(D i).count)+(addMap L).count ≤ _
      rw [zero_add,zero_add]
      exact Nat.add_le_add_right (hk i) _)

def sumCost (L k t : ℕ) := 2+(k+(addMap L).count+4*widthOf L)*t

theorem sumMap_count (hn : 0<n) (D : ℕ → BinaryMap n (widthOf L)) (k t : ℕ)
    (hk : ∀ i, (D i).count ≤ k) :
    (sumMap hn D k t hk).count = sumCost L k t := by sorry

theorem sumCost_poly (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun L => sumCost L (f L) (g L)) := by sorry

theorem sumCost_fast (hL : Small L') (hf : Fast f) (hg : Fast g) :
    Fast (fun q => sumCost (L' q) (f q) (g q)) := by sorry

theorem sumMap_run {D : ℕ → BinaryMap n (widthOf L)} {u : ℕ → Word L}
    (hn : 0<n) (hk : ∀ i, (D i).count ≤ k)
    (hd : ∀ i<t, ComputesBits (D i) x (code (u i))) :
    ComputesBits (sumMap hn D k t hk) x (code (∑ i ∈ Finset.range t, u i)) := by sorry

theorem sumMap_print {D : ∀ q, ℕ → BinaryMap (f q) (widthOf (L' q))}
    (hL : Small L') (hf : Fast f) (hn : ∀ q, 0<f q) (hk : Fast g) (ht : Fast h)
    (hb : ∀ q i, (D q i).count ≤ g q)
    (hd : WordPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    WordPrinted (fun q => sumMap (hn q) (D q) (g q) (h q) (hb q)) := by sorry

theorem mul_print (hL : Small L') : WordPrinted (fun q => positiveMul (L' q)) := by sorry

theorem inv_print (hL : Small L') : WordPrinted (fun q => positiveInv (L' q)) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Evaluation and raw coefficient input registers -/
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

abbrev unitsWidth (L : ℕ) := positiveDegrees L * widthOf L
abbrev tailWidth (L : ℕ) := widthOf L + unitsWidth L
abbrev evalWidth (L : ℕ) := widthOf L + tailWidth L
abbrev doubleWidth (L : ℕ) := widthOf L + widthOf L
abbrev tripleWidth (L : ℕ) := widthOf L + doubleWidth L
abbrev rawWidth (L : ℕ) := widthOf L + tripleWidth L

def evalBits (x : evalInput L) : Bits (evalWidth L) :=
  join (code x.1) (join (code x.2.1) (pack (fun a : Deg L => code (x.2.2 a))))

def rawBits (x : rawInput L) : Bits (rawWidth L) :=
  join (code x.1) (join (code x.2.1) (join (code x.2.2.1) (code x.2.2.2)))

theorem unitsWidth_pos (L : ℕ) : 0 < unitsWidth L := by sorry

theorem tailWidth_pos (L : ℕ) : 0 < tailWidth L := by sorry

theorem evalWidth_pos (L : ℕ) : 0 < evalWidth L := by sorry

theorem doubleWidth_pos (L : ℕ) : 0 < doubleWidth L := by sorry

theorem tripleWidth_pos (L : ℕ) : 0 < tripleWidth L := by sorry

theorem unitsWidth_fast (hL : Small L') : Fast (fun q => unitsWidth (L' q)) := by sorry

theorem tailWidth_fast (hL : Small L') : Fast (fun q => tailWidth (L' q)) := by sorry

theorem evalWidth_fast (hL : Small L') : Fast (fun q => evalWidth (L' q)) := by sorry

theorem doubleWidth_fast (hL : Small L') : Fast (fun q => doubleWidth (L' q)) := by sorry

theorem tripleWidth_fast (hL : Small L') : Fast (fun q => tripleWidth (L' q)) := by sorry

end PositiveFixed

end FourierSchur.SmallUniform

end
end
