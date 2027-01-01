import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.CircuitAssembly.Dyadic

-- Small Uniform Chronology Positive Fixed Atoms
section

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
    ComputesBits (constant n L x) z (code x) := by
  intro v hv hs
  apply stores_code.mp
  change Stores v (fixedWord n x.toNat) x
  have h (w : ℕ) (a : BitVec w) : Stores v (fixedWord n a.toNat) a := by
    simpa using const_stores (firstPair_run hs) a.toNat w
  exact h _ x

theorem constant_print {X : ∀ q, Word (L' q)} (hf : Fast f) (hL : Small L')
    (hx : Fast (fun q => (X q).toNat)) :
    WordPrinted (fun q => constant (f q) (L' q) (X q)) :=
  ⟨hf,(width_small hL).binary,fast_const 2,firstPair_fast,
    fixedWord_fast (hf.comp TMPair.unpair.fst) (hx.comp TMPair.unpair.fst)⟩

theorem zero_print (hf : Fast f) (hL : Small L') :
    WordPrinted (fun q => constant (f q) (L' q) 0) := by
  apply constant_print hf hL
  exact fast_const 0

theorem quant_print {X : ℕ → ℝ} (hf : Fast f) (hL : Small L') (hx : Exact X) :
    WordPrinted (fun q => constant (f q) (L' q) (quant (p (L' q)) (X q))) :=
  constant_print hf hL (intWord_fast (width_small hL) (hx.mul (Exact.two.pow (p_small hL))).floor)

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
    ComputesBits (addMap L) (join (code x) (code y)) (code (x+y)) := by
  intro v hv hs
  obtain ⟨hx,hy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hy
  apply stores_code.mp
  exact sum_run (stores_code.mpr (reads_seq hx)) (stores_code.mpr hy) hs

theorem subMap_run (x y : Word L) :
    ComputesBits (subMap L) (join (code x) (code y)) (code (x-y)) := by
  intro v hv hs
  obtain ⟨hx,hy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hy
  apply stores_code.mp
  obtain ⟨hz,ht⟩ := concat_run (show Runs _ (2+diffFee (widthOf L)) _ v from hs)
  exact diff_run (firstPair_run hz) (stores_code.mpr (reads_seq hx)) (stores_code.mpr hy) ht

theorem addMap_print (hL : Small L') : WordPrinted (fun q => addMap (L' q)) := by
  have hw := (width_small hL).binary
  have hn := nplus hw hw
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨hn,hw,sumFee_fast hw,?_,sumWord_fast (hn.comp TMPair.unpair.fst)⟩
  exact sumRows_fast (hn.comp TMPair.unpair.fst) hx
    (fun {_} hi => nplus (hw.comp TMPair.unpair.fst) hi)

theorem subMap_print (hL : Small L') : WordPrinted (fun q => subMap (L' q)) := by
  have hw := (width_small hL).binary
  have hn := nplus hw hw
  have hu := hw.comp TMPair.unpair.fst
  have hz := hn.comp TMPair.unpair.fst
  have hk := nplus hz (fast_const 2)
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨hn,hw,nplus (fast_const 2) (diffFee_fast hw),?_,diffWord_fast hk hu⟩
  exact concat_fast (fast_const 2) firstPair_fast (diffRows_fast hk hz hu hx
    (fun {_} hi => nplus hu hi))

theorem addMap_cost : IsPolynomial (fun L => (addMap L).count) :=
  (const 1).add ((const 9).mul width_cost)

theorem subMap_cost : IsPolynomial (fun L => (subMap L).count) :=
  (const 2).add (width_cost.add (addMap_cost.add addMap_cost))

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Sum
section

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
    (sumMap hn D k t hk).count = sumCost L k t := rfl

theorem sumCost_poly (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun L => sumCost L (f L) (g L)) :=
  (const 2).add (((hf.add addMap_cost).add ((const 4).mul width_cost)).mul hg)

theorem sumCost_fast (hL : Small L') (hf : Fast f) (hg : Fast g) :
    Fast (fun q => sumCost (L' q) (f q) (g q)) :=
  nplus (fast_const 2) (nprod (nplus (nplus hf (addMap_print hL).printed.count)
    (nprod (fast_const 4) (width_small hL).binary)) hg)

theorem sumMap_run {D : ℕ → BinaryMap n (widthOf L)} {u : ℕ → Word L}
    (hn : 0<n) (hk : ∀ i, (D i).count ≤ k)
    (hd : ∀ i<t, ComputesBits (D i) x (code (u i))) :
    ComputesBits (sumMap hn D k t hk) x (code (∑ i ∈ Finset.range t, u i)) := by
  apply ComputesBits.fold (u:=fun r => code (∑ i ∈ Finset.range r, u i))
  · rw [Finset.range_zero,Finset.sum_empty]
    exact constant_run _ _
  · intro i hi
    rw [Finset.sum_range_succ]
    exact (addMap_run _ _).comp ((ComputesBits.snd (width_pos L) x _).pair
      ((hd i hi).comp (ComputesBits.fst hn x _)))

theorem sumMap_print {D : ∀ q, ℕ → BinaryMap (f q) (widthOf (L' q))}
    (hL : Small L') (hf : Fast f) (hn : ∀ q, 0<f q) (hk : Fast g) (ht : Fast h)
    (hb : ∀ q i, (D q i).count ≤ g q)
    (hd : WordPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    WordPrinted (fun q => sumMap (hn q) (D q) (g q) (h q) (hb q)) := by
  have hw := (width_small hL).binary
  have hu := TMPair.unpair.fst
  refine ⟨hf,hw,BinaryPrinted.fold (D:=fun q i => sumStep (hn q) (D q i))
    (zero_print hf hL).printed hf hw (nplus hk (addMap_print hL).printed.count) ht _ ?_⟩
  exact ((addMap_print (hL.comp hu)).comp (((WordPrinted.snd hf hw
    (fun _ => width_pos _)).reindex hu).pair (hd.comp
      ((WordPrinted.fst hf hw hn).reindex hu)))).printed

theorem mul_print (hL : Small L') : WordPrinted (fun q => positiveMul (L' q)) :=
  let hw := (width_small hL).binary
  ⟨nplus hw hw,hw,positiveMul_print hL⟩

theorem inv_print (hL : Small L') : WordPrinted (fun q => positiveInv (L' q)) :=
  let hw := (width_small hL).binary
  ⟨hw,hw,positiveInv_print hL⟩

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Layout
section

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

theorem unitsWidth_pos (L : ℕ) : 0 < unitsWidth L :=
  Nat.mul_pos (Nat.succ_pos _) (width_pos L)
theorem tailWidth_pos (L : ℕ) : 0 < tailWidth L :=
  Nat.add_pos_right _ (unitsWidth_pos L)
theorem evalWidth_pos (L : ℕ) : 0 < evalWidth L :=
  Nat.add_pos_right _ (tailWidth_pos L)
theorem doubleWidth_pos (L : ℕ) : 0 < doubleWidth L :=
  Nat.add_pos_right _ (width_pos L)
theorem tripleWidth_pos (L : ℕ) : 0 < tripleWidth L :=
  Nat.add_pos_right _ (doubleWidth_pos L)

theorem unitsWidth_fast (hL : Small L') : Fast (fun q => unitsWidth (L' q)) :=
  nprod (degrees_small hL).binary (width_small hL).binary
theorem tailWidth_fast (hL : Small L') : Fast (fun q => tailWidth (L' q)) :=
  nplus (width_small hL).binary (unitsWidth_fast hL)
theorem evalWidth_fast (hL : Small L') : Fast (fun q => evalWidth (L' q)) :=
  nplus (width_small hL).binary (tailWidth_fast hL)
theorem doubleWidth_fast (hL : Small L') : Fast (fun q => doubleWidth (L' q)) :=
  nplus (width_small hL).binary (width_small hL).binary
theorem tripleWidth_fast (hL : Small L') : Fast (fun q => tripleWidth (L' q)) :=
  nplus (width_small hL).binary (doubleWidth_fast hL)

end PositiveFixed

end FourierSchur.SmallUniform

end
end
