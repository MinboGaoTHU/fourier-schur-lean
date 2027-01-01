import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.Interactions.LinkPlan
import FourierSchur.Uniformity.Program
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Encodings.RectCreateRoute

-- Discrete Gaussian Print Rows
section

/-! Chronological NAND evaluation on both input registers. The fixed
false wire immediately follows the last input bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.DiscreteGaussianPrint
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open DiscreteGaussianArithmetic (entries digits prec kept_value threshold)
open NandCompiler (left right)
open GridFlagAux (bitvec code_bitvec bitvec_toNat)
open DiscreteGaussianError (extra)
open DiscreteGaussianMatch (predicate)
open DiscreteGaussianOracle (work work_fast price)
open DiscreteGaussianFamily (Tests Good orbits)
open SmallEraseTM (parameters)

def inputSize (w p : ℕ) := w+(p+1)
def evalBase (w p : ℕ) := inputSize w p + 2
def keepBase (w c p : ℕ) := evalBase w p + evalCount w c p
def cutBase (w c p : ℕ) := keepBase w c p + keepCount w c p
def count (w c p : ℕ) :=
  2+(evalCount w c p+(keepCount w c p+cutCount (prec w c p)))
def answer (w c p : ℕ) := cutFlag (cutBase w c p) (prec w c p)
def rows (w c b p : ℕ) :=
  concatAt 2 firstPair
    (concatAt (evalCount w c p)
      (evalRows (evalBase w p) (inputSize w p) w c b p id)
      (concatAt (keepCount w c p)
        (keepRows (keepBase w c p) (inputSize w p) w c p id
          (evalWord (evalBase w p) (inputSize w p) w c p))
        (cutRows (cutBase w c p) (inputSize w p) (prec w c p) p (fun i => w+i)
          (keepWord (keepBase w c p) w c p))))

theorem answer_before (w c p : ℕ) : answer w c p < inputSize w p + count w c p := by
  have h := cut_before (cutBase w c p) (prec w c p)
  simpa only [answer,count,cutBase,keepBase,evalBase,Nat.add_assoc] using h

theorem rows_safe {w : ℕ} (hw : 0 < w) (c b p : ℕ) :
    Live (inputSize w p) (count w c p) (rows w c b p) := by
  have hx : Accepts (evalBase w p) w id := by
    intro i hi
    unfold evalBase inputSize
    exact hi.trans_le (by omega)
  have hs : evalBase w p ≤ keepBase w c p := Nat.le_add_right _ _
  have ht : keepBase w c p ≤ cutBase w c p := Nat.le_add_right _ _
  have hy : Accepts (cutBase w c p) (p+1) (fun i => w+i) := by
    intro i hi
    exact lt_of_lt_of_le (Nat.add_lt_add_left hi w)
      ((Nat.le_add_right (inputSize w p) 2).trans (hs.trans ht))
  have hd : p ≤ prec w c p := by unfold prec ElementaryPolynomial.precision; omega
  exact concat_safe (firstPair_safe _)
    (concat_safe (eval_safe hw le_rfl hx c b p)
      (concat_safe
        (keep_safe hw hs (hx.weaken hs) (eval_before (show inputSize w p < evalBase w p from
          Nat.lt_add_of_pos_right (by decide)) w c p))
        (cut_safe (hs.trans ht) hd hy (keep_before (keepBase w c p) w c p))))

variable {w c b p : ℕ} {v : ℕ → Bool}
theorem rows_read (hw : 0 < w) (z : Bits (w+(p+1)))
    (hv : ∀ i : Fin (w+(p+1)), v i.val = z i)
    (hr : Runs (inputSize w p) (count w c p) (rows w c b p) v) :
    v (answer w c p) =
      decide (BinaryQFT.number (z ∘ right w (p+1)) <
        threshold c b p (bitvec w (z ∘ left w (p+1)))) := by
  have hx : Stores v id (bitvec w (z ∘ left w (p+1))) := by
    rw [stores_code,code_bitvec]
    exact fun i => hv (left w (p+1) i)
  have hy : Stores v (fun i => w+i) (bitvec (p+1) (z ∘ right w (p+1))) := by
    rw [stores_code,code_bitvec]
    exact fun i => hv (right w (p+1) i)
  obtain ⟨hf,hr'⟩ := concat_run hr
  obtain ⟨he,hr''⟩ := concat_run hr'
  obtain ⟨hk,ht⟩ := concat_run hr''
  have hp := firstPair_run hf
  have hd : p ≤ prec w c p := by unfold prec ElementaryPolynomial.precision; omega
  have result := cut_run hp hd hy (keep_run hw hp hx (eval_run hw hp hx he) hk) ht
  rw [kept_value,bitvec_toNat] at result
  exact result

theorem rows_match (q : ℕ) (z : Bits (inputSize (2*(q+4)) (digits (q+4))))
    (hv : ∀ i : Fin (inputSize (2*(q+4)) (digits (q+4))), v i.val = z i)
    (hr : Runs (inputSize (2*(q+4)) (digits (q+4)))
      (count (2*(q+4)) (q+4) (digits (q+4)))
      (rows (2*(q+4)) (q+4) (extra (q+4)) (digits (q+4))) v) :
    v (answer (2*(q+4)) (q+4) (digits (q+4))) = predicate (q+4) z :=
  rows_read (w:=2*(q+4)) (p:=digits (q+4)) (c:=q+4) (b:=extra (q+4)) (by omega) z hv hr

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Arc TM
section

/-! # Print the signed Horner circuit with no external table of coefficients -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryPolynomial (precision evaluate integerPoly gates)
variable {p q : ℕ} {F : ℕ → BitVec w} {U : ℕ → ℕ → ℕ} {b₀ p₀ q₀ : ℕ → ℕ}

open ElementaryFunctions (input boundedCost)
open ElementaryFixed (W val)
open ElementaryArithmetic (shorten shorten_error)
open ElementarySeries (degree_arc arc_error arcPoly)
variable {x : BitVec w}

theorem arcScale_small (he : Small e) (hp : Small p₀) :
    Small (fun a => arcScale (e a) (p₀ a)) :=
  he.precision (arcDegree_small hp) (hp.add (Small.const 1)) (Small.const 1)
theorem arcWidth_small (he : Small e) (hp : Small p₀) :
    Small (fun a => arcWidth (e a) (p₀ a)) :=
  ((Small.const 2).mul (arcScale_small he hp)).add (Small.const 4)
theorem arcFee_fast (he : Small e) (hp : Small p₀) :
    Fast (fun a => arcFee (e a) (p₀ a)) :=
  hornerFee_fast (arcWidth_small he hp).binary (arcDegree_small hp).binary
theorem arcWord_fast (hl : Fast l) (hf : Fast f) (he : Small e) (hp : Small p₀) :
    TableBits (fun a => arcWord (l a) (f a) (e a) (p₀ a)) := by
  intro i hi
  have hh := (arcScale_small he hp).sub ((hp.add (Small.const 1)).add (Small.const 1))
  exact beyond_fast hh.binary
    (hornerPrev_fast hl hf (arcWidth_small he hp).binary (arcDegree_small hp).binary) hi
theorem arcRows_fast (hl : Fast l) (hf : Fast f) (he : Small e) (hp : Small p₀) (hs : TableBits S) :
    TableRows (fun a => arcRows (l a) (f a) (e a) (p₀ a) (S a)) :=
  fun {_} hi => hornerRows_fast hl hf (arcWidth_small he hp).binary (signHigh_fast he.binary hs)
    (arcConstant_fast he hp) hi

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Fast
section

/-! Binary address generation for the concatenated machine.
The row argument is not assumed small. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.DiscreteGaussianPrint
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open DiscreteGaussianArithmetic (entries digits prec kept_value threshold)
open NandCompiler (left right)
open GridFlagAux (bitvec code_bitvec bitvec_toNat)
open DiscreteGaussianError (extra)
open DiscreteGaussianMatch (predicate)
open DiscreteGaussianOracle (work work_fast price)
open DiscreteGaussianFamily (Tests Good orbits)
open SmallEraseTM (parameters)

variable {w c p b : ℕ → ℕ}

theorem input_fast (hw : Small w) (hp : Small p) :
    Fast (fun i => inputSize (w i) (p i)) :=
  nplus hw.binary (nplus hp.binary (fast_const 1))

theorem count_fast (hw : Small w) (hc : Small c) (hp : Small p) :
    Fast (fun i => count (w i) (c i) (p i)) :=
  nplus (fast_const 2) (nplus (evalCount_fast hw hc hp)
    (nplus (keepCount_fast hw hc hp)
      (cutCount_fast (hw.precision (DiscreteGaussianArithmetic.entries_small hc) hp (Small.const 2)))))

theorem answer_fast (hw : Small w) (hc : Small c) (hp : Small p) :
    Fast (fun i => answer (w i) (c i) (p i)) := by
  have hd := hw.precision (DiscreteGaussianArithmetic.entries_small hc) hp (Small.const 2)
  have hb := nplus (input_fast hw hp) (fast_const 2)
  exact cutFlag_fast (nplus (nplus hb (evalCount_fast hw hc hp)) (keepCount_fast hw hc hp)) hd

theorem rows_fast (hw : Small w) (hc : Small c) (hb : Small b) (hp : Small p) :
    TableRows (fun i => rows (w i) (c i) (b i) (p i)) := by
  have hn := input_fast hw hp
  have ha := nplus hn (fast_const 2)
  have he := evalCount_fast hw hc hp
  have hk := keepCount_fast hw hc hp
  have hf := nplus ha he
  have hd := hw.precision (DiscreteGaussianArithmetic.entries_small hc) hp (Small.const 2)
  have hx : TableBits (fun _ : ℕ => @id ℕ) := fun {_} hi => hi
  have hy : TableBits (fun i j => w i + j) := fun {_} hj => nplus hw.binary hj
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply concat_fast he (evalRows_fast ha hn hw hc hb hp hx) _ hj
  intro k hu
  exact concat_fast hk
    (keepRows_fast hf hn hw hc hp hx (evalWord_fast ha hn hw hc hp))
    (cutRows_fast (nplus hf hk) hn hd hp hy (keepWord_fast hf hw hc hp)) hu

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Radical
section

/-! # Scaled integer square root through the verified binary search -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

def radFee (w d p : ℕ) := mulFee (radWidth w d p)+rootFee (radWidth w d p) (w+p+1)
def radWord (n z w d p : ℕ) :=
  rootWord (n+mulFee (radWidth w d p)) z (radWidth w d p) (w+p+1)
def radRows (n z w d p : ℕ) (X : ℕ → ℕ) :=
  let u := radWidth w d p
  concatAt (mulFee u) (mulRows n z u (signHigh w X) (powerWord z (2*p)))
    (rootRows (n+mulFee u) z u (w+p+1) (mulWord n u) (powerWord z d))

theorem power_int (hz : FixedPair v z) (a w : ℕ) :
    Stores v (powerWord z a) (BitVec.ofInt w (2^a)) := by
  have he : BitVec.ofInt w ((2:ℤ)^a) = BitVec.ofNat w (2^a) := by
    rw [← BitVec.ofInt_natCast]
    push_cast
    rfl
  rw [he]
  exact power_stores hz _ _

theorem rad_before (hz : z < n) (w d p : ℕ) :
    Accepts (n+radFee w d p) (w+p+1) (radWord n z w d p) := by
  rw [radFee,← Nat.add_assoc]
  exact root_before (hz.trans_le (Nat.le_add_right _ _)) _ _
theorem rad_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (d p : ℕ) :
    Live n (radFee w d p) (radRows n z w d p X) := by
  have hi := hz.trans (Nat.le_add_right n (mulFee (radWidth w d p)))
  exact concat_safe (mul_safe (by omega) (signHigh_safe hw hx _) (power_safe hz _ _))
    (root_safe (by unfold radWidth;omega) hi (mul_before _ _) (power_safe hi _ _) _)
theorem rad_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (radFee w d p) (radRows n z w d p X) v) :
    Stores v (radWord n z w d p) (sqrtWord d p x) := by
  obtain ⟨hu,ht⟩ := concat_run h
  have hi := mul_run hz (signHigh_stores hw hx _) (power_int hz _ _) hu
  simp only [sqrtWord,radInputs,BitVec.ofInt_mul]
  exact root_run (by unfold radWidth;omega) hz hi (power_int hz _ _) ht
theorem rad_bound (w d p : ℕ) : radFee w d p ≤ 2*sqrtCharge w d p := by
  have ht := root_bound (radWidth w d p) (w+p+1)
  have hu := mulFee_bound (radWidth w d p)
  simp only [radFee,sqrtCharge]
  omega

theorem radWidth_fast (he : Fast e) (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => radWidth (e a) (g a) (p₀ a)) :=
  nplus (nplus (nplus he hg) (nprod (fast_const 2) hp)) (fast_const 3)
theorem radFee_fast (he : Fast e) (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => radFee (e a) (g a) (p₀ a)) := by
  have hu := radWidth_fast he hg hp
  exact nplus (mulFee_fast hu) (rootFee_fast hu (nplus (nplus he hp) (fast_const 1)))
theorem radWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hp : Fast p₀) :
    TableBits (fun a => radWord (l a) (f a) (e a) (g a) (p₀ a)) := by
  intro i hi
  have hu := radWidth_fast he hg hp
  exact rootWord_fast (nplus hl (mulFee_fast hu)) hf hu (nplus (nplus he hp) (fast_const 1)) hi
theorem radRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hp : Fast p₀)
    (hs : TableBits S) :
    TableRows (fun a => radRows (l a) (f a) (e a) (g a) (p₀ a) (S a)) := by
  intro i hi
  have hu := radWidth_fast he hg hp
  have hm := mulFee_fast hu
  exact concat_fast hm
    (mulRows_fast hl hf hu (signHigh_fast he hs) (powerWord_fast hf (nprod (fast_const 2) hp)))
    (rootRows_fast (nplus hl hm) hf hu (nplus (nplus he hp) (fast_const 1))
      (mulWord_fast hl hu) (powerWord_fast hf hg)) hi

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Oracle
section

/-! Emit a reversible threshold oracle, with one specified address for
the flag and the remaining workspace exactly restored. The lower length
bound pays for converting the binary parameter to a unary index. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.DiscreteGaussianPrint
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open DiscreteGaussianArithmetic (entries digits prec kept_value threshold)
open NandCompiler (left right)
open GridFlagAux (bitvec code_bitvec bitvec_toNat)
open DiscreteGaussianError (extra)
open DiscreteGaussianMatch (predicate)
open DiscreteGaussianOracle (work work_fast price)
open DiscreteGaussianFamily (Tests Good orbits)
open SmallEraseTM (parameters)

def inputs (q : ℕ) := inputSize (2*(q+4)) (digits (q+4))
def memory (q : ℕ) := DiscreteGaussianOracle.work (q+4)
def steps (q : ℕ) := count (2*(q+4)) (q+4) (digits (q+4))
def source (q : ℕ) := rows (2*(q+4)) (q+4) (extra (q+4)) (digits (q+4))
def flag (q : ℕ) := answer (2*(q+4)) (q+4) (digits (q+4))

theorem alloc (q : ℕ) : q ≤ steps q ∧ steps q < memory q :=
  row_budget q _ (eval_bound (2*(q+4)) (q+4) (digits (q+4)))

theorem room (q : ℕ) : steps q < memory q := (alloc q).2
theorem valid (q : ℕ) : Live (inputs q) (steps q) (source q) :=
  rows_safe (w:=2*(q+4)) (by omega) (q+4) (extra (q+4)) (digits (q+4))
theorem result_pos (q : ℕ) : flag q < inputs q + steps q :=
  answer_before (2*(q+4)) (q+4) (digits (q+4))

def circuit : Tests := fun q => emit (room q) (valid q) (result_pos q)

theorem length (q : ℕ) : q ≤ (circuit q).length ∧ (circuit q).length ≤ DiscreteGaussianOracle.price (q+4) := by
  obtain ⟨hl,hu⟩ := emit_length (room q) (valid q) (result_pos q)
  exact ⟨(alloc q).1.trans hl, hu.trans (gates_price (c:=q+4) (room q))⟩

theorem clean_test (q : ℕ) :
    DiscreteGaussianOracle.CleanTest (predicate (q+4)) (circuit q) :=
  emit_run (room q) (valid q) (result_pos q) (f:=predicate (q+4))
    (fun x _ => rows_match q x)

theorem correct : Good circuit := fun q => ⟨(length q).2,DiscreteGaussianOracle.sets (clean_test q)⟩

theorem digits_small {c : ℕ → ℕ} (h : Small c) : Small (fun z => digits (c z)) :=
  ((Small.const 3).mul h).add (Small.const 10)

theorem indexed {f : ℕ → ℕ} (h : Small f) :
    Uniform parameters (fun z => orbits (f z)) (fun z => circuit (f z)) := by
  have hc := h.add (Small.const 4)
  have hw := (Small.const 2).mul hc
  have hp := digits_small hc
  have he := hc.comp TMPair.unpair.fst
  exact emit_uniform
    (N:=fun i => inputs (f i)) (W:=fun i => memory (f i))
    (T:=fun i => steps (f i)) (O:=fun i => flag (f i)) (R:=fun i => source (f i))
    (input_fast hw hp) (DiscreteGaussianOracle.work_fast.comp hc.binary)
    (count_fast hw hc hp)
    (rows_fast ((Small.const 2).mul he) he
      (DiscreteGaussianGrowth.extra_small.comp he.binary) (digits_small he))
    (answer_fast hw hc hp)
    (fun i => room (f i)) (fun i => valid (f i)) (fun i => result_pos (f i))

theorem printed : Uniform parameters orbits circuit :=
  uniform_unary (w:=fun _ => orbits) (B:=fun _ => circuit) (fast_id (α:=ℕ))
    (fun q => (length q).1) (indexed unaryValue_small)

theorem good_uniform : ∃ D : Tests, Good D ∧ Uniform parameters orbits D :=
  ⟨circuit,correct,printed⟩

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Rad Part
section

/-! # Both coordinates of the half-angle argument from signed widening and square root -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

variable {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ}
open ElementaryArithmetic (minus plus)
def partFee (d p : ℕ) :=
  diffFee (d+2+3)+(radFee (d+2+3) d p+sumFee (pairWidth d p))
def radPartWord (n d p : ℕ) := sumWord (n+diffFee (d+2+3)+radFee (d+2+3) d p)
def partRows (n z d p : ℕ) (X Y A : ℕ → ℕ) :=
  let w := d+2+3
  let i := n+diffFee w
  let r := rootWidth d p
  concatAt (diffFee w) (diffRows n z w (signHigh (d+2) X) (signHigh (d+2) Y))
    (concatAt (radFee w d p) (radRows i z w d p (diffWord n w))
      (sumRows (i+radFee w d p) (signHigh (r+1) A)
        (signHigh (r+1) (zeroHigh z r (radWord i z w d p)))))

theorem part_before (n d p : ℕ) :
    Accepts (n+partFee d p) (pairWidth d p) (radPartWord n d p) := by
  rw [partFee,← Nat.add_assoc,← Nat.add_assoc]
  exact sum_before _ _
theorem part_safe (hz : z+2 ≤ n) (hx : Accepts n (d+2) X) (hy : Accepts n (d+2) Y)
    (ha : Accepts n (rootWidth d p+1) A) :
    Live n (partFee d p) (partRows n z d p X Y A) := by
  have hi := Nat.le_add_right n (diffFee (d+2+3))
  have hj := hi.trans (Nat.le_add_right _ (radFee (d+2+3) d p))
  apply concat_safe (diff_safe hz (signHigh_safe (by omega) hx _) (signHigh_safe (by omega) hy _))
  apply concat_safe (rad_safe (by omega) (hz.trans hi) (diff_before _ _) d p)
  exact sum_safe (signHigh_safe (Nat.succ_pos _) (ha.weaken hj) _)
    (signHigh_safe (Nat.succ_pos _) (zeroHigh_safe (by omega) (rad_before (by omega) _ _ _) _) _)

theorem part_run {s t : BitVec (d+2)} {a : BitVec (rootWidth d p+1)}
    (hz : FixedPair v z) (hs : Stores v X s) (ht : Stores v Y t) (ha : Stores v A a)
    (h : Runs n (partFee d p) (partRows n z d p X Y A) v) :
    Stores v (radPartWord n d p)
      (ElementaryArithmetic.plus (a,(sqrtWord d p (ElementaryArithmetic.minus (s,t))).setWidth
        (rootWidth d p+1))) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,hr⟩ := concat_run hg
  have hd := diff_run hz (signHigh_stores (by omega) hs _) (signHigh_stores (by omega) ht _) hf
  have he := rad_run (by omega) hz hd hu
  exact sum_run (signHigh_stores (Nat.succ_pos _) ha _)
    (signHigh_stores (Nat.succ_pos _) (zeroHigh_stores hz he _) _) hr

theorem part_bound (d p : ℕ) : partFee d p ≤ 2*COneRotation.partFee d p := by
  have hu := diffFee_bound (d+2+3)
  have ht := rad_bound (d+2+3) d p
  unfold SmallProbability.minusPrice at hu
  unfold partFee COneRotation.partFee COneRotation.rootFee sumFee pairWidth
  ring_nf at hu ht ⊢
  omega

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Goal
section

/-! Signed one-coordinate initialization at the vacuum-grid interface.
The gate lists on the forward and reverse paths are generated from
the same fixed, explicit circuit family for all binary precisions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.DiscreteGaussianSpec
open Model
open OriginalAlphabet.VacuumGrid (oneLine)
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)
open Grid (spacing)
open DiscreteGaussianGrowth (aux aux_fast bound total)
open DiscreteGaussianFamily (family regs implementation)
open DiscreteGaussianPrint (circuit printed correct)

theorem signed_one (p : ℕ) : DiscreteGaussianError.signedState p = oneLine p := rfl

def prepare (c : ℕ) : Circuit (2*c + aux c) := family circuit c

theorem generated :
    Model.Generation.Uniform parameters (fun c => 2*c+aux c) prepare ∧
    Model.Generation.Uniform parameters (fun c => 2*c+aux c) (fun c => dagger (prepare c)) :=
  DiscreteGaussianFamily.uniform printed

theorem small (c : ℕ) (hc : c < 4) : prepare c = [] :=
  (implementation correct c).2.1 hc

open DiscreteGaussianMain (prepareSigned amplify raw)
open SmallUniform (widen_length)

/-- The marker survives in the emitted list even for a trivial predicate. -/
theorem marker_present {n t a : ℕ} (C : Circuit n) (D : Circuit (n+t+(1+a))) (p : ℕ) :
    2*D.length+1 ≤ (prepareSigned C D p).length := by
  rw [prepareSigned,widen_length,amplify,SmallAmplify.cost,widen_length,
    DiscreteGaussianMain.prepare,widen_length,raw,List.length_append,List.length_append,
    SmallReflectionTM.reflect_length]
  exact le_trans (by omega : 2*D.length+1 ≤ _ + (2*D.length+1) + _)
    ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _))

/-- In the nonempty branch every axis pays for at least one output gate. -/
theorem length_pos {c : ℕ} (hc : 4 ≤ c) : 0 < (prepare c).length := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_comm 4 q,prepare,family,DiscreteGaussianFamily.splice,DiscreteGaussianFamily.tail]
  exact lt_of_lt_of_le (Nat.succ_pos _) (marker_present _ _ _)

theorem empty_iff (c : ℕ) : prepare c = [] ↔ c < 4 := by
  refine ⟨fun h => ?_,small c⟩
  by_contra! hc
  have hh := length_pos hc
  rw [h,List.length_nil] at hh
  exact Nat.lt_irrefl _ hh

theorem prepare_both (c : ℕ) (hc : 2 ≤ c) :
    aux c + (prepare c).length ≤ total c ∧
    ‖run (prepare c) (ket (zeros (2*c + aux c))) -
      Model.clean (2*c) (aux c) (oneLine (2*c))‖ ≤ 5 * spacing (2^(2*c)) ∧
    ‖run (dagger (prepare c)) (Model.clean (2*c) (aux c) (oneLine (2*c))) -
      ket (zeros (2*c + aux c))‖ ≤ 5 * spacing (2^(2*c)) := by
  obtain ⟨h,_,he⟩ := implementation correct c
  have ha := he hc
  rw [signed_one] at ha
  refine ⟨h,ha,?_⟩
  rw [run_dagger,← (run (prepare c)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact ha

/-- Binary uniform signed Gaussian preparation, including the work space. -/
theorem gaussian :
  ∃ (scratch : ℕ → ℕ) (P : Polynomial ℕ)
    (C : ∀ c : ℕ, Circuit (2*c + scratch c)),
    Fast scratch ∧
    Model.Generation.Uniform parameters (fun c => 2*c + scratch c) C ∧
    Model.Generation.Uniform parameters (fun c => 2*c + scratch c)
      (fun c => dagger (C c)) ∧
    ∀ c : ℕ, 2 ≤ c →
      scratch c + (C c).length ≤ P.eval c ∧
      ‖run (C c) (ket (zeros (2*c + scratch c))) -
        Model.clean (2*c) (scratch c) (oneLine (2*c))‖ ≤ 5 * spacing (2^(2*c)) := by
  obtain ⟨P,hP⟩ := bound
  refine ⟨aux,P,prepare,aux_fast,generated.1,generated.2,?_⟩
  intro c hc
  obtain ⟨h,he,_⟩ := prepare_both c hc
  exact ⟨h.trans (hP c),he⟩

end FourierSchur.DiscreteGaussianSpec

end
end

-- Small Uniform Chronology Part TM
section

/-! # Address all wires in the two square-root branches of a rotation -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

variable {U : ℕ → ℕ → ℕ}
theorem rootWidth_fast (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => rootWidth (g a) (p₀ a)) :=
  nplus (nplus (nplus (nplus hg (fast_const 2)) (fast_const 3)) hp) (fast_const 1)
theorem pairWidth_fast (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => pairWidth (g a) (p₀ a)) :=
  nplus (nplus (rootWidth_fast hg hp) (fast_const 1)) (fast_const 3)
theorem partFee_fast (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => partFee (g a) (p₀ a)) := by
  have hw := nplus (nplus hg (fast_const 2)) (fast_const 3)
  exact nplus (diffFee_fast hw) (nplus (radFee_fast hw hg hp) (sumFee_fast (pairWidth_fast hg hp)))
theorem radPartWord_fast (hl : Fast l) (hg : Fast g) (hp : Fast p₀) :
    TableBits (fun a => radPartWord (l a) (g a) (p₀ a)) := by
  intro j hj
  have hw := nplus (nplus hg (fast_const 2)) (fast_const 3)
  exact sumWord_fast (nplus (nplus hl (diffFee_fast hw)) (radFee_fast hw hg hp)) hj
theorem partRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hp : Fast p₀)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun a => partRows (l a) (f a) (g a) (p₀ a) (S a) (T a) (U a)) := by
  intro i hi
  have hd := nplus hg (fast_const 2)
  have hw := nplus hd (fast_const 3)
  have hr := rootWidth_fast hg hp
  have h₁ := nplus hr (fast_const 1)
  have hb := nplus hl (diffFee_fast hw)
  have hc := radFee_fast hw hg hp
  apply concat_fast (diffFee_fast hw)
    (diffRows_fast hl hf hw (signHigh_fast hd hs) (signHigh_fast hd ht)) _ hi
  intro j hj
  exact concat_fast hc (radRows_fast hb hf hw hg hp (diffWord_fast hl hw))
    (sumRows_fast (nplus hb hc) (signHigh_fast h₁ hu)
      (signHigh_fast h₁ (zeroHigh_fast hf hr (radWord_fast hb hf hw hg hp)))) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Half Ratio
section

/-! # Compute the exact word used for the half-angle arctangent -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

def slopeFee (d p : ℕ) := partFee d p+(partFee d p+quotientFee (pairWidth d p) p)
def slopeWord (n z d p : ℕ) :=
  zeroHigh z (pairWidth d p+p+1) (quotientWord (n+partFee d p+partFee d p) z (pairWidth d p) p)
def slopeRows (n z d p : ℕ) (X : ℕ → ℕ) :=
  let i := n+partFee d p
  let Y := zeroHigh z (d+1) X
  concatAt (partFee d p) (partRows n z d p (powerWord z d) Y (fun _ => z))
    (concatAt (partFee d p) (partRows i z d p Y (fun _ => z) (powerWord z p))
      (quotientRows (i+partFee d p) z (pairWidth d p) p (radPartWord n d p) (radPartWord i d p)))

theorem slope_before (hz : z < n) (d p : ℕ) :
    Accepts (n+slopeFee d p) (ratioWidth d p) (slopeWord n z d p) := by
  rw [slopeFee,← Nat.add_assoc,← Nat.add_assoc]
  exact zeroHigh_safe (by omega) (quotient_before (by omega) _ _) _
theorem slope_safe (hz : z+2 ≤ n) (hx : Accepts n (d+1) X) (p : ℕ) :
    Live n (slopeFee d p) (slopeRows n z d p X) := by
  have hi := Nat.le_add_right n (partFee d p)
  have hj := hi.trans (Nat.le_add_right _ (partFee d p))
  have hh : z < n := by omega
  have hu := zeroHigh_safe hh hx (d+2)
  apply concat_safe (part_safe hz (power_safe hz _ _) hu (fun _ _ => hh))
  apply concat_safe (part_safe (hz.trans hi) (hu.weaken hi) (fun _ _ => hh.trans_le hi)
    (power_safe (hz.trans hi) _ _))
  exact quotient_safe (by unfold pairWidth;omega) (hz.trans hj)
    ((part_before _ _ _).weaken (Nat.le_add_right _ _)) (part_before _ _ _) _

theorem slope_run {s : BitVec (d+1)} (hz : FixedPair v z) (hx : Stores v X s)
    (h : Runs n (slopeFee d p) (slopeRows n z d p X) v) :
    Stores v (slopeWord n z d p) (COneRotation.ratio p s) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  have ha := zeroHigh_stores hz hx (d+2)
  have hb := part_run hz (power_int hz d _) ha (zero_stores hz _) hf
  have hc := part_run hz ha (zero_stores hz _) (power_int hz p _) hu
  exact zeroHigh_stores hz (quotient_run (by omega) hz hb hc ht) _

theorem slope_bound (d p : ℕ) : slopeFee d p ≤ 2*COneRotation.ratioFee d p := by
  have ht := part_bound d p
  have hu := quotient_bound (pairWidth d p) p
  unfold slopeFee COneRotation.ratioFee
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Half Ratio TM
section

/-! # Generate the scaled slope circuit from binary widths -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

theorem slopeFee_fast (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => slopeFee (g a) (p₀ a)) := by
  have hb := partFee_fast hg hp
  exact nplus hb (nplus hb (quotientFee_fast (pairWidth_fast hg hp) hp))
theorem slopeWord_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hp : Fast p₀) :
    TableBits (fun a => slopeWord (l a) (f a) (g a) (p₀ a)) := by
  intro j hj
  have hb := partFee_fast hg hp
  have hw := pairWidth_fast hg hp
  exact zeroHigh_fast hf (nplus (nplus hw hp) (fast_const 1))
    (quotientWord_fast (nplus (nplus hl hb) hb) hf hw hp) hj
theorem slopeRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hp : Fast p₀) (hs : TableBits S) :
    TableRows (fun a => slopeRows (l a) (f a) (g a) (p₀ a) (S a)) := by
  intro i hi
  have hu := partFee_fast hg hp
  have hb := nplus hl hu
  have hx : TableBits (fun a => zeroHigh (f a) (g a+1) (S a)) :=
    fun {_} hj => zeroHigh_fast hf (nplus hg (fast_const 1)) hs hj
  have hz : TableBits (fun a _ => f a) := fun {_} _ => hf
  apply concat_fast hu (partRows_fast hl hf hg hp (powerWord_fast hf hg) hx hz) _ hi
  intro j hj
  exact concat_fast hu (partRows_fast hb hf hg hp hx hz (powerWord_fast hf hp))
    (quotientRows_fast (nplus hb hu) hf (pairWidth_fast hg hp) hp
      (radPartWord_fast hl hg hp) (radPartWord_fast hb hg hp)) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Angle
section

/-! # The explicit clipped half-angle satisfies both the approximation and exact endpoint -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

open ElementaryFixed (W val)
open COneRotation (frac prec target bitsOut clip angleFee)
variable {L : ℕ} {L₀ : ℕ → ℕ} {u₀ : COneRotation.Word L}

def angleEval (x : COneRotation.Word L) : W (COneRotation.digits L) :=
  if x.msb then 0 else arcEval (prec L) (COneRotation.ratio (prec L) (d:=frac L) x)

theorem angleEval_error (x : COneRotation.Word L) :
    |val (angleEval x)-target x| ≤ 4*((2:ℝ)^prec L)⁻¹ ∧
      (2^frac L ≤ x.toNat → val (angleEval x) = 0) := by
  by_cases hx : 2^frac L ≤ x.toNat
  · have ht : target x = 0 := by
      simp [target,COneRotation.clip_high x hx,COneRotation.slope]
    have hz : val (angleEval x) = 0 := by
      simp [angleEval,(COneRotation.upper x).mpr hx,val]
    exact ⟨by rw [ht,hz,sub_self,abs_zero]; positivity,fun _ => hz⟩
  have hm : x.msb ≠ true := fun h => hx ((COneRotation.upper x).mp h)
  have hc : clip x = COneRotation.mag (frac L) x :=
    min_eq_right (COneRotation.mag_le (lt_of_not_ge hx))
  have hr := COneRotation.ratio_accuracy (prec L) (d:=frac L) x (lt_of_not_ge hx)
  rw [← hc] at hr
  let r := COneRotation.ratio (prec L) (d:=frac L) x
  have he₀ : ((2:ℝ)^prec L)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hd : |ElementaryFunctions.input (prec L) r| ≤ (↑(4:ℕ):ℝ) := by
    obtain ⟨hl,hu⟩ := COneRotation.slope_range (COneRotation.clip_range x).1
    rw [abs_le] at hr ⊢
    unfold r
    push_cast
    constructor <;> linarith
  refine ⟨?_,fun h => (hx h).elim⟩
  rw [angleEval,if_neg hm]
  exact (abs_sub_le _ (Real.arctan (ElementaryFunctions.input (prec L) r)) _).trans
    ((add_le_add (arcEval_error _ _ hd) ((COneRotation.arc_lip _ _).trans hr)).trans_eq (by ring))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Angle Run
section

/-! # The actual Boolean angle computation and its signed output -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

open ElementaryFixed (W val)
open COneRotation (frac prec target bitsOut clip angleFee)
variable {L : ℕ} {L₀ : ℕ → ℕ} {u₀ : COneRotation.Word L}

def angleWidth (L : ℕ) := ratioWidth (frac L) (prec L)
def angleCost (L : ℕ) :=
  slopeFee (frac L) (prec L) + (arcFee (angleWidth L) (prec L)+4*bitsOut L)
def angleWord (n L : ℕ) :=
  moved (n+slopeFee (frac L) (prec L)+arcFee (angleWidth L) (prec L))
def angleRows (n z L : ℕ) (X : ℕ → ℕ) :=
  let d := frac L
  let p := prec L
  let b := n+slopeFee d p
  concatAt (slopeFee d p) (slopeRows n z d p X)
    (concatAt (arcFee (angleWidth L) p) (arcRows b z (angleWidth L) p (slopeWord n z d p))
      (moveRows (b+arcFee (angleWidth L) p) (X d) (fun _ => z) (arcWord b z (angleWidth L) p)))

theorem angle_before (n L : ℕ) : Accepts (n+angleCost L) (bitsOut L) (angleWord n L) := by
  rw [angleCost,← Nat.add_assoc,← Nat.add_assoc]
  exact moved_before _ _

theorem angleWidth_pos (L : ℕ) : 0 < angleWidth L := Nat.succ_pos _
theorem angle_safe (hz : z+2 ≤ n) (hx : Accepts n (frac L+1) X) :
    Live n (angleCost L) (angleRows n z L X) := by
  have hi := Nat.le_add_right n (slopeFee (frac L) (prec L))
  have hj := hi.trans (Nat.le_add_right _ (arcFee (angleWidth L) (prec L)))
  have hu : z < n := by omega
  apply concat_safe (slope_safe hz hx (prec L))
  apply concat_safe (arc_safe (angleWidth_pos L) (hz.trans hi)
    (slope_before hu (frac L) (prec L)) (prec L))
  exact move_safe (fun _ _ => hu.trans_le hj)
    (arc_before (hu.trans_le hi) (angleWidth L) (prec L))
    ((hx _ (Nat.lt_succ_self _)).trans_le hj)

theorem angle_run (hz : FixedPair v z) (hx : Stores v X u₀)
    (h : Runs n (angleCost L) (angleRows n z L X) v) :
    Stores v (angleWord n L) (angleEval u₀) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  have hr := arc_run (angleWidth_pos L) hz (slope_run hz hx hf) hu
  have he := move_stores ht (zero_stores hz (bitsOut L)) hr
  have hh : v (X (frac L)) = u₀.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    exact hx (frac L) (by unfold frac;omega)
  rw [hh] at he
  exact he

theorem angle_bound (L : ℕ) : angleCost L ≤ 2*angleFee L := by
  have hs := slope_bound (frac L) (prec L)
  have ha := arc_bound (angleWidth L) (prec L)
  simp only [angleCost,angleFee,angleWidth,arcDegree] at *
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Angle TM
section

/-! # Generate clipped angle output and gate addresses with the actual polynomial coefficients -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open ElementaryRatio (radWidth radInputs sqrtCharge sqrtWord)
open COneRotation (rootWidth pairWidth ratioWidth leftRoot rightRoot)
variable {p : ℕ} {x : BitVec w} {p₀ : ℕ → ℕ}

open ElementaryFixed (W val)
open COneRotation (frac prec target bitsOut clip angleFee)
variable {L : ℕ} {L₀ : ℕ → ℕ} {u₀ : COneRotation.Word L}

theorem frac_small (h : Small L₀) : Small (fun a => frac (L₀ a)) :=
  ((Small.const 12).mul h).add (Small.const 1)
theorem prec_small (h : Small L₀) : Small (fun a => prec (L₀ a)) :=
  ((Small.const 6).mul h).add (Small.const 4)
theorem angleDigits_small (h : Small L₀) : Small (fun a => COneRotation.digits (L₀ a)) :=
  ((prec_small h).add (Small.const 1)).add (Small.const 1)
theorem bitsOut_small (h : Small L₀) : Small (fun a => bitsOut (L₀ a)) :=
  ((Small.const 2).mul (angleDigits_small h)).add (Small.const 4)
theorem ratioWidth_small (hg : Small g) (hp : Small p₀) :
    Small (fun a => ratioWidth (g a) (p₀ a)) := by
  have hi := (((hg.add (Small.const 2)).add (Small.const 3)).add hp).add (Small.const 1)
  have hj := (hi.add (Small.const 1)).add (Small.const 3)
  exact ((hj.add hp).add (Small.const 1)).add (Small.const 1)
theorem angleWidth_small (h : Small L₀) : Small (fun a => angleWidth (L₀ a)) :=
  ratioWidth_small (frac_small h) (prec_small h)

theorem angleCost_fast (h : Small L₀) : Fast (fun a => angleCost (L₀ a)) := by
  have hp := prec_small h
  exact nplus (slopeFee_fast (frac_small h).binary hp.binary)
    (nplus (arcFee_fast (angleWidth_small h) hp) (nprod (fast_const 4) (bitsOut_small h).binary))
theorem angleWord_fast (hl : Fast l) (h : Small L₀) :
    TableBits (fun a => angleWord (l a) (L₀ a)) := by
  intro j hj
  have hp := prec_small h
  have hb := nplus hl (slopeFee_fast (frac_small h).binary hp.binary)
  exact moved_fast (nplus hb (arcFee_fast (angleWidth_small h) hp)) hj
theorem angleRows_fast (hl : Fast l) (hf : Fast f) (h : Small L₀) (hs : TableBits S) :
    TableRows (fun a => angleRows (l a) (f a) (L₀ a) (S a)) := by
  intro i hi
  have hp := prec_small h
  have hd := (frac_small h).binary
  have hw := angleWidth_small h
  have hc := slopeFee_fast hd hp.binary
  have hb := nplus hl hc
  have ha := arcFee_fast hw hp
  apply concat_fast hc (slopeRows_fast hl hf hd hp.binary hs) _ hi
  intro j hj
  exact concat_fast ha (arcRows_fast hb hf hw hp (slopeWord_fast hl hf hd hp.binary))
    (move_fast (nplus hb ha) (hs hd) (fun {_} _ => hf) (arcWord_fast hb hf hw hp)) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Turn
section

/-! # A controlled rotation and its two physical wire addresses -/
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

open Control
open COneRotation (rotate line ray rotate_ray)
open SKTwoRotation (lo hi lo_ne_hi bit_cases)
variable {α : Type} [Data α] {φ : α → ℝ} {p : α → ℕ}

theorem digit_exists (i j : Fin n) (hij : i ≠ j) :
    ∃ k : Fin (n-1), bitLayout i (.inr k) = j := by
  obtain ⟨k,hk⟩ := (bitLayout i).surjective j
  cases k with
  | inl k =>
    rw [Subsingleton.elim k 0,bitLayout_index] at hk
    exact (hij hk).elim
  | inr k => exact ⟨k,hk⟩

def controlDigit (i j : Fin n) (hij : i ≠ j) : Fin (n-1) :=
  (digit_exists i j hij).choose

def turning (i j : Fin n) (hij : i ≠ j) (a : ℝ) : Circuit n :=
  digitGate (bitLayout i) (controlDigit i j hij) (rotate a)

theorem turning_run (i j : Fin n) (hij : i ≠ j) (φ : ℝ) (p : Bool → Bits n)
    (h : ∀ b, p b i = b) (hp : ∀ b t, t ≠ i → p b t = p false t) (θ : ℝ) :
    run (turning i j hij φ) (line p θ) = line p (θ + if p false j then φ else 0) := by
  let e := bitLayout i
  let k := controlDigit i j hij
  have hi : e (.inl 0) = i := bitLayout_index i
  have hk : e (.inr k) = j := (digit_exists i j hij).choose_spec
  change run (digitGate e k (rotate φ)) _ = _
  let s := (splitBits e (p false)).1
  have he (b : Bool) : p b = pack e s (fun _ => b) := by
    funext t
    obtain ⟨u,rfl⟩ := e.surjective t
    cases u with
    | inl u => rw [pack_left,Subsingleton.elim u 0,hi,h]
    | inr u =>
      rw [pack_right]
      exact hp b _ (by rw [←hi]; exact e.injective.ne (by simp))
  have hl (v : ℝ) (t : Bits (n-1)) :
      split e (line p v) t = if t=s then ray v else 0 := by
    simp only [line,he,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,GridFlagAux.split_ket]
    by_cases ht : t=s <;> simp [ht,ray,line]
  have hs : s k = p false j := by rw [←hk]; rfl
  apply (split e).injective
  apply PiLp.ext
  intro t
  rw [digitGate_run,hl,hl]
  by_cases ht : t=s
  · subst t
    simp only [if_true,hs]
    split <;> simp [rotate_ray]
  · simp [ht]

def turnMatrix (a : ℝ) : UnitaryOn 2 :=
  multiplex (flat 1 1) (fun t => if t 0 then rotate a else LinearIsometryEquiv.refl ℂ (Space 1))

def turnGate (i j : Fin n) (hij : i ≠ j) (a : ℝ) : Gate n :=
  ⟨2, Or.inr rfl, _, promote (bitLayout i) (bitLayout (controlDigit i j hij)), turnMatrix a⟩

theorem describe_turn (i j : Fin n) (hij : i ≠ j) (a : ℝ) (r : ℕ)
    (A : Numerators 2) (h : Accurate (turnMatrix a) A r) :
    Describes r (turnGate i j hij a) (recordTwo i.val j.val A) := by
  let g := turnGate i j hij a
  let k := controlDigit i j hij
  refine ⟨A,h,?_⟩
  have h₀ : TMParse.wire g 0 = i.val := by
    change (bitLayout i (.inl 0)).val = i.val
    rw [bitLayout_index]
  have h₁ : TMParse.wire g 1 = j.val := by
    change (bitLayout i (.inr (bitLayout k (.inl 0)))).val = j.val
    rw [bitLayout_index,show bitLayout i (.inr k) = j from (digit_exists i j hij).choose_spec]
  rw [TMMatrix.record_eq g A,TMParse.two_heading g rfl,h₀,h₁]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Turn Matrix
section

/-! # Uniform numerical entries for the controlled real rotation -/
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

open Control
open COneRotation (rotate line ray rotate_ray)
open SKTwoRotation (lo hi lo_ne_hi bit_cases)
variable {α : Type} [Data α] {φ : α → ℝ} {p : α → ℕ}

open NandCompiler (ket)
theorem turn_entry (a : ℝ) (t s x y : Bits 1) :
    entry 2 (turnMatrix a) (pack (flat 1 1) t x) (pack (flat 1 1) s y) =
    if t = s then (if t 0 then entry 1 (rotate a) x y else if x = y then 1 else 0) else 0 := by
  change turnMatrix a (ket (pack (flat 1 1) s y)) (pack (flat 1 1) t x) = _
  rw [← split_pack,turnMatrix,multiplex_block,GridFlagAux.split_ket]
  by_cases h : t = s
  · rw [if_pos h,if_pos h]
    cases ht : t 0 <;> simp [Generation.entry,ket,PiLp.single_apply]
  · rw [if_neg h,if_neg h,map_zero]
    rfl

theorem rotation_printer (hφ : Printable φ) (hb : ∀ q, |φ q| ≤ 4) (x y : Bits 1) :
    Printable (fun q => (entry 1 (rotate (φ q)) x y).re) ∧
    Printable (fun q => (entry 1 (rotate (φ q)) x y).im) := by
  have hs : Printable (fun q => Real.sin (φ q)) := Printable.sine hφ hb
  have hc : Printable (fun q => Real.cos (φ q)) := Printable.cosine hφ hb
  have hn : Printable (fun q => - Real.sin (φ q)) := Printable.neg hs
  have hz := @printable_exact α _ _ Exact.zero
  have he (a : ℝ) (x y : Bits 1) : entry 1 (rotate a) x y = COneRotation.turn a (ket y) x := rfl
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    simp only [he,COneRotation.turn_lo,COneRotation.turn_hi,ket,PiLp.single_apply,if_true,mul_one,
      if_neg lo_ne_hi,if_neg lo_ne_hi.symm,mul_zero,zero_add,add_zero,sub_zero,zero_sub,
      Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero] <;>
    first | exact ⟨hs,hz⟩ | exact ⟨hc,hz⟩ | exact ⟨hn,hz⟩

theorem turn_printer (hφ : Printable φ) (hb : ∀ q, |φ q| ≤ 4) (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ q, Accurate (turnMatrix (φ q)) (A q) (p q) := by
  apply matrix_printer _ hp
  intro x y
  obtain ⟨t,x,rfl⟩ := GridFlagAux.pack_surj (flat 1 1) x
  obtain ⟨s,y,rfl⟩ := GridFlagAux.pack_surj (flat 1 1) y
  have hz := @printable_exact α _ _ Exact.zero
  have ho := @printable_exact α _ _ Exact.one
  simp only [turn_entry]
  by_cases h : t = s
  · simp only [if_pos h]
    by_cases ht : t 0 = true
    · simp only [if_pos ht]
      exact rotation_printer hφ hb x y
    · simp only [if_neg ht]
      split
      · exact ⟨ho,hz⟩
      · exact ⟨hz,hz⟩
  · simp only [if_neg h]
    exact ⟨hz,hz⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Turn TM
section

/-! # A single printer for the rotating target gate and its control -/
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

open TMPlaceCore (cat fast_unsigned)

theorem turning_print {W : ℕ → ℕ} {i j : ∀ q, Fin (W q)} (hij : ∀ q, i q ≠ j q)
    {φ : ℕ → ℝ} (hw : Fast W) (hi : Fast (fun q => (i q).val))
    (hj : Fast (fun q => (j q).val))
    (hφ : Printable (fun q : ℕ × Ix × Ix => φ q.1)) (hb : ∀ q, |φ q| ≤ 4) :
    Uniform parameters W (fun q => turning (i q) (j q) (hij q) (φ q)) := by
  let C := fun q => turning (i q) (j q) (hij q) (φ q)
  let encode := fun q : ℕ × ℕ => (q.1, SmallEraseTM.input q)
  have h := fast_id (α:=ℕ × Ix × Ix)
  obtain ⟨A,hA,eA⟩ := turn_printer hφ (fun q => hb q.1) (Small.of_fast h.snd.snd)
  have ht := fast_recordTwo (hi.comp h.fst) (hj.comp h.fst) hA
  have hh := fast_unsigned.comp (hw.comp h.fst)
  apply (uniform_iff parameters C).mpr
  refine ⟨_,(cat hh ht).apply (u:=encode)
    (EffectiveLibraryInteger.tuple (binary_k C) (parse C)),?_⟩
  intro q
  refine ⟨[recordTwo (i q.1).val (j q.1).val (A (encode q))],.cons
    (describe_turn _ _ (hij q.1) _ _ _ (eA (encode q))) .nil,?_⟩
  rw [List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Compact
section

/-! # Exact truncation of redundant sign bits and the compact signed rotation sum -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}

theorem angleEval_bound {L : ℕ} (x : COneRotation.Word L) :
    |val (angleEval x)| < 2 := by
  obtain ⟨ha,hb⟩ := COneRotation.slope_range (COneRotation.clip_range x).1
  have ht : 0 ≤ COneRotation.target x := Real.arctan_nonneg.mpr ha
  have hu := Real.arctan_strictMono.monotone hb
  rw [Real.arctan_one] at hu
  have ht' : COneRotation.target x ≤ Real.pi / 4 := hu
  have h : (16:ℝ) ≤ 2^COneRotation.prec L := by
    rw [show (16:ℝ) = 2^4 by norm_num]
    exact pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show 4 ≤ COneRotation.prec L by unfold COneRotation.prec; omega)
  have hi := one_div_le_one_div_of_le (show (0:ℝ)<16 by norm_num) h
  rw [one_div,one_div] at hi
  have he := (angleEval_error x).1
  rw [abs_le] at he
  rw [abs_lt]
  constructor <;> linarith [Real.pi_le_four]

theorem compact_exact (x : W p) (h : |val x| < 2) :
    (x.setWidth (p+2)).toInt = x.toInt := by
  have hv : |x.toInt| < (2:ℤ)^(p+2-1) := by
    rw [val,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^p),div_lt_iff₀ (by positivity),
      mul_comm (2:ℝ),← pow_succ] at h
    rw [show p+2-1 = p+1 by omega]
    exact_mod_cast h
  rw [← BitVec.signExtend_eq_setWidth_of_le _ (by omega)]
  exact ElementaryBits.exact_cast (by omega) hv

def spinWeight (p i : ℕ) : ℝ := 2*(2:ℝ)^(min i p) / 2^p

theorem spinWeight_bound (p i : ℕ) : |spinWeight p i| ≤ 4 := by
  unfold spinWeight
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (min_le_right i p),
    (by positivity : (0:ℝ)<2^p)]

theorem short_angle (y : BitVec (p+2)) :
    (∑ i ∈ Finset.range (p+1), if y.getLsbD i then spinWeight p i else 0)
      + (if y.getLsbD (p+1) then (-4:ℝ) else 0) =
    2*((y.toInt:ℝ)/2^p) := by
  have h := COneRotation.nat_angle y p
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_castSucc,Fin.val_last] at h
  rw [← Fin.sum_univ_eq_sum_range]
  have hh : (∑ i : Fin (p+1), if y.getLsbD i.val then spinWeight p i.val else 0) =
      ∑ i : Fin (p+1), if y.getLsbD i.val then 2*2^i.val/(2:ℝ)^p else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [spinWeight,min_eq_left (by omega : i.val ≤ p)]
  rw [hh,eq_sub_of_add_eq h,COneRotation.signed_real,BitVec.msb_eq_getLsbD_last,
    show p+2-1=p+1 by omega]
  cases y.getLsbD (p+1) <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    field_simp <;> ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin
section

/-! # A signed binary sum of controlled turns on a contiguous register -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}

def spinTarget (n u : ℕ) := left (n+1) u (right n 1 0)
def spinControl (n : ℕ) (h : p+2 ≤ u) (i : ℕ) : Fin (n+1+u) :=
  ⟨n+1+min i (p+1),by omega⟩

theorem spinApart (n : ℕ) (h : p+2 ≤ u) (i : ℕ) :
    spinTarget n u ≠ spinControl n h i := by
  intro he
  have : n = n+1+min i (p+1) := congrArg Fin.val he
  omega

def spinStep (n : ℕ) (h : p+2 ≤ u) (i : ℕ) :=
  turning _ _ (spinApart n h i) (spinWeight p i)

def spinRows (n : ℕ) (h : p+2 ≤ u) :=
  rowRange (spinStep n h) (p+1) ++ turning _ _ (spinApart n h (p+1)) (-4)

theorem spinRows_length (n : ℕ) (h : p+2 ≤ u) :
    (spinRows n h).length = p+2 := by
  have h₁ : ∀ i, (spinStep n h i).length = 1 := fun _ => rfl
  have ht := rowRange_fee (k:=p+1) (U:=spinStep n h) (t:=1) (fun i => (h₁ i.val).le) _ le_rfl
  have hb := row_length_lower (spinStep n h) (fun i => by rw [h₁];omega) (p+1)
  rw [spinRows,List.length_append,show (turning _ _ (spinApart n h (p+1)) (-4)).length = 1 from rfl]
  omega

theorem spinRows_run (h : p+2 ≤ u) (v : Bool → Bits (n+1+u)) (y : BitVec (p+2))
    (h₁ : ∀ b, v b (spinTarget n u) = b)
    (h₂ : ∀ b i, i ≠ spinTarget n u → v b i = v false i)
    (hv : AtBits (observe (v false)) (n+1) (code y)) (θ : ℝ) :
    run (spinRows n h) (line v θ) = line v (θ + 2*((y.toInt:ℝ)/2^p)) := by
  have hy (i : ℕ) (hi : i ≤ p+1) : v false (spinControl n h i) = y.getLsbD i := by
    rw [← observe_at (v false) (spinControl n h i)]
    change observe (v false) (n+1+min i (p+1)) = _
    rw [min_eq_left hi]
    exact hv (⟨i,by omega⟩ : Fin (p+2))
  have hs (r : ℕ) (hr : r ≤ p+1) :
      run (rowRange (spinStep n h) r) (line v θ) = line v (θ +
        ∑ i ∈ Finset.range r, if y.getLsbD i then spinWeight p i else 0) := by
    induction r with
    | zero =>
      rw [Finset.sum_range_zero,add_zero]
      rfl
    | succ r ih =>
      rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
        ← rowRange,ih (by omega),Finset.sum_range_succ,spinStep,
        turning_run _ _ _ _ v h₁ h₂,hy r (by omega),add_assoc θ]
  rw [spinRows,run_append,hs _ le_rfl,turning_run _ _ _ _ v h₁ h₂,hy _ le_rfl,
    add_assoc θ,short_angle]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin TM
section

/-! # Binary generation of the signed-angle gate list, including its sign row -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}

theorem spinStep_print {j : ℕ → ℕ} (hn : Fast n₀) (hp : Small p₀) (hu : Fast u₀)
    (h : ∀ q, p₀ q+2 ≤ u₀ q) (hj : Fast j) :
    Uniform parameters (fun q => n₀ q+1+u₀ q)
      (fun q => spinStep (n₀ q) (h q) (j q)) := by
  have hr := nplus hn (fast_const 1)
  have hb := hp.add (Small.const 1)
  have hm := small_of_cap (min_binary hj hp.binary) hp (fun _ => min_le_right _ _)
  have hx := (fast_id (α:=ℕ × Ix × Ix)).fst
  exact turning_print (fun q => spinApart (n₀ q) (h q) (j q))
    (φ:=fun q => spinWeight (p₀ q) (j q)) (nplus hr hu) hn (nplus hr (min_binary hj hb.binary))
    (printable_exact ((Exact.two.mul (Exact.two.pow (hm.comp hx))).div (Exact.two.pow (hp.comp hx))))
    (fun _ => spinWeight_bound _ _)

theorem spinRows_print (hn : Fast n₀) (hp : Small p₀) (hu : Fast u₀)
    (h : ∀ q, p₀ q+2 ≤ u₀ q) :
    Uniform parameters (fun q => n₀ q+1+u₀ q)
      (fun q => spinRows (n₀ q) (h q)) := by
  have hr := nplus hn (fast_const 1)
  have hw := nplus hr hu
  have hb := (hp.add (Small.const 1)).binary
  have ht : Uniform parameters (fun q => n₀ q+1+u₀ q)
      (fun q => rowRange (spinStep (n₀ q) (h q)) (p₀ q+1)) :=
    uniform_range (fun q => spinStep (n₀ q) (h q)) hw hb
      (fun q => row_length_lower (spinStep (n₀ q) (h q)) (fun _ => Nat.zero_lt_one) (p₀ q+1))
      (spinStep_print (hn.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)
        (hu.comp TMPair.unpair.fst) (fun z => h z.unpair.1) TMPair.unpair.snd)
  have hf : Exact (fun _ : ℕ × Ix × Ix => (-4:ℝ)) := by
    rw [show (4:ℝ) = 2*2 by norm_num]
    exact (Exact.two.mul Exact.two).neg
  exact TMAdjoint.uniform_append ht (turning_print (fun q => spinApart (n₀ q) (h q) (p₀ q+1))
    (φ:=fun _ => -4) hw hn (nplus hr (min_binary hb hb)) (printable_exact hf)
    (fun _ => by norm_num))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin Run
section

/-! # Exact compute, rotate and uncompute on all real rays with a common scratch register -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}

def spinning (h : p+2 ≤ u) (C : Circuit (n+1+u)) :=
  C ++ spinRows n h ++ dagger C

theorem spinning_run {C : Circuit (n+1+u)} (h : p+2 ≤ u) (hu : p+2+t ≤ u)
    {x : BitVec n} {y : BitVec (p+2)}
    (hc : Transfer C 0 (n+1) (n+1+(p+2)) t (code x) (code y)) (θ : ℝ) :
    run (spinning h C) (line (plain u x) θ) = line (plain u x) (θ + 2*((y.toInt:ℝ)/2^p)) := by
  have hs (b : Bool) : ∃ z, run C (ket (plain u x b)) = ket z ∧
      AtBits (observe z) (n+1) (code y) ∧ Keeps (n+1) (p+2) (observe (plain u x b)) (observe z) := by
    obtain ⟨hx,hz⟩ := at_join.mp (read_all (plain u x b))
    rw [Nat.zero_add,at_zero] at hz
    obtain ⟨z,he,hf⟩ := hc _ (at_join.mp hx).1 (blank_slice hz hu)
    exact ⟨z,he,xor_load hf (blank_weaken hz h),hf.2⟩
  choose v he hv hk using hs
  have h₁ (b : Bool) : v b (spinTarget n u) = b := by
    rw [← observe_at (v b) (spinTarget n u),hk b (spinTarget n u).val (Or.inl (Nat.lt_succ_self n)),observe_at]
    exact COneRotation.plain_at x b
  have h₂ (b : Bool) (i : Fin (n+1+u)) (hi : i ≠ spinTarget n u) : v b i = v false i := by
    rw [← observe_at (v b) i,← observe_at (v false) i]
    by_cases hj : i.val < n+1 ∨ n+1+(p+2) ≤ i.val
    · rw [hk b _ hj,hk false _ hj,observe_at,observe_at]
      exact COneRotation.plain_off x b i hi
    let j : Fin (p+2) := ⟨i.val-(n+1),by omega⟩
    have hj' : i.val = n+1+j.val := by dsimp [j]; omega
    rw [hj',hv b j,hv false j]
  have hed (a : ℝ) : run C (line (plain u x) a) = line v a := by
    simp only [line,map_add,map_smul,he]
  rw [spinning,run_append,run_append,hed,spinRows_run h v y h₁ h₂ (hv false),← hed,
    run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin Bank
section

/-! # Realization of the signed fixed-point rotation from chronological NAND rows -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}
variable {R : ℕ → Step} {O : ℕ → ℕ}
variable {R₀ : ℕ → ℕ → Step} {O₀ : ℕ → ℕ → ℕ} {t₀ : ℕ → ℕ}

theorem spinWindow (n : ℕ) (h : p+2+t < u) :
    Windows (n+1+u) 0 n (n+1) (p+2) (n+1+(p+2)) t :=
  ⟨by omega,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

theorem spinRoom (h : p+2+t < u) : p+2 ≤ u := by omega

def spinBank (h : p+2+t < u) (hr : Live n t R) (ho : Accepts (n+t) (p+2) O) :=
  spinning (spinRoom h) (windowEmit (spinWindow n h) hr ho)

theorem spinBank_length (h : p+2+t < u) (hr : Live n t R) (ho : Accepts (n+t) (p+2) O) :
    p+2 ≤ (spinBank h hr ho).length ∧ (spinBank h hr ho).length ≤ 24*t + 3*(p+2) := by
  have he := (window_cost (spinWindow n h) hr ho).2
  rw [spinBank,spinning,List.length_append,List.length_append,dagger_cost,spinRows_length]
  omega

theorem spinBank_run (h : p+2+t < u) (hr : Live n t R) (ho : Accepts (n+t) (p+2) O)
    {x : BitVec n} {y : W p} (hb : |val y| < 2)
    (he : ∀ v, AtBits v 0 (code x) → Runs n t R v → Stores v O y) (θ : ℝ) :
    run (spinBank h hr ho) (line (plain u x) θ) = line (plain u x) (θ + 2*val y) := by
  have ht : Transfer (windowEmit (spinWindow n h) hr ho) 0 (n+1) (n+1+(p+2)) t
      (code x) (code (y.setWidth (p+2))) := by
    apply window_transfer
    intro v hv hr i
    change v (O i.val) = (y.setWidth (p+2)).getLsbD i.val
    have hi : i.val < p+2 := i.isLt
    rw [BitVec.getLsbD_setWidth]
    simpa only [decide_eq_true hi,Bool.true_and] using he v hv hr i.val (by omega)
  exact (spinning_run (spinRoom h) h.le ht θ).trans (by rw [compact_exact y hb]; rfl)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin Bank TM
section

/-! # One Turing machine for the compute, turn and inverse gate lists -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}
variable {R : ℕ → Step} {O : ℕ → ℕ}
variable {R₀ : ℕ → ℕ → Step} {O₀ : ℕ → ℕ → ℕ} {t₀ : ℕ → ℕ}

theorem spinBank_print (hn : Fast n₀) (hp : Small p₀) (ht : Fast t₀) (hu : Fast u₀)
    (hr : TableRows (fun z : ℕ => R₀ z.unpair.1))
    (ho : TableBits (fun z : ℕ => O₀ z.unpair.1))
    (h : ∀ q, p₀ q+2+t₀ q < u₀ q) (hs : ∀ q, Live (n₀ q) (t₀ q) (R₀ q))
    (ha : ∀ q, Accepts (n₀ q+t₀ q) (p₀ q+2) (O₀ q)) :
    Uniform parameters (fun q => n₀ q+1+u₀ q) (fun q => spinBank (h q) (hs q) (ha q)) := by
  have hx := nplus hn (fast_const 1)
  have hy := (hp.add (Small.const 2)).binary
  have hj := nat_sub.comp ((hy.comp TMPair.unpair.fst).pair (fast_const 1))
  have hc := window_print (R:=R₀) (O:=O₀) (nplus hx hu) (fast_const 0) hn hx hy (nplus hx hy) ht
    (hr TMPair.unpair.snd) (ho (min_binary TMPair.unpair.snd hj))
    (fun q => spinWindow (n₀ q) (h q)) hs ha
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hc (spinRows_print hn hp hu (fun q => spinRoom (h q))))
    (TMAdjoint.uniform_dagger hc)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Polar
section

/-! # Turning from a computed dyadic probability with the original angular error bound -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}
variable {R : ℕ → Step} {O : ℕ → ℕ}
variable {R₀ : ℕ → ℕ → Step} {O₀ : ℕ → ℕ → ℕ} {t₀ : ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude ideal)
variable {L : ℕ} {L₀ : ℕ → ℕ}

def polarFee (t L : ℕ) := 2+(t+angleCost L)
def polarRows (n t L : ℕ) (R : ℕ → Step) (O : ℕ → ℕ) :=
  concatAt 2 firstPair (concatAt t R (angleRows (n+2+t) n L O))

theorem polar_safe (hr : Live (n+2) t R) (ho : Accepts (n+2+t) (frac L+1) O) :
    Live n (polarFee t L) (polarRows n t L R O) :=
  concat_safe (firstPair_safe n) (concat_safe hr (angle_safe (Nat.le_add_right _ _) ho))

theorem polar_before (n t L : ℕ) :
    Accepts (n+polarFee t L) (COneRotation.digits L+2) (angleWord (n+2+t) L) := by
  rw [polarFee,← Nat.add_assoc,← Nat.add_assoc]
  intro i hi
  exact angle_before _ _ _ (by unfold bitsOut;omega)

def polar (h : COneRotation.digits L+2+polarFee t L < u)
    (hr : Live (n+2) t R) (ho : Accepts (n+2+t) (frac L+1) O) :=
  spinBank h (polar_safe hr ho) (polar_before n t L)

theorem polar_run (h : COneRotation.digits L+2+polarFee t L < u)
    (hr : Live (n+2) t R) (ho : Accepts (n+2+t) (frac L+1) O)
    {x : BitVec n} {y : COneRotation.Word L}
    (he : ∀ v, AtBits v 0 (code x) → FixedPair v n → Runs (n+2) t R v → Stores v O y)
    (θ : ℝ) :
    run (polar h hr ho) (line (plain u x) θ) = line (plain u x) (θ + 2*val (angleEval y)) := by
  apply spinBank_run _ _ _ (angleEval_bound y)
  intro v hx hv
  obtain ⟨hf,hg⟩ := concat_run hv
  obtain ⟨hu,ht⟩ := concat_run hg
  exact angle_run (firstPair_run hf) (he v hx (firstPair_run hf) hu) ht

def polarCoeff (y : COneRotation.Word L) := amplitude (val (angleEval y))
theorem polar_unit (y : COneRotation.Word L) : (∑ b, ‖polarCoeff y b‖^2) = 1 :=
  COneRotation.amplitude_unit _
theorem polar_error (y : COneRotation.Word L) :
    (∑ b, ‖polarCoeff y b - ideal y b‖^2) ≤ ((2:ℝ)^L)⁻¹^12 :=
  COneRotation.amplitude_error y _ (angleEval_error y).1
theorem polar_top (y : COneRotation.Word L) (h : 2^(12*L+1) ≤ y.toNat) :
    polarCoeff y false = 1 ∧ polarCoeff y true = 0 := by
  simp [polarCoeff,amplitude,(angleEval_error y).2 h]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Polar TM
section

/-! # Time and gate bounds for the probability-controlled rotation machine -/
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

open COneRotation (rotate line ray plain)
open BitCircuit (code)
open NandCompiler (ket join zeros left right)
open ElementaryFixed (W val)
variable {p : ℕ} {p₀ n₀ u₀ : ℕ → ℕ}
variable {R : ℕ → Step} {O : ℕ → ℕ}
variable {R₀ : ℕ → ℕ → Step} {O₀ : ℕ → ℕ → ℕ} {t₀ : ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude ideal)
variable {L : ℕ} {L₀ : ℕ → ℕ}

theorem polar_print (hn : Fast n₀) (hL : Small L₀) (ht : Fast t₀) (hu : Fast u₀)
    (hr : TableRows (fun z : ℕ => R₀ z.unpair.1)) (ho : TableBits (fun z : ℕ => O₀ z.unpair.1))
    (h : ∀ q, COneRotation.digits (L₀ q)+2+polarFee (t₀ q) (L₀ q) < u₀ q)
    (hs : ∀ q, Live (n₀ q+2) (t₀ q) (R₀ q))
    (ha : ∀ q, Accepts (n₀ q+2+t₀ q) (frac (L₀ q)+1) (O₀ q)) :
    Uniform parameters (fun q => n₀ q+1+u₀ q) (fun q => polar (h q) (hs q) (ha q)) := by
  have hx := hn.comp TMPair.unpair.fst
  have hy := ht.comp TMPair.unpair.fst
  have hz := hL.comp TMPair.unpair.fst
  have hb := nplus (nplus hx (fast_const 2)) hy
  have hc := nplus (fast_const 2) (nplus ht (angleCost_fast hL))
  apply spinBank_print (R₀:=fun q => polarRows (n₀ q) (t₀ q) (L₀ q) (R₀ q) (O₀ q))
    (O₀:=fun q => angleWord (n₀ q+2+t₀ q) (L₀ q)) hn (angleDigits_small hL) hc hu _
    (angleWord_fast hb hz) h (fun q => polar_safe (hs q) (ha q)) (fun _ => polar_before _ _ _)
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (fun {_} hj => concat_fast hy hr (angleRows_fast hb hx hz ho) hj) hi

theorem polar_space (t L : ℕ) :
    COneRotation.digits L+2+polarFee t L < t+(16*angleFee L+1) := by
  have hp : 2+bitsOut L*3 ≤ angleFee L := by simp only [angleFee]; omega
  have hb := angle_bound L
  unfold bitsOut at hp
  unfold polarFee
  omega

theorem polar_length (h : COneRotation.digits L+2+polarFee t L < u)
    (hr : Live (n+2) t R) (ho : Accepts (n+2+t) (frac L+1) O) :
    L+1 ≤ (polar h hr ho).length ∧
    (polar h hr ho).length ≤ 24*t+(bitsOut L+1)*(384*angleFee L+3) := by
  obtain ⟨hl,hu⟩ := spinBank_length h (polar_safe hr ho) (polar_before n t L)
  constructor
  · exact Nat.le_trans (by unfold COneRotation.digits COneRotation.prec;omega) hl
  refine hu.trans ?_
  have hp : 2+bitsOut L*3 ≤ angleFee L := by simp only [angleFee]; omega
  have hd : COneRotation.digits L+2 ≤ bitsOut L := by unfold bitsOut;omega
  have ht : 384*angleFee L+3 ≤ (bitsOut L+1)*(384*angleFee L+3) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hb := angle_bound L
  unfold polarFee
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Gate
section

/-! # NAND test for a prefix and the optional false branch of the address -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

theorem exact_reads {x y : Bits w} (h : Runs n (exactCost w) (exactRows n w X Y c) v)
    (hx : Reads v X x) (hy : Reads v Y y) :
    v (exactAddr n w) = (v c && decide (x = y)) := by
  have ha : Stores v X (bitvec w x) := stores_code.mpr (by rw [code_bitvec]; exact hx)
  have hb : Stores v Y (bitvec w y) := stores_code.mpr (by rw [code_bitvec]; exact hy)
  rw [exact_result h (stores_nat.mp ha) (stores_nat.mp hb) (bitvec w x).isLt (bitvec w y).isLt]
  have he : (bitvec w x).toNat = (bitvec w y).toNat ↔ x=y :=
    ⟨fun h => by
      have ht := congrArg (fun z : BitVec w => code z) (BitVec.eq_of_toNat_eq h)
      rwa [code_bitvec,code_bitvec] at ht,by rintro rfl; rfl⟩
  simp only [he]

def prefixFlag (z i j : ℕ) (b : Bool) := bitAddr z (if b then !j.testBit i else true)
def prefixRows (n z a i j : ℕ) (b : Bool) :=
  exactRows n i (fun l => a+l) (fixedWord z j) (prefixFlag z i j b)

theorem prefix_safe (hz : z+2 ≤ n) (ha : a+w ≤ n) (j : ℕ) (b : Bool) :
    Live n (exactCost w) (prefixRows n z a w j b) :=
  exact_safe (fun l hl => by omega) ((fixedWord_safe z j w).weaken hz)
    (by unfold prefixFlag bitAddr;split_ifs <;> omega)

theorem prefix_run (i : Fin (digits N)) (j : Fin N) (x : Bits i.val) (b : Bool)
    (hz : FixedPair v z) (hx : AtBits v a x)
    (h : Runs n (exactCost i.val) (prefixRows n z a i.val j.val b) v) :
    v (exactAddr n i.val) = decide (test (extend x) i b (code j)) := by
  let y : Bits i.val := fun l => j.val.testBit l.val
  have hy : Reads v (fixedWord z j.val) y := fun l => fixedWord_run hz _ _ _ l.isLt
  have hx' : Reads v (fun l => a+l) x := hx
  have he : x=y ↔ ∀ t < i, code j t = extend x t := by
    constructor
    · rintro rfl t ht
      rw [COneTree.extend,dif_pos (show t.val < i.val from ht)]
      exact fin_numbered _ _
    · intro hh
      funext l
      let t : Fin (digits N) := ⟨l.val,l.isLt.trans i.isLt⟩
      have ht := hh t (show l.val < i.val from l.isLt)
      rw [COneTree.extend,dif_pos (show t.val < i.val from l.isLt)] at ht
      exact ht.symm.trans (fin_numbered _ _)
  rw [exact_reads h hx' hy,prefixFlag,bitAddr_run hz]
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [SmallPrepare.test,he,fin_numbered j i,and_comm]

theorem prefixRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hi : Fast i)
    (hj : Fast j) (b : Bool) :
    TableRows (fun q => prefixRows (l q) (e q) (f q) (i q) (j q) b) := by
  have hb : Fast (fun q => if b then !(j q).testBit (i q) else true) := by
    cases b
    · exact fast_const true
    · have hh (v : Bool) : (!v) = if v then false else true := by cases v <;> rfl
      simp only [if_true,hh]
      exact (testbit_two hj hi).branch (fast_const false) (fast_const true)
  intro r hr
  exact exactRows_fast hl hi (fun {_} hx => nplus hf hx)
    (fixedWord_fast he hj) (bitAddr_fast he hb) hr

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Piece
section

/-! # Select one dyadic score and add it into a signed accumulator -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

def tableWidth (N L : ℕ) := N*(precision L+1)
def prefixInput (N L i : ℕ) := tableWidth N L+i
def scorePiece (n z N L i j : ℕ) (b : Bool) :=
  let a := precision L+1
  concatAt (exactCost i) (prefixRows n z (tableWidth N L) i j b)
    (moveRows (n+exactCost i) (exactAddr n i)
      (zeroHigh z a (wordAt 0 a j)) (fun _ => z))
def pieceWork (L i : ℕ) := exactCost i+4*wide L
def picked (n i : ℕ) := moved (n+exactCost i)

theorem picked_before (n L i : ℕ) : Accepts (n+pieceWork L i) (wide L) (picked n i) := by
  rw [pieceWork,← Nat.add_assoc]
  exact moved_before _ _

theorem scorePiece_safe (hz : z+2 ≤ n) (ha : prefixInput N L w ≤ n) (j : Fin N) (b : Bool) :
    Live n (pieceWork L w) (scorePiece n z N L w j.val b) := by
  have hx : Accepts n (precision L+1) (wordAt 0 (precision L+1) j.val) := by
    intro i hi
    have ht := (wordAt_inside 0 j i hi).2
    unfold prefixInput tableWidth at ha
    omega
  apply concat_safe (prefix_safe hz ha _ _)
  exact move_safe (zeroHigh_safe (by omega) (hx.weaken (Nat.le_add_right _ _)) _)
    (fun _ _ => by omega) (exact_before _ _)

def pickedNat (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) (b : Bool) (j : Fin N) :=
  if test (extend x) i b (code j) then (s j).toNat else 0

theorem scorePiece_run (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val)
    (b : Bool) (j : Fin N) (hz : FixedPair v z)
    (hs : AtBits v 0 (code (Packed.mk s))) (hx : AtBits v (tableWidth N L) x)
    (h : Runs n (pieceWork L i.val) (scorePiece n z N L i.val j.val b) v) :
    Stores v (picked n i.val) (BitVec.ofNat (wide L) (pickedNat s i x b j)) := by
  obtain ⟨hf,hg⟩ := concat_run h
  have ha : Stores v (wordAt 0 (precision L+1) j.val) (s j) :=
    stores_code.mpr (reads_packed_at hs j)
  have hu := move_stores hg (zeroHigh_stores hz ha (wide L)) (zero_stores hz (wide L))
  simp only [prefix_run i j x b hz hx hf,decide_eq_true_eq] at hu
  have he : (s j).setWidth (wide L) = BitVec.ofNat (wide L) (s j).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rw [he] at hu
  unfold pickedNat
  by_cases ht : test (extend x) i b (code j)
  · rw [if_pos ht] at hu ⊢;exact hu
  · rw [if_neg ht] at hu ⊢;exact hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Amount
section

/-! # The complete conditional sum on the packed score table -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

def amountTile (L i : ℕ) := pieceWork L i+sumFee (wide L)
def amountBase (n L i j : ℕ) := n+amountTile L i*j
def amountPort (n z L i j : ℕ) :=
  if j = 0 then (fun _ => z) else sumWord (amountBase n L i (j-1)+pieceWork L i)
def amountLayer (n z N L i : ℕ) (b : Bool) (j : ℕ) :=
  let a := amountBase n L i j
  concatAt (pieceWork L i) (scorePiece a z N L i j b)
    (sumRows (a+pieceWork L i) (amountPort n z L i j) (picked a i))
def amountRows (n z N L i : ℕ) (b : Bool) := tile (amountTile L i) (amountLayer n z N L i b)
def amountWork (N L i : ℕ) := amountTile L i*N

theorem amountBase_next (n L i j : ℕ) :
    amountBase n L i (j+1) = amountBase n L i j+pieceWork L i+sumFee (wide L) := by
  simp only [amountBase,Nat.mul_succ,amountTile,Nat.add_assoc]
theorem amountPort_next (n z L i j : ℕ) :
    amountPort n z L i (j+1) = sumWord (amountBase n L i j+pieceWork L i) := by
  rw [amountPort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]

theorem amount_before (hz : z < n) (L i j : ℕ) :
    Accepts (amountBase n L i j) (wide L) (amountPort n z L i j) := by
  cases j with
  | zero =>
    rw [amountPort,if_pos rfl]
    exact fun _ _ => hz.trans_le (Nat.le_add_right _ _)
  | succ j =>
    rw [amountPort_next,amountBase_next]
    exact sum_before _ _

theorem amount_safe (hz : z+2 ≤ n) (ha : prefixInput N L w ≤ n) (b : Bool) :
    Live n (amountWork N L w) (amountRows n z N L w b) := by
  apply tile_safe
  intro j hj
  have ht : n ≤ amountBase n L w j := Nat.le_add_right _ _
  apply concat_safe (scorePiece_safe (hz.trans ht) (ha.trans ht) ⟨j,hj⟩ _)
  exact sum_safe ((amount_before (show z<n by omega) L w j).weaken (Nat.le_add_right _ _))
    (picked_before _ _ _)

theorem amount_run (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val)
    (b : Bool) (hz : FixedPair v z)
    (hs : AtBits v 0 (code (Packed.mk s))) (hx : AtBits v (tableWidth N L) x)
    (h : Runs n (amountWork N L i.val) (amountRows n z N L i.val b) v) :
    Stores v (amountPort n z L i.val N) (SmallPrepare.word s (extend x) i b) := by
  let f := fun j => if hj : j < N then pickedNat s i x b ⟨j,hj⟩ else 0
  have hh (m : ℕ) (hm : m ≤ N) : Stores v (amountPort n z L i.val m)
      (BitVec.ofNat (wide L) (∑ j ∈ Finset.range m, f j)) := by
    induction m with
    | zero =>
      rw [amountPort,if_pos rfl,Finset.sum_range_zero]
      exact zero_stores hz _
    | succ m ih =>
      obtain ⟨hf,hg⟩ := concat_run (tile_run h m hm)
      have hu := scorePiece_run s i x b ⟨m,hm⟩ hz hs hx hf
      rw [amountPort_next,Finset.sum_range_succ,BitVec.ofNat_add]
      have he : f m = pickedNat s i x b ⟨m,hm⟩ := dif_pos hm
      rw [he]
      exact sum_run (ih (by omega)) hu hg
  have he : amount s (extend x) i b = ∑ j ∈ Finset.range N, f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [dif_pos j.isLt]
    rfl
  rw [SmallPrepare.word,he,BitVec.ofInt_natCast]
  exact hh N le_rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Amount TM
section

/-! # Binary addressing of all conditional sums -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

theorem tableWidth_fast (hN : Fast N₀) (hL : Fast L₀) :
    Fast (fun q => tableWidth (N₀ q) (L₀ q)) :=
  nprod hN (nplus (address_precision_fast.comp hL) (fast_const 1))

theorem prefixInput_fast (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => prefixInput (N₀ q) (L₀ q) (i q)) :=
  nplus (tableWidth_fast hN hL) hi

theorem wideAmount_fast (hL : Fast L₀) : Fast (fun q => wide (L₀ q)) :=
  nplus (nplus hL (address_precision_fast.comp hL)) (fast_const 3)

theorem scorePiece_fast (hl : Fast l) (he : Fast e) (hN : Fast N₀) (hL : Fast L₀)
    (hi : Fast i) (hj : Fast j) (b : Bool) :
    TableRows (fun q => scorePiece (l q) (e q) (N₀ q) (L₀ q) (i q) (j q) b) := by
  intro r hr
  have hf := nplus (address_precision_fast.comp hL) (fast_const 1)
  have ht := exactCost_fast hi
  exact concat_fast ht (prefixRows_fast hl he (tableWidth_fast hN hL) hi hj b)
    (move_fast (nplus hl ht) (exactAddr_fast hl hi)
      (zeroHigh_fast he hf (wordAt_fast (fast_const 0) hf hj)) (fun {_} _ => he)) hr

theorem pieceWork_fast (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => pieceWork (L₀ q) (i q)) :=
  nplus (exactCost_fast hi) (nprod (fast_const 4) (wideAmount_fast hL))
theorem amountTile_fast (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => amountTile (L₀ q) (i q)) :=
  nplus (pieceWork_fast hL hi) (sumFee_fast (wideAmount_fast hL))
theorem amountWork_fast (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => amountWork (N₀ q) (L₀ q) (i q)) :=
  nprod (amountTile_fast hL hi) hN
theorem amountBase_fast (hl : Fast l) (hL : Fast L₀) (hi : Fast i) (hj : Fast j) :
    Fast (fun q => amountBase (l q) (L₀ q) (i q) (j q)) :=
  nplus hl (nprod (amountTile_fast hL hi) hj)
theorem amountPort_fast (hl : Fast l) (he : Fast e) (hL : Fast L₀) (hi : Fast i) (hj : Fast j) :
    TableBits (fun q => amountPort (l q) (e q) (L₀ q) (i q) (j q)) := by
  intro r hr
  simp only [amountPort,ite_apply]
  exact fast_if_eq (z:=0) hj he
    (sumWord_fast (nplus (amountBase_fast hl hL hi (nat_sub.comp (hj.pair (fast_const 1))))
      (pieceWork_fast hL hi)) hr)
theorem amountRows_fast (hl : Fast l) (he : Fast e) (hN : Fast N₀) (hL : Fast L₀)
    (hi : Fast i) (b : Bool) :
    TableRows (fun q => amountRows (l q) (e q) (N₀ q) (L₀ q) (i q) b) := by
  intro r hr
  apply tile_fast (amountTile_fast hL hi) hr
  intro j u hj hu
  have ha := amountBase_fast hl hL hi hj
  have ht := pieceWork_fast hL hi
  exact concat_fast ht (scorePiece_fast ha he hN hL hi hj b)
    (sumRows_fast (nplus ha ht) (amountPort_fast hl he hL hi hj)
      (fun {_} hm => moved_fast (nplus ha (exactCost_fast hi)) hm)) hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Saturate
section

/-! # Integer division followed by exact saturation at one -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open CTwoRoundScalar (clip)
open ElementaryRatio (division)
variable {p : ℕ}
def saturateWork (w p : ℕ) := quotientFee w p + countPair (w+p+1)
def saturatePort (n w p : ℕ) := pairResult (n+quotientFee w p) (w+p+1)
def saturateRows (n z w p : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (quotientFee w p) (quotientRows n z w p X Y)
    (pairRows (n+quotientFee w p) (w+p+1) true (powerWord z p) (quotientWord n z w p))

theorem saturate_before (n w p : ℕ) :
    Accepts (n+saturateWork w p) (p+1) (saturatePort n w p) := by
  rw [saturateWork,← Nat.add_assoc]
  exact fun _ hi => pair_before _ _ _ (by omega)

theorem saturate_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (p : ℕ) : Live n (saturateWork w p) (saturateRows n z w p X Y) :=
  concat_safe (quotient_safe hw hz hx hy _)
    (pair_safe (power_safe (hz.trans (Nat.le_add_right _ _)) _ _)
      (quotient_before (by omega) _ _) true)

theorem saturate_run {x y : BitVec w} (hw : 0 < w) (hz : FixedPair v z)
    (hx : Stores v X x) (hy : Stores v Y y) (hs : 0 ≤ x.toInt * y.toInt)
    (h : Runs n (saturateWork w p) (saturateRows n z w p X Y) v) :
    Stores v (saturatePort n w p) (clip w p (division p (x,y))) := by
  obtain ⟨hf,hg⟩ := concat_run h
  have hr := quotient_run hw hz hx hy hf
  let r := division p (x,y)
  have hsign : r.1 ≠ true := by
    change decide (x.toInt * y.toInt < 0) ≠ true
    exact fun hh => (not_lt.mpr hs) (of_decide_eq_true hh)
  have hp := stores_nat.mp (power_stores hz p (w+p+1))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CTwoRoundScalar.pow_fits w p)] at hp
  have he : Encodes v (w+p+1) (saturatePort n w p) (min (2^p) r.2.toNat) :=
    pair_action hg hp (stores_nat.mp hr) (CTwoRoundScalar.pow_fits w p) r.2.isLt
  change Stores _ _ (clip w p r)
  rw [clip,if_neg hsign]
  intro i hi
  rw [he _ (by omega)]
  split
  · rename_i ht
    rw [min_eq_left ht.le,BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and]
  · rename_i ht
    rw [min_eq_right (le_of_not_gt ht),BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and]
    rfl

theorem saturate_bound (w p : ℕ) : saturateWork w p ≤
    2*ElementaryRatio.divCharge w p + CTwoRound.clipCost w p := by
  have hb := Nat.pow_le_pow_right (show 0<w+p+2 by omega) (by decide : 1≤3)
  rw [pow_one] at hb
  exact Nat.add_le_add (quotient_bound w p) (by unfold countPair CTwoRound.clipCost;omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Score
section

/-! # Reading the conditional probability at any depth directly from the packed scores -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open COneRotation (frac)
def readWork (N L i : ℕ) :=
  amountWork N L i + (amountWork N L i + saturateWork (wide L) (frac L))
def readPort (n N L i : ℕ) :=
  saturatePort (n+amountWork N L i+amountWork N L i) (wide L) (frac L)
def readRows (n z N L i : ℕ) :=
  let t := amountWork N L i
  concatAt t (amountRows n z N L i true)
    (concatAt t (amountRows (n+t) z N L i false)
      (saturateRows (n+t+t) z (wide L) (frac L) (amountPort n z L i N) (amountPort (n+t) z L i N)))

theorem readPort_before (n N L i : ℕ) : Accepts (n+readWork N L i) (frac L+1) (readPort n N L i) := by
  rw [readWork,← Nat.add_assoc,← Nat.add_assoc]
  exact saturate_before _ _ _

theorem readScore_safe (hz : z+2 ≤ n) (ha : prefixInput N L w ≤ n) :
    Live n (readWork N L w) (readRows n z N L w) := by
  have ht := Nat.le_add_right n (amountWork N L w)
  have hg := Nat.le_add_right (n+amountWork N L w) (amountWork N L w)
  apply concat_safe (amount_safe hz ha _)
  apply concat_safe (amount_safe (hz.trans ht) (ha.trans ht) _)
  exact saturate_safe (by unfold wide;omega) (hz.trans (ht.trans hg))
    ((amount_before (by omega) L w N).weaken hg) (amount_before (by omega) L w N) _

theorem readScore_run (hN : N ≤ 2^L) (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val)
    (hz : FixedPair v z) (hs : AtBits v 0 (code (Packed.mk s))) (hx : AtBits v (tableWidth N L) x)
    (h : Runs n (readWork N L i.val) (readRows n z N L i.val) v) :
    Stores v (readPort n N L i.val) (reading s (extend x) i) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  refine saturate_run (by unfold wide;omega) hz (amount_run s i x true hz hs hx hf)
    (amount_run s i x false hz hs hx hu) ?_ ht
  rw [SmallPrepare.word_exact hN,SmallPrepare.word_exact hN]
  positivity

theorem amount_bound_fee (N L : ℕ) (i : Fin (digits N)) :
    amountWork N L i.val ≤ 8*SmallPrepare.wordPrice N L := by
  have hp := Nat.pow_le_pow_right (show 0<wide L+1 by omega) (by decide : 1≤3)
  rw [pow_one] at hp
  have he : amountTile L i.val ≤ 8*(SmallPrepare.piece N L+16*(wide L+1)^3) := by
    unfold amountTile pieceWork exactCost sumFee SmallPrepare.piece
    omega
  have hh := Nat.mul_le_mul_left N he
  rw [← Nat.mul_assoc,Nat.mul_comm N 8,Nat.mul_assoc] at hh
  unfold amountWork SmallPrepare.wordPrice
  rw [Nat.mul_comm (amountTile _ _)]
  omega

theorem readWork_bound (N L : ℕ) (i : Fin (digits N)) :
    readWork N L i.val ≤ 8*SmallPrepare.ratioPrice N L := by
  have hp := amount_bound_fee N L i
  have he := saturate_bound (wide L) (frac L)
  unfold readWork SmallPrepare.ratioPrice
  unfold frac at he ⊢
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Score TM
section

/-! # Binary machine for conditional probability circuits with saturation -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open COneRotation (frac)

theorem saturateWork_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => saturateWork (e q) (g q)) :=
  nplus (quotientFee_fast he hg) (countPair_fast (nplus (nplus he hg) (fast_const 1)))

theorem saturatePort_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => saturatePort (l q) (e q) (g q)) :=
  fun {_} hj => pairResult_fast (nplus hl (quotientFee_fast he hg))
    (nplus (nplus he hg) (fast_const 1)) hj

theorem saturateRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => saturateRows (l q) (f q) (e q) (g q) (S q) (T q)) := by
  intro r hr
  have hx := quotientFee_fast he hg
  exact concat_fast hx (quotientRows_fast hl hf he hg hs ht)
    (pairRows_fast (nplus hl hx) (nplus (nplus he hg) (fast_const 1)) (fast_const true)
      (powerWord_fast hf hg) (quotientWord_fast hl hf he hg)) hr

theorem frac_binary (hL : Fast L₀) : Fast (fun q => frac (L₀ q)) :=
  nplus (nprod (fast_const 12) hL) (fast_const 1)

theorem readWork_fast (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => readWork (N₀ q) (L₀ q) (i q)) := by
  have ht := amountWork_fast hN hL hi
  exact nplus ht (nplus ht (saturateWork_fast (wideAmount_fast hL) (frac_binary hL)))

theorem readPort_fast (hl : Fast l) (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    TableBits (fun q => readPort (l q) (N₀ q) (L₀ q) (i q)) := by
  intro r hr
  have ht := amountWork_fast hN hL hi
  exact saturatePort_fast (nplus (nplus hl ht) ht) (wideAmount_fast hL) (frac_binary hL) hr

theorem readRows_fast (hl : Fast l) (he : Fast e) (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    TableRows (fun q => readRows (l q) (e q) (N₀ q) (L₀ q) (i q)) := by
  intro r hr
  have ht := amountWork_fast hN hL hi
  have hh := nplus hl ht
  apply concat_fast ht (amountRows_fast hl he hN hL hi true) _ hr
  intro a ha
  exact concat_fast ht (amountRows_fast hh he hN hL hi false)
    (saturateRows_fast (nplus hh ht) he (wideAmount_fast hL) (frac_binary hL)
      (amountPort_fast hl he hL hi hN) (amountPort_fast hh he hL hi hN)) ha

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Turn
section

/-! # A physical tree layer within the original cost bound -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open SmallPrepare (price capacity ratioPrice)
open COneCost (per)
open COneTree (branch snoc)
open NandCompiler (ket join zeros)
open COneRotation (plain line)
variable {I : ℕ → ℕ}

theorem readTurn_space (L : ℕ) (i : Fin (digits N)) :
    COneRotation.digits L+2+polarFee (readWork N L i.val) L < price N L := by
  refine (polar_space _ _).trans_le (Nat.le_trans (m:=per (capacity N L) L) ?_
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hh := readWork_bound N L i
  unfold per capacity COneRotation.budget
  omega

def readTurn (L : ℕ) (i : Fin (digits N)) :=
  let n := prefixInput N L i.val
  polar (readTurn_space L i)
    (readScore_safe (le_refl (n+2)) (show prefixInput N L i.val ≤ n+2 from Nat.le_add_right _ _))
    (readPort_before (n+2) N L i.val)

theorem readTurn_length (L : ℕ) (i : Fin (digits N)) :
    L+1 ≤ (readTurn L i).length ∧ (readTurn L i).length ≤ per (capacity N L) L := by
  let n := prefixInput N L i.val
  obtain ⟨hl,hu⟩ := polar_length (readTurn_space L i)
    (readScore_safe (le_refl (n+2)) (show prefixInput N L i.val ≤ n+2 from Nat.le_add_right _ _))
    (readPort_before (n+2) N L i.val)
  refine ⟨hl,hu.trans ?_⟩
  have hh := readWork_bound N L i
  unfold per capacity COneRotation.budget
  omega

def scoresAndPrefix (s : Scores N L) (x : Bits w) : BitVec (prefixInput N L w) :=
  bitvec _ (join (code (Packed.mk s)) x)

theorem scoresAndPrefix_code (s : Scores N L) (x : Bits w) :
    code (scoresAndPrefix s x) = join (code (Packed.mk s)) x :=
  code_bitvec (b:=prefixInput N L w) _

theorem readTurn_run (hN : N ≤ 2^L) (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) :
    run (readTurn L i) (ket (plain (price N L) (scoresAndPrefix s x) false)) =
      ∑ b, polarCoeff (reading s (extend x) i) b • ket (plain (price N L) (scoresAndPrefix s x) b) := by
  let n := prefixInput N L i.val
  have ht : run (readTurn L i) (line (plain (price N L) (scoresAndPrefix s x)) 0) =
      line (plain (price N L) (scoresAndPrefix s x))
        (0 + 2*ElementaryFixed.val (angleEval (reading s (extend x) i))) := by
    refine polar_run (readTurn_space L i)
      (readScore_safe (le_refl (n+2)) (show prefixInput N L i.val ≤ n+2 from Nat.le_add_right _ _))
      (readPort_before (n+2) N L i.val) ?_ 0
    intro v hv hz hr
    rw [scoresAndPrefix_code] at hv
    obtain ⟨hs,hx⟩ := at_join.mp hv
    rw [Nat.zero_add] at hx
    exact readScore_run hN s i x hz hs hx hr
  have h₀ : ket (plain (price N L) (scoresAndPrefix s x) false) =
      line (plain (price N L) (scoresAndPrefix s x)) 0 := by simp [line]
  rw [h₀,ht,zero_add,Fintype.sum_bool]
  exact add_comm _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Turn TM
section

/-! # Generating every address rotation at binary input precision -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open SmallPrepare (price capacity ratioPrice)
open COneCost (per)
open COneTree (branch snoc)
open NandCompiler (ket join zeros)
open COneRotation (plain line)
variable {I : ℕ → ℕ}

variable {J : ∀ q, Fin (digits (N₀ q))}

theorem readTurn_small (hN : Fast N₀) (hL : Small L₀) (hi : Fast (fun q => (J q).val)) :
    Uniform parameters (fun q => prefixInput (N₀ q) (L₀ q) (J q).val + 1 + price (N₀ q) (L₀ q))
      (fun q => readTurn (L₀ q) (J q)) := by
  have hn := prefixInput_fast hN hL.binary hi
  have he := hn.comp TMPair.unpair.fst
  have hf := nplus he (fast_const 2)
  have hh := hN.comp TMPair.unpair.fst
  have hp := hL.binary.comp TMPair.unpair.fst
  have hj := hi.comp TMPair.unpair.fst
  exact polar_print (R₀:=fun q => readRows (prefixInput (N₀ q) (L₀ q) (J q).val + 2)
      (prefixInput (N₀ q) (L₀ q) (J q).val) (N₀ q) (L₀ q) (J q).val)
    (O₀:=fun q => readPort (prefixInput (N₀ q) (L₀ q) (J q).val + 2)
      (N₀ q) (L₀ q) (J q).val)
    hn hL (readWork_fast hN hL.binary hi) (prepare_price_fast hN hL.binary)
    (readRows_fast hf he hh hp hj) (readPort_fast hf hh hp hj)
    (fun q => readTurn_space (L₀ q) (J q))
    (fun q => readScore_safe le_rfl (Nat.le_add_right _ _)) (fun _ => readPort_before _ _ _ _)

theorem readTurn_print (hN : Fast N₀) (hL : Fast L₀) (hi : Fast (fun q => (J q).val)) :
    Uniform parameters (fun q => prefixInput (N₀ q) (L₀ q) (J q).val + 1 + price (N₀ q) (L₀ q))
      (fun q => readTurn (L₀ q) (J q)) :=
  uniform_unary (w:=fun q L => prefixInput (N₀ q) L (J q).val + 1 + price (N₀ q) L)
    (B:=fun q L => readTurn L (J q)) hL
    (fun q => (Nat.le_succ _).trans (readTurn_length _ _).1)
    (readTurn_small (J:=fun z => J z.unpair.1)
      (hN.comp TMPair.unpair.fst) unaryValue_small (hi.comp TMPair.unpair.fst))

abbrev treeWidth (N L : ℕ) := tableWidth N L + digits N + price N L

theorem treeFits (L : ℕ) (i : Fin (digits N)) :
    prefixInput N L i.val+1+price N L ≤ treeWidth N L := by
  unfold prefixInput treeWidth
  omega

def treeLayer (L : ℕ) (i : Fin (digits N)) := widen (treeFits L i) (readTurn L i)

theorem treeLayer_length (L : ℕ) (i : Fin (digits N)) :
    L+1 ≤ (treeLayer L i).length ∧ (treeLayer L i).length ≤ per (capacity N L) L := by
  rw [treeLayer,widen_length]
  exact readTurn_length _ _

theorem treeWidth_fast (hN : Fast N₀) (hL : Fast L₀) :
    Fast (fun q => treeWidth (N₀ q) (L₀ q)) :=
  nplus (nplus (tableWidth_fast hN hL) (index_fast.comp hN)) (prepare_price_fast hN hL)

theorem treeLayer_print (hN : Fast N₀) (hL : Fast L₀) (hi : Fast (fun q => (J q).val)) :
    Uniform parameters (fun q => treeWidth (N₀ q) (L₀ q)) (fun q => treeLayer (L₀ q) (J q)) :=
  widen_uniform (readTurn_print (J:=J) hN hL hi) (treeWidth_fast hN hL)
    (fun q => treeFits (L₀ q) (J q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Pad
section

/-! # Embedding a rotated prefix into the complete address and scratch space -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open SmallPrepare (price capacity ratioPrice)
open COneCost (per)
open COneTree (branch snoc)
open NandCompiler (ket join zeros)
open COneRotation (plain line)
variable {I : ℕ → ℕ}

open NandCompiler (bits_ext left right join_left join_right clean_ket)

theorem prefixPad_join (h : w ≤ m) (s : Bits a) (x : Bits w) :
    ReachPad (Nat.add_le_add_left h a) (ket (join s x)) = ket (join s (extend x)) := by
  rw [ReachPad_ket]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left,dif_pos (show (left a m i).val < a+w from i.isLt.trans_le (Nat.le_add_right _ _))]
    exact join_left s x i
  · intro i
    rw [join_right,COneTree.extend]
    by_cases hi : i.val < w
    · rw [dif_pos hi,dif_pos (show (right a m i).val < a+w from Nat.add_lt_add_left hi a)]
      exact join_right s x ⟨i.val,hi⟩
    · rw [dif_neg hi,dif_neg (show ¬ (right a m i).val < a+w from
        not_lt.mpr (Nat.add_le_add_left (le_of_not_gt hi) _))]

theorem prefixPad_clean (h : w ≤ m) (s : Bits a) (x : Bits w) (u : ℕ) :
    ReachPad (Nat.add_le_add_right (Nat.add_le_add_left h a) u)
      (ket (join (join s x) (zeros u))) = ket (join (join s (extend x)) (zeros u)) := by
  rw [← clean_ket,← ReachPad_add,ReachPad_comp,
    ← ReachPad_comp (Nat.add_le_add_left h a) (Nat.le_add_right _ u),
    prefixPad_join h,ReachPad_add,clean_ket]

theorem snocBits (s : Bits a) (x : Bits w) (b : Bool) :
    join (join s x) (fun _ : Fin 1 => b) = join s (snoc w (x,b)) := by
  apply bits_ext (n:=a+w) (m:=1)
  · intro j
    rw [join_left]
    obtain ⟨i,rfl⟩ := (Control.flat a w).surjective j
    cases i with
    | inl i =>
      exact (join_left s x i).trans (join_left s (snoc w (x,b)) i).symm
    | inr i =>
      exact (join_right s x i).trans ((congrFun (COneTree.init_snoc x b) i).symm.trans
        (join_right s (snoc w (x,b)) i.castSucc).symm)
  · intro j
    rw [Subsingleton.elim j 0,join_right]
    exact (COneTree.last_snoc x b).symm.trans (join_right s (snoc w (x,b)) (Fin.last w)).symm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Tree Layer
section

/-! # Action of a generated address layer on an arbitrary prefix -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open SmallPrepare (price capacity ratioPrice)
open COneCost (per)
open COneTree (branch snoc)
open NandCompiler (ket join zeros)
open COneRotation (plain line)
variable {I : ℕ → ℕ}

def prefixKet (s : Scores N L) (x : Bits w) : Space (treeWidth N L) :=
  ket (join (join (code (Packed.mk s)) (extend x : Addr N)) (zeros (price N L)))

theorem plain_prefix (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) (b : Bool) :
    ReachPad (treeFits L i) (ket (plain (price N L) (scoresAndPrefix s x) b)) =
      prefixKet s (snoc i.val (x,b)) := by
  rw [plain,scoresAndPrefix_code]
  erw [snocBits (a:=tableWidth N L) (code (Packed.mk s)) x b]
  exact prefixPad_clean (a:=tableWidth N L) i.isLt (code (Packed.mk s)) _ _

theorem plain_initial (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) :
    ReachPad (treeFits L i) (ket (plain (price N L) (scoresAndPrefix s x) false)) =
      prefixKet s x := by
  rw [plain_prefix]
  have he : (extend (snoc i.val (x,false)) : Addr N) = extend x := by
    rw [COneTree.extend_snoc x false i.isLt]
    rw [← COneTree.extend_last x i.isLt]
    exact Function.update_eq_self i (extend x)
  rw [prefixKet,he]
  rfl

theorem treeLayer_run (hN : N ≤ 2^L) (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) :
    run (treeLayer L i) (prefixKet s x) =
      ∑ b, polarCoeff (reading s (extend x) i) b • prefixKet s (snoc i.val (x,b)) := by
  rw [treeLayer,← plain_initial s i x,widen_run,readTurn_run hN]
  simp only [map_sum,map_smul,plain_prefix]

def clippedDepth (h : 0 < digits N) (j : ℕ) : Fin (digits N) :=
  ⟨min j (digits N-1),by omega⟩

theorem clippedDepth_val (h : 0 < digits N) (i : Fin (digits N)) : clippedDepth h i.val = i :=
  Fin.ext (min_eq_left (by omega))

def treePart (h : 0 < digits N) (L j : ℕ) := treeLayer L (clippedDepth h j)

def treeList (h : 0 < digits N) (L : ℕ) := rowRange (treePart h L) (digits N)

theorem treeList_bound (h : 0 < digits N) (L : ℕ) :
    (treeList h L).length ≤ price N L :=
  (rowRange_fee (k:=digits N) (t:=per (capacity N L) L) (U:=treePart h L)
    (fun _ => (treeLayer_length _ _).2) _ le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Tree List
section

/-! # A coherent sum over every generated branch with the score table restored -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open SmallPrepare (price capacity ratioPrice)
open COneCost (per)
open COneTree (branch snoc)
open NandCompiler (ket join zeros)
open COneRotation (plain line)
variable {I : ℕ → ℕ}

def branchCoeff (s : Scores N L) (y : Addr N) (i : Fin (digits N)) := polarCoeff (reading s y i)

theorem tree_prefix (h : 0 < digits N) (hN : N ≤ 2^L) (s : Scores N L)
    (r : ℕ) (hr : r ≤ digits N) :
    run (rowRange (treePart h L) r) (prefixKet s (zeros 0)) =
      ∑ x, branch (branchCoeff s) r x • prefixKet s x := by
  induction r with
  | zero =>
    simp only [branch,Fintype.sum_unique,one_smul]
    rfl
  | succ r ih =>
    let i : Fin (digits N) := ⟨r,hr⟩
    have hi : clippedDepth h r = i := clippedDepth_val h i
    rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      run_append,← rowRange,ih (by omega),treePart,hi,map_sum,
      ← Equiv.sum_comp (snoc r),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul,treeLayer_run hN,Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [COneTree.branch_snoc _ x b hr,smul_smul]
    rfl

theorem treeList_column {A : Type} (h : 0 < digits N) (hN : N ≤ 2^L)
    (s : A → Packed N (BitVec (precision L+1))) :
    COneCost.Column s (fun x => branch (branchCoeff (s x).data) (digits N))
      (price N L) (treeList h L) := by
  intro x
  have ht := tree_prefix h hN (s x).data _ le_rfl
  simp only [prefixKet,COneTree.extend_empty,COneTree.extend_full] at ht
  exact ht

theorem treeList_print (hN : Fast N₀) (hL : Fast L₀) (h : ∀ q, 0 < digits (N₀ q)) :
    Uniform parameters (fun q => treeWidth (N₀ q) (L₀ q)) (fun q => treeList (h q) (L₀ q)) := by
  have hi := index_fast.comp hN
  have hq := hN.comp TMPair.unpair.fst
  have hm := min_binary TMPair.unpair.snd
    (nat_sub.comp ((index_fast.comp hq).pair (fast_const 1)))
  exact uniform_range (fun q => treePart (h q) (L₀ q)) (treeWidth_fast hN hL) hi
    (fun q => row_length_lower (treePart (h q) (L₀ q)) (fun i =>
      (Nat.succ_pos _).trans_le (treeLayer_length (L₀ q) (clippedDepth (h q) i)).1) _)
    (treeLayer_print (J:=fun z => clippedDepth (h z.unpair.1) z.unpair.2)
      hq (hL.comp TMPair.unpair.fst) hm)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Tree Driver
section

/-! # Closing the initial coherent growth pass with a single binary printer -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open SmallPrepare (precision digits Scores Addr test amount reading wide)
open LabelConversion (Packed)
open COneTree (extend)
open GridFlagAux (bitvec code_bitvec)
variable {L : ℕ} {j L₀ N₀ : ℕ → ℕ} {B : Bool}

open SmallPrepare (price capacity ratioPrice)
open COneCost (per)
open COneTree (branch snoc)
open NandCompiler (ket join zeros)
open COneRotation (plain line)
variable {I : ℕ → ℕ}

open SmallCornersBits (cap)
open SmallProbability (prob)
open Tableaux (Shape)
variable {K W : ℕ → ℕ}

theorem positiveDepth (hk : 0 < k) : 0 < digits (cap k) := by
  have ha : 0 < Nat.sqrt (2*k) := Nat.sqrt_pos.mpr (by omega)
  by_contra! hh
  have he := Nat.le_pow_clog (by decide : 1<2) (cap k)
  rw [show Nat.clog 2 (cap k) = 0 from Nat.eq_zero_of_le_zero hh,pow_zero] at he
  unfold cap at he
  omega

def treeDriver (hk : 0 < k) (L : ℕ) : PackedDriver k L := treeList (positiveDepth hk) L

theorem treeDriver_run (hk : 0 < k) (hc : cap k ≤ 2^L) :
    PackedDrives k L (treeDriver hk L) := by
  refine ⟨treeList_bound _ _,_,treeList_column (positiveDepth hk) hc (tableOf (k:=k) L),?_⟩
  intro s
  let x : Scores (cap k) L := (tableOf L s).data
  have hs := SmallProbability.total s
  have hm := SmallPrepare.mass_pos hc x (prob s) hs (tableOf_estimate s)
  have ht : digits (cap k) ≤ cap k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact COneError.total (f:=polarCoeff) ht (SmallPrepare.law_nonneg _)
    (SmallPrepare.law_sum _ hm) (SmallPrepare.accurate hc x hm) polar_unit polar_error
    (SmallPrepare.close _ _ hs (tableOf_estimate s) hm)

theorem treeDriver_print (hK : Fast K) (hL : Fast L₀) (h : ∀ q, 0 < K q) :
    Uniform parameters (fun q => driverWidth (K q) (L₀ q))
      (fun q => treeDriver (h q) (L₀ q)) :=
  treeList_print (cap_fast.comp hK) hL (fun q => positiveDepth (h q))

def actualAddress (hk : 0 < k) (hn : SmallGrowth.room k L ≤ N) :=
  packedAddress hk hn (treeDriver hk L)

theorem actualAddress_pass (hk : 0 < k) (hc : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ N) :
    InitialPass k L (SmallGrowth.fits hn).1 (SmallGrowth.fits hn).2.1 (actualAddress hk hn) :=
  packedAddress_pass hk hn (treeDriver_run hk hc)

theorem actualAddress_print (hK : Fast K) (hL : Fast L₀) (hW : Fast W) (h : ∀ q, 0 < K q)
    (hn : ∀ q, SmallGrowth.room (K q) (L₀ q) ≤ W q) :
    Uniform parameters W (fun q => actualAddress (h q) (hn q)) :=
  packedAddress_print hK hL hW h hn (treeDriver_print hK hL h)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Conditional Sign
section

/-! # A physical controlled sign for the second branch of a Young reflection -/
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

open BinaryQFT (pair localGate diag diag_apply)
open NandCompiler (ket)
open TMPlaceCore (cat fast_unsigned)
def signAngle (x : Bits 2) : ℝ := if x 0 && x 1 then Real.pi else 0
def pairedSign (i j : Fin n) (h : i ≠ j) := localGate (pair i j h) (.inr rfl) (diag signAngle)

theorem signAngle_exp (x : Bits 2) :
    Complex.exp (signAngle x * Complex.I) = if x 0 && x 1 then -1 else 1 := by
  rw [signAngle];split <;> simp [Complex.exp_pi_mul_I]

theorem pairedSign_run (i j : Fin n) (h : i ≠ j) (x : Bits n) :
    run [pairedSign i j h] (ket x) = (if x i && x j then (-1:ℂ) else 1) • ket x := by
  change (localGate (pair i j h) (.inr rfl) (diag signAngle)).act (ket x) = _
  apply PiLp.ext
  intro y
  rw [diag_apply,signAngle_exp,PiLp.smul_apply,smul_eq_mul]
  by_cases he : y=x
  · subst y; rfl
  · simp [ket,he]

theorem signAngle_printer {α : Type} [Data α] {p : α → ℕ} (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧ ∀ q, Accurate (diag signAngle) (A q) (p q) := by
  apply matrix_printer (fun _ => diag signAngle) hp
  intro x y
  have he : Generation.entry 2 (diag signAngle) x y =
      Complex.exp (signAngle x * Complex.I) * (ket y) x := rfl
  rw [he,signAngle_exp,ket,PiLp.single_apply]
  have hz := @printable_exact α _ _ Exact.zero
  have ho := @printable_exact α _ _ Exact.one
  have hn := @printable_exact α _ _ Exact.one.neg
  split <;> split <;> simp only [mul_one,mul_zero,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im,neg_zero] <;>
    first | exact ⟨hn,hz⟩ | exact ⟨ho,hz⟩ | exact ⟨hz,hz⟩

theorem pairedSign_print {W : ℕ → ℕ} {i j : ∀ q, Fin (W q)} (hij : ∀ q, i q ≠ j q)
    (hw : Fast W) (hi : Fast (fun q => (i q).val)) (hj : Fast (fun q => (j q).val)) :
    Uniform parameters W (fun q => [pairedSign (i q) (j q) (hij q)]) := by
  let C := fun q => [pairedSign (i q) (j q) (hij q)]
  let encode := fun q : ℕ × ℕ => (q.1, SmallEraseTM.input q)
  have h := fast_id (α:=ℕ × Ix × Ix)
  obtain ⟨A,hA,eA⟩ := signAngle_printer (Small.of_fast h.snd.snd)
  have ht := fast_recordTwo (hi.comp h.fst) (hj.comp h.fst) hA
  have hh := fast_unsigned.comp (hw.comp h.fst)
  apply (uniform_iff parameters C).mpr
  refine ⟨_,(cat hh ht).apply (u:=encode)
    (EffectiveLibraryInteger.tuple (binary_k C) (parse C)),?_⟩
  intro q
  refine ⟨[recordTwo (i q.1).val (j q.1).val (A (encode q))],.cons
    (describe_two _ _ (hij q.1) _ _ (eA (encode q))) .nil,?_⟩
  rw [List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

end FourierSchur.SmallUniform

end
end

-- Exterior Power Wire Clock
section

/-! Signed time digits for the phase exp(i t n_g). A single sign gate of
angle -2 suffices even on the endpoint -1. No test on a time amplitude. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Clock
open Model BitCircuit ElementaryFixed Finset
variable {p : ℕ}

def addr (p i : ℕ) : Fin (2*p+4) :=
  if h : i ≤ p then ⟨i,by omega⟩ else Fin.last (2*p+3)

def rad (p i : ℕ) : ℝ := if i ≤ p then ((2:ℝ)^(p-i))⁻¹ else -2

def part (p : ℕ) (x : Bits (2*p+4)) (i : ℕ) :=
  if x (addr p i) then rad p i else 0

theorem low (w : W p) :
    ∑ i ∈ range (p+1), part p (code w) i =
      ((w.setWidth (p+1)).toNat:ℝ) / 2^p := by
  rw [← Fin.sum_univ_eq_sum_range,← LinearOccupationOracle.number_code,
    MPSCoordinates.number_sum,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  have h : code w (addr p i.val) = code (w.setWidth (p+1)) i := by
    rw [addr,dif_pos (by omega)]
    change w.getLsbD i.val = (w.setWidth (p+1)).getLsbD i.val
    rw [BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and]
  rw [part,h,rad,if_pos (show i.val ≤ p by omega)]
  cases code (w.setWidth (p+1)) i
  · simp
  · simp only [if_true,Bool.toNat_true,mul_one,Nat.cast_pow,Nat.cast_ofNat]
    conv_rhs => arg 2; arg 2; rw [show p = i.val + (p-i.val) by omega]
    rw [pow_add]
    field_simp

theorem low_residue (w : W p) :
    (w.setWidth (p+1)).toNat = (w.toInt % (2:ℤ)^(p+1)).toNat := by
  have he : w.toNat = (w.toInt % (2:ℤ)^(2*p+4)).toNat := by
    have hk := congrArg BitVec.toNat (show BitVec.ofInt (2*p+4) w.toInt = w from BitVec.ofInt_toInt)
    rw [BitVec.toNat_ofInt] at hk
    push_cast at hk
    exact hk.symm
  rw [BitVec.toNat_setWidth,he]
  have hn := Int.emod_nonneg w.toInt (by positivity : (2:ℤ)^(2*p+4) ≠ 0)
  rw [← Int.emod_emod_of_dvd w.toInt (pow_dvd_pow (2:ℤ) (by omega : p+1 ≤ 2*p+4)),
    Int.toNat_emod hn (by positivity)]
  norm_cast

theorem sum_digits (w : W p) (hw : |val w| ≤ 1) :
    ∑ i ∈ range (p+2), part p (code w) i = val w := by
  have he : code w (addr p (p+1)) = w.msb := by
    rw [addr,dif_neg (by omega),BitVec.msb_eq_getLsbD_last]
    rfl
  rw [sum_range_succ,low,part,he,rad,if_neg (show ¬ p+1 ≤ p by omega),low_residue,BitVec.msb_eq_toInt,ElementaryFixed.val]
  simp only [decide_eq_true_eq]
  rw [ElementaryFixed.val,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^p),div_le_one (by positivity)] at hw
  have hr : |w.toInt| ≤ (2:ℤ)^p := by exact_mod_cast hw
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have hp : (0:ℤ) < 2^p := by positivity
  split
  · have e : w.toInt % (2:ℤ)^(p+1) = w.toInt + 2^(p+1) := by
      have hh : (w.toInt + (2:ℤ)^(p+1)) % (2:ℤ)^(p+1) = w.toInt % (2:ℤ)^(p+1) := by
        rw [Int.add_emod]; simp
      rw [← hh,Int.emod_eq_of_lt (by rw [pow_succ]; omega) (by omega)]
    rw [e,← Int.cast_natCast,Int.toNat_of_nonneg (by rw [pow_succ]; omega)]
    push_cast
    rw [pow_succ,add_div,mul_div_cancel_left₀ _ (by positivity)]
    ring
  · rw [Int.emod_eq_of_lt (by omega) (by rw [pow_succ]; omega),← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega),add_zero]

end FourierSchur.ExteriorPowerWire.Clock
end

/-! The length phase as an actual gate list. One controlled angle per clock
digit and occupied-slot indicator. The pattern of indicators is arbitrary,
including sparse masks and the zero-length branch. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Clock
open Model BitCircuit ElementaryFixed Finset
open NandCompiler (join left right separate join_left join_right)
open BinaryQFT (pair diag localGate diag_apply)
variable {p m : ℕ}

def mask (m j : ℕ) : Fin (m+1) := if h : j ≤ m then ⟨j,by omega⟩ else 0
def angle (p i : ℕ) (s : Bits 2) : ℝ := if s 0 && s 1 then rad p i else 0
abbrev size (p m : ℕ) := 2*p+4+(m+1)
def digit (p m j i : ℕ) : Circuit (size p m) :=
  [localGate (pair (left (2*p+4) (m+1) (addr p i)) (right (2*p+4) (m+1) (mask m j))
    (separate _ _ _ _)) (.inr rfl) (diag (angle p i))]
def phaseRow (p m j : ℕ) := (List.range (p+2)).flatMap (digit p m j)
def gates (p m : ℕ) := (List.range (m+1)).flatMap (phaseRow p m)

theorem length_row (p m j : ℕ) : (phaseRow p m j).length = p+2 := by
  simp [phaseRow,List.length_flatMap,digit]

theorem length (p m : ℕ) : (gates p m).length = (m+1)*(p+2) := by
  simp [gates,List.length_flatMap,length_row]

theorem run_digit (j i : ℕ) (ψ : Space (size p m)) (x : Bits (2*p+4)) (y : Bits (m+1)) :
    run (digit p m j i) ψ (join x y) =
      Complex.exp (Complex.I * (part p x i:ℂ) * (y (mask m j)).toNat) * ψ (join x y) := by
  let a := left (2*p+4) (m+1) (addr p i)
  let b := right (2*p+4) (m+1) (mask m j)
  change (localGate (pair a b (separate _ _ _ _)) (.inr rfl)
    (diag (angle p i))).act ψ (join x y) = _
  have hab : a ≠ b := separate _ _ _ _
  refine (diag_apply (pair a b hab) (.inr rfl) (angle p i) ψ (join x y)).trans ?_
  change Complex.exp (((if join x y a && join x y b then rad p i else 0 : ℝ):ℂ)
    * Complex.I) * ψ (join x y) = _
  simp only [a,b,join_left,join_right,part]
  cases x (addr p i) <;> cases y (mask m j) <;> simp [mul_comm]

theorem fold {n : ℕ} (C : ℕ → Circuit n) (f : ℕ → ℂ) (z : Bits n)
    (h : ∀ i ψ, run (C i) ψ z = Complex.exp (f i) * ψ z) (N : ℕ) (ψ : Space n) :
    run ((List.range N).flatMap C) ψ z = Complex.exp (∑ i ∈ range N, f i) * ψ z := by
  induction N with
  | zero =>
    rw [List.range_zero,List.flatMap_nil,range_zero,sum_empty,Complex.exp_zero,one_mul]
    rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,h,ih,
      sum_range_succ,add_comm,Complex.exp_add,mul_assoc]

theorem run_row (j : ℕ) (ψ : Space (size p m)) (w : W p) (hw : |val w| ≤ 1)
    (y : Bits (m+1)) :
    run (phaseRow p m j) ψ (join (code w) y) =
      Complex.exp (Complex.I * val w * (y (mask m j)).toNat) * ψ (join (code w) y) := by
  rw [phaseRow,fold _ _ _ (fun i v => run_digit j i v (code w) y),
    ← sum_mul,← mul_sum,← Complex.ofReal_sum,sum_digits w hw]

def active (y : Bits (m+1)) := (univ.filter fun j => y j).card

theorem count (y : Bits (m+1)) :
    ∑ j ∈ range (m+1), ((y (mask m j)).toNat:ℂ) = active y := by
  rw [← Fin.sum_univ_eq_sum_range,active,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : mask m i.val = i := by rw [mask,dif_pos (by omega)]
  rw [h]
  cases y i <;> simp

theorem run_gates (ψ : Space (size p m)) (w : W p) (hw : |val w| ≤ 1) (y : Bits (m+1)) :
    run (gates p m) ψ (join (code w) y) =
      Complex.exp (Complex.I * val w * active y) * ψ (join (code w) y) := by
  rw [gates,fold _ _ _ (fun j v => run_row j v w hw y),← mul_sum,count]

end FourierSchur.ExteriorPowerWire.Clock
end

/-! The phase acts coherently on each retained length. This includes
superpositions, the empty mask and the complete inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Clock
open Model BitCircuit ElementaryFixed NandCompiler
variable {m p : ℕ}

theorem inverse_action (ψ : Space (size p m)) (w : W p) (hw : |val w| ≤ 1) (y : Bits (m+1)) :
    run (dagger (gates p m)) ψ (join (code w) y) =
      Complex.exp (-(Complex.I * val w * active y)) * ψ (join (code w) y) := by
  have h := run_gates (run (dagger (gates p m)) ψ) w hw y
  rw [run_dagger,LinearIsometryEquiv.apply_symm_apply] at h
  rw [run_dagger,h,← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem zeros_out (x : Bits (size p m)) (ψ : Space (size p m)) (h : ψ x = 0) :
    run (gates p m) ψ x = 0 := by
  let y := x ∘ left (2*p+4) (m+1)
  let z := x ∘ right (2*p+4) (m+1)
  have e : x = join y z := bits_ext (fun i => (join_left y z i).symm)
    (fun i => (join_right y z i).symm)
  let F (j : ℕ) := ∑ i ∈ Finset.range (p+2),
    Complex.I * (part p y i:ℂ) * (z (mask m j)).toNat
  have he (j : ℕ) (v : Space (size p m)) : run (phaseRow p m j) v (join y z) =
      Complex.exp (F j) * v (join y z) :=
    fold _ _ _ (fun i a => run_digit j i a y z) _ _
  rw [e,gates,fold _ _ _ he,← e,h,mul_zero]

theorem ket_action (w : W p) (hw : |val w| ≤ 1) (y : Bits (m+1)) :
    run (gates p m) (ket (join (code w) y)) =
      Complex.exp (Complex.I * val w * active y) • ket (join (code w) y) := by
  apply PiLp.ext
  intro x
  rw [PiLp.smul_apply,smul_eq_mul]
  by_cases hx : x = join (code w) y
  · subst x
    exact run_gates _ w hw y
  · have h : ket (join (code w) y) x = 0 := by simp [ket,hx]
    rw [zeros_out x _ h,h,mul_zero]

theorem coherent {ι : Type} [Fintype ι] (w : ι → W p) (hw : ∀ i, |val (w i)| ≤ 1)
    (y : ι → Bits (m+1)) (a : ι → ℂ) :
    run (gates p m) (∑ i, a i • ket (join (code (w i)) (y i))) =
      ∑ i, (a i * Complex.exp (Complex.I * val (w i) * active (y i))) •
        ket (join (code (w i)) (y i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ket_action _ (hw i),smul_smul]

end FourierSchur.ExteriorPowerWire.Clock
end

/-! Definition 2.1. The signed length phase and its reverse share the same
binary parameters and matrix precision. The clipped denominator method of
OriginalAlphabetTimeEntries here uses one -2 sign pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 4300
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Clock
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_le nat_lt nat_sub)
open TMPlaceCore (fast_unsigned cat)
open A2TM SmallEraseTM SmallUniform
open BinaryQFT (diag)
variable {α : Type} [Data α] {m j q : α → ℕ}

theorem rad_bound (p i : ℕ) : |rad p i| ≤ 4 := by
  rw [rad]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact (err_one _).trans (by norm_num)
  · norm_num

theorem clipped (hm : Fast m) (hq : Small q) :
    Small (fun a => if m a ≤ q a then m a else 0) := by
  obtain ⟨P,hP⟩ := hq.bound
  have h := A2TM.choose (nat_le.comp (hm.pair hq.binary)) hm (fast_const 0)
  apply EffectiveLibraryArithmetic.decode (n:=fun a => if m a ≤ q a then m a else 0)
    (fast_unsigned.comp h) P
  intro a
  split
  · exact le_trans (by assumption) (hP a)
  · exact Nat.zero_le _

theorem printable_rad (hm : Fast m) (hj : Fast j) :
    Printable (fun a => rad (m a) (j a)) := by
  intro q hq
  have hd := nat_sub.comp (hm.pair hj)
  have ht := Exact.branch (nat_le.comp (hd.pair hq.binary))
    (Exact.two.pow (clipped hd hq)).inv Exact.zero
  have hv := Exact.branch (nat_lt.comp (hm.pair hj)) Exact.two.neg ht
  refine ⟨_,hv,fun a => ?_⟩
  change |(if m a < j a then -2 else
    if m a-j a ≤ q a then ((2:ℝ)^(if m a-j a ≤ q a then m a-j a else 0))⁻¹ else 0)
      - rad (m a) (j a)| ≤ _
  by_cases ha : m a < j a
  · simp [rad,not_le.mpr ha,ha,err]
  by_cases hb : m a-j a ≤ q a
  · simp [rad,not_lt.mp ha,ha,hb,err]
  rw [rad,if_pos (not_lt.mp ha),if_neg ha,if_neg hb,zero_sub,abs_neg,abs_of_nonneg (by positivity),err]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^q a)
    (pow_le_pow_right₀ (by norm_num) (by omega : q a ≤ m a-j a))

theorem entries (hm : Fast m) (hj : Fast j) (hq : Small q) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ a, Accurate (diag (angle (m a) (j a))) (A a) (q a) := by
  apply matrix_printer _ hq
  intro x y
  have he (a : α) : entry 2 (diag (angle (m a) (j a))) x y =
      Complex.exp ((angle (m a) (j a) x : ℂ) * Complex.I) *
        (EuclideanSpace.single y 1 : Space 2) x := rfl
  by_cases h : x = y
  · subst y
    have hv : Printable (fun a => angle (m a) (j a) x) := by
      cases hx : (x 0 && x 1)
      · simp only [angle,hx,Bool.false_eq_true,if_false]
        exact @printable_exact α _ _ Exact.zero
      · simp only [angle,hx,if_true]
        exact printable_rad hm hj
    have hb (a : α) : |angle (m a) (j a) x| ≤ 4 := by
      unfold angle
      split
      · exact rad_bound _ _
      · norm_num
    simp only [he,PiLp.single_apply,if_true,mul_one,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨hv.cosine hb,hv.sine hb⟩
  · simp only [he,PiLp.single_apply,if_neg h,mul_zero,Complex.zero_re,Complex.zero_im]
    exact ⟨@printable_exact α _ _ Exact.zero,@printable_exact α _ _ Exact.zero⟩

theorem tapeSize (hm : Fast m) : Fast (fun a => 2*m a + 4) :=
  nplus (nprod (fast_const 2) hm) (fast_const 4)

theorem digit_addr (hm : Fast m) (hi : Fast j) :
    Fast (fun a => (addr (m a) (j a)).val) := by
  have h := A2TM.choose (nat_le.comp (hi.pair hm)) hi
    (nplus (nprod (fast_const 2) hm) (fast_const 3))
  convert h using 1
  funext a
  by_cases h : j a ≤ m a <;> simp [addr,h]

theorem mask_addr (hm : Fast m) (hi : Fast j) :
    Fast (fun a => (mask (m a) (j a)).val) := by
  have h := A2TM.choose (nat_le.comp (hi.pair hm)) hi (fast_const 0)
  convert h using 1
  funext a
  by_cases h : j a ≤ m a <;> simp [mask,h]

theorem digit_print {P M J I : ℕ → ℕ} (hp : Fast P) (hm : Fast M) (hj : Fast J) (hi : Fast I) :
    Uniform parameters (fun z => size (P z) (M z)) (fun z => digit (P z) (M z) (J z) (I z)) := by
  let C := fun z => digit (P z) (M z) (J z) (I z)
  let encode := fun z : ℕ × ℕ => (z.1,SmallEraseTM.input z)
  have h := fast_id (α:=ℕ × Ix × Ix)
  obtain ⟨A,hA,eA⟩ := entries (hp.comp h.fst) (hi.comp h.fst) (Small.of_fast h.snd.snd)
  have h₂ := nplus (tapeSize hp) (mask_addr hm hj)
  have ht := fast_recordTwo ((digit_addr hp hi).comp h.fst) (h₂.comp h.fst) hA
  have hh := fast_unsigned.comp ((nplus (tapeSize hp) (nplus hm (fast_const 1))).comp h.fst)
  apply (uniform_iff parameters C).mpr
  refine ⟨_,(cat hh ht).apply (u:=encode)
    (EffectiveLibraryInteger.tuple (binary_k C) (parse C)),?_⟩
  intro z
  let a := NandCompiler.left (2*P z.1+4) (M z.1+1) (addr (P z.1) (I z.1))
  let b := NandCompiler.right (2*P z.1+4) (M z.1+1) (mask (M z.1) (J z.1))
  have hab : a ≠ b := NandCompiler.separate _ _ _ _
  refine ⟨[recordTwo a.val b.val (A (encode z))],.cons
    (describe_two a b hab _ _ (eA (encode z))) .nil,?_⟩
  rw [List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

theorem row_print {P M J : ℕ → ℕ} (hp : Fast P) (hm : Fast M) (hj : Fast J) :
    Uniform parameters (fun z => size (P z) (M z)) (fun z => phaseRow (P z) (M z) (J z)) := by
  apply uniform_range (fun z => digit (P z) (M z) (J z))
    (nplus (tapeSize hp) (nplus hm (fast_const 1))) (nplus hp (fast_const 2))
  · exact fun z => (length_row _ _ _).ge
  · exact digit_print (hp.comp TMPair.unpair.fst) (hm.comp TMPair.unpair.fst)
      (hj.comp TMPair.unpair.fst) TMPair.unpair.snd

theorem uniform {P M : ℕ → ℕ} (hp : Fast P) (hm : Fast M) :
    Uniform parameters (fun z => size (P z) (M z)) (fun z => gates (P z) (M z)) := by
  apply uniform_range (fun z => phaseRow (P z) (M z))
    (nplus (tapeSize hp) (nplus hm (fast_const 1))) (nplus hm (fast_const 1))
  · intro z
    change M z + 1 ≤ (gates (P z) (M z)).length
    rw [length]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · exact row_print (hp.comp TMPair.unpair.fst) (hm.comp TMPair.unpair.fst) TMPair.unpair.snd

end FourierSchur.ExteriorPowerWire.Clock

end
end

-- Small Uniform Chronology Axial
section

/-! # The axial probability from two squarings and the integer root circuit -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

def axialFee (L : ℕ) :=
  mulFee (YoungRotation.work L)+(mulFee (YoungRotation.work L)+rootFee (YoungRotation.work L) (frac L+1))
def axialPort (n z L : ℕ) :=
  rootWord (n+mulFee (YoungRotation.work L)+mulFee (YoungRotation.work L)) z (YoungRotation.work L) (frac L+1)
def axialRows (n z w L : ℕ) (X : ℕ → ℕ) :=
  let u := YoungRotation.work L
  let i := n+mulFee u
  let a := zeroHigh z w X
  concatAt (mulFee u) (mulRows n z u a a)
    (concatAt (mulFee u) (mulRows i z u (mulWord n u) (mulWord n u))
      (rootRows (i+mulFee u) z u (frac L+1) (powerWord z (2*frac L)) (mulWord i u)))

theorem axial_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (L : ℕ) :
    Live n (axialFee L) (axialRows n z w L X) := by
  have hu : 0 < YoungRotation.work L := by unfold YoungRotation.work;omega
  have hi := Nat.le_add_right n (mulFee (YoungRotation.work L))
  have hj := hi.trans (Nat.le_add_right _ (mulFee (YoungRotation.work L)))
  have ha := zeroHigh_safe (show z<n by omega) hx (YoungRotation.work L)
  apply concat_safe (mul_safe (by omega) ha ha)
  apply concat_safe (mul_safe (by omega) (mul_before _ _) (mul_before _ _))
  exact root_safe hu (hz.trans hj) (power_safe (hz.trans hj) _ _) (mul_before _ _) _

theorem axial_before (hz : z < n) (L : ℕ) :
    Accepts (n+axialFee L) (frac L+1) (axialPort n z L) := by
  rw [axialFee,← Nat.add_assoc,← Nat.add_assoc]
  exact root_before (hz.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) _ _

theorem axial_run (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (axialFee L) (axialRows n z w L X) v) :
    Stores v (axialPort n z L) (probability L x) := by
  have hp : 0 < YoungRotation.work L := by unfold YoungRotation.work; omega
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  have ha := zeroHigh_stores hz hx (YoungRotation.work L)
  have hs := mul_run hz ha ha hf
  have hd := mul_run hz hs hs hu
  have he : x.setWidth (YoungRotation.work L) = BitVec.ofInt (YoungRotation.work L) x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.ofInt_natCast,BitVec.toNat_ofNat]
  have hh (a : ℤ) : a*a*(a*a)=a^4 := by ring
  simp only [he,← BitVec.ofInt_mul,hh] at hd
  have hu' : BitVec.ofInt (YoungRotation.work L) ((2:ℤ)^(2*frac L)) = BitVec.ofNat (YoungRotation.work L) (2^(2*frac L)) := by
    rw [← BitVec.ofInt_natCast]
    push_cast
    rfl
  rw [probability,YoungRotation.data,hu']
  exact root_run hp hz (power_stores hz (2*frac L) (YoungRotation.work L)) hd ht

theorem axial_bound (L : ℕ) : axialFee L ≤ 2*wordCost L := by
  have hm := mulFee_bound (YoungRotation.work L)
  have hr := root_bound (YoungRotation.work L) (frac L+1)
  simp only [axialFee,wordCost,show frac L+1=12*L+2 from rfl] at *
  omega

end FourierSchur.SmallUniform

end
end

-- Exterior Power Wire Print
section

/-! The paired binary parameters are the retained precision p and one less
than the physical mask capacity. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Clock
open Model Model.Generation SmallEraseTM

theorem binary : Uniform parameters (fun z => size z.unpair.1 z.unpair.2)
    (fun z => gates z.unpair.1 z.unpair.2) :=
  uniform TMPair.unpair.fst TMPair.unpair.snd

theorem inverse : Uniform parameters (fun z => size z.unpair.1 z.unpair.2)
    (fun z => dagger (gates z.unpair.1 z.unpair.2)) :=
  TMAdjoint.uniform_dagger binary

end FourierSchur.ExteriorPowerWire.Clock

end
end

-- Small Uniform Chronology Mask
section

/-! # Masking the Young probability at the exact upper endpoint -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

def maskedFee (L : ℕ) := axialFee L+4*(frac L+1)
def maskedPort (n L : ℕ) := moved (n+axialFee L)
def maskedRows (n z w c L : ℕ) (X : ℕ → ℕ) :=
  concatAt (axialFee L) (axialRows n z w L X)
    (moveRows (n+axialFee L) c (axialPort n z L) (powerWord z (frac L)))
def maskedWord (L : ℕ) (b : Bool) (x : BitVec w) : COneRotation.Word L :=
  if b then probability L x else BitVec.ofNat _ (2^frac L)

theorem masked_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hc : c<n) (L : ℕ) :
    Live n (maskedFee L) (maskedRows n z w c L X) :=
  concat_safe (axial_safe hz hx L)
    (move_safe (axial_before (by omega) L) (power_safe (hz.trans (Nat.le_add_right _ _)) _ _)
      (hc.trans_le (Nat.le_add_right _ _)))

theorem masked_before (n L : ℕ) :
    Accepts (n+maskedFee L) (frac L+1) (maskedPort n L) := by
  rw [maskedFee,← Nat.add_assoc]
  exact moved_before _ _

theorem masked_run (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (maskedFee L) (maskedRows n z w c L X) v) :
    Stores v (maskedPort n L) (maskedWord L (v c) x) := by
  obtain ⟨hf,hg⟩ := concat_run h
  exact move_stores hg (axial_run hz hx hf) (power_stores hz (frac L) (frac L+1))

theorem masked_idle (L : ℕ) (x : BitVec w) : val (angleEval (maskedWord L false x)) = 0 := by
  apply (angleEval_error _).2
  change 2^frac L ≤ (BitVec.ofNat (frac L+1) (2^frac L)).toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))]

theorem masked_bound (L : ℕ) : maskedFee L ≤ 3*wordCost L := by
  have he : 4*(frac L+1) ≤ wordCost L := by
    simp only [wordCost,YoungRotation.work]
    omega
  unfold maskedFee
  have := axial_bound L
  omega

theorem masked_space (L : ℕ) :
    COneRotation.digits L+2+polarFee (maskedFee L) L < YoungRotation.cost L := by
  refine (polar_space _ _).trans_le ?_
  have := masked_bound L
  simp only [YoungRotation.cost]
  omega

theorem masked_length (L : ℕ) :
    1+(24*maskedFee L+(bitsOut L+1)*(384*angleFee L+3)) ≤ YoungRotation.cost L := by
  have ht := masked_bound L
  have he : 384*wordCost L ≤ (bitsOut L+1)*(384*wordCost L) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [YoungRotation.cost,Nat.mul_add] at *
  omega

end FourierSchur.SmallUniform

end
end
