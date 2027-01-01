import Reference.Gaussian.CutoffCircuit
import Reference.Interactions.LinkPlan
import Reference.Uniformity.Program
import Reference.AlphabetCircuits.HotControl
import Reference.Interactions.LedgerChosen
import Reference.Uniformity.LetterEncoding
import Reference.MainResults.TransformDefinitions
import Reference.Arithmetic.ModularOperations
import Reference.Encodings.RectCreateRoute

-- Discrete Gaussian Print Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem answer_before (w c p : ℕ) : answer w c p < inputSize w p + count w c p := by sorry

theorem rows_safe {w : ℕ} (hw : 0 < w) (c b p : ℕ) :
    Live (inputSize w p) (count w c p) (rows w c b p) := by sorry

variable {w c b p : ℕ} {v : ℕ → Bool}
theorem rows_read (hw : 0 < w) (z : Bits (w+(p+1)))
    (hv : ∀ i : Fin (w+(p+1)), v i.val = z i)
    (hr : Runs (inputSize w p) (count w c p) (rows w c b p) v) :
    v (answer w c p) =
      decide (BinaryQFT.number (z ∘ right w (p+1)) <
        threshold c b p (bitvec w (z ∘ left w (p+1)))) := by sorry

theorem rows_match (q : ℕ) (z : Bits (inputSize (2*(q+4)) (digits (q+4))))
    (hv : ∀ i : Fin (inputSize (2*(q+4)) (digits (q+4))), v i.val = z i)
    (hr : Runs (inputSize (2*(q+4)) (digits (q+4)))
      (count (2*(q+4)) (q+4) (digits (q+4)))
      (rows (2*(q+4)) (q+4) (extra (q+4)) (digits (q+4))) v) :
    v (answer (2*(q+4)) (q+4) (digits (q+4))) = predicate (q+4) z := by sorry

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Arc TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Small (fun a => arcScale (e a) (p₀ a)) := by sorry

theorem arcWidth_small (he : Small e) (hp : Small p₀) :
    Small (fun a => arcWidth (e a) (p₀ a)) := by sorry

theorem arcFee_fast (he : Small e) (hp : Small p₀) :
    Fast (fun a => arcFee (e a) (p₀ a)) := by sorry

theorem arcWord_fast (hl : Fast l) (hf : Fast f) (he : Small e) (hp : Small p₀) :
    TableBits (fun a => arcWord (l a) (f a) (e a) (p₀ a)) := by sorry

theorem arcRows_fast (hl : Fast l) (hf : Fast f) (he : Small e) (hp : Small p₀) (hs : TableBits S) :
    TableRows (fun a => arcRows (l a) (f a) (e a) (p₀ a) (S a)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => inputSize (w i) (p i)) := by sorry

theorem count_fast (hw : Small w) (hc : Small c) (hp : Small p) :
    Fast (fun i => count (w i) (c i) (p i)) := by sorry

theorem answer_fast (hw : Small w) (hc : Small c) (hp : Small p) :
    Fast (fun i => answer (w i) (c i) (p i)) := by sorry

theorem rows_fast (hw : Small w) (hc : Small c) (hb : Small b) (hp : Small p) :
    TableRows (fun i => rows (w i) (c i) (b i) (p i)) := by sorry

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Radical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Stores v (powerWord z a) (BitVec.ofInt w (2^a)) := by sorry

theorem rad_before (hz : z < n) (w d p : ℕ) :
    Accepts (n+radFee w d p) (w+p+1) (radWord n z w d p) := by sorry

theorem rad_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (d p : ℕ) :
    Live n (radFee w d p) (radRows n z w d p X) := by sorry

theorem rad_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (radFee w d p) (radRows n z w d p X) v) :
    Stores v (radWord n z w d p) (sqrtWord d p x) := by sorry

theorem rad_bound (w d p : ℕ) : radFee w d p ≤ 2*sqrtCharge w d p := by sorry

theorem radWidth_fast (he : Fast e) (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => radWidth (e a) (g a) (p₀ a)) := by sorry

theorem radFee_fast (he : Fast e) (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => radFee (e a) (g a) (p₀ a)) := by sorry

theorem radWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hp : Fast p₀) :
    TableBits (fun a => radWord (l a) (f a) (e a) (g a) (p₀ a)) := by sorry

theorem radRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hp : Fast p₀)
    (hs : TableBits S) :
    TableRows (fun a => radRows (l a) (f a) (e a) (g a) (p₀ a) (S a)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Oracle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem alloc (q : ℕ) : q ≤ steps q ∧ steps q < memory q := by sorry

theorem room (q : ℕ) : steps q < memory q := by sorry

theorem valid (q : ℕ) : Live (inputs q) (steps q) (source q) := by sorry

theorem result_pos (q : ℕ) : flag q < inputs q + steps q := by sorry

def circuit : Tests := fun q => emit (room q) (valid q) (result_pos q)

theorem length (q : ℕ) : q ≤ (circuit q).length ∧ (circuit q).length ≤ DiscreteGaussianOracle.price (q+4) := by sorry

theorem clean_test (q : ℕ) :
    DiscreteGaussianOracle.CleanTest (predicate (q+4)) (circuit q) := by sorry

theorem correct : Good circuit := by sorry

theorem digits_small {c : ℕ → ℕ} (h : Small c) : Small (fun z => digits (c z)) := by sorry

theorem indexed {f : ℕ → ℕ} (h : Small f) :
    Uniform parameters (fun z => orbits (f z)) (fun z => circuit (f z)) := by sorry

theorem printed : Uniform parameters orbits circuit := by sorry

theorem good_uniform : ∃ D : Tests, Good D ∧ Uniform parameters orbits D := by sorry

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Rad Part
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+partFee d p) (pairWidth d p) (radPartWord n d p) := by sorry

theorem part_safe (hz : z+2 ≤ n) (hx : Accepts n (d+2) X) (hy : Accepts n (d+2) Y)
    (ha : Accepts n (rootWidth d p+1) A) :
    Live n (partFee d p) (partRows n z d p X Y A) := by sorry

theorem part_run {s t : BitVec (d+2)} {a : BitVec (rootWidth d p+1)}
    (hz : FixedPair v z) (hs : Stores v X s) (ht : Stores v Y t) (ha : Stores v A a)
    (h : Runs n (partFee d p) (partRows n z d p X Y A) v) :
    Stores v (radPartWord n d p)
      (ElementaryArithmetic.plus (a,(sqrtWord d p (ElementaryArithmetic.minus (s,t))).setWidth
        (rootWidth d p+1))) := by sorry

theorem part_bound (d p : ℕ) : partFee d p ≤ 2*COneRotation.partFee d p := by sorry

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Goal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem signed_one (p : ℕ) : DiscreteGaussianError.signedState p = oneLine p := by sorry

def prepare (c : ℕ) : Circuit (2*c + aux c) := family circuit c

theorem generated :
    Model.Generation.Uniform parameters (fun c => 2*c+aux c) prepare ∧
    Model.Generation.Uniform parameters (fun c => 2*c+aux c) (fun c => dagger (prepare c)) := by sorry

theorem small (c : ℕ) (hc : c < 4) : prepare c = [] := by sorry

open DiscreteGaussianMain (prepareSigned amplify raw)
open SmallUniform (widen_length)

/-- The marker survives in the emitted list even for a trivial predicate. -/
theorem marker_present {n t a : ℕ} (C : Circuit n) (D : Circuit (n+t+(1+a))) (p : ℕ) :
    2*D.length+1 ≤ (prepareSigned C D p).length := by sorry

/-- In the nonempty branch every axis pays for at least one output gate. -/
theorem length_pos {c : ℕ} (hc : 4 ≤ c) : 0 < (prepare c).length := by sorry

theorem empty_iff (c : ℕ) : prepare c = [] ↔ c < 4 := by sorry

theorem prepare_both (c : ℕ) (hc : 2 ≤ c) :
    aux c + (prepare c).length ≤ total c ∧
    ‖run (prepare c) (ket (zeros (2*c + aux c))) -
      Model.clean (2*c) (aux c) (oneLine (2*c))‖ ≤ 5 * spacing (2^(2*c)) ∧
    ‖run (dagger (prepare c)) (Model.clean (2*c) (aux c) (oneLine (2*c))) -
      ket (zeros (2*c + aux c))‖ ≤ 5 * spacing (2^(2*c)) := by sorry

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
        Model.clean (2*c) (scratch c) (oneLine (2*c))‖ ≤ 5 * spacing (2^(2*c)) := by sorry

end FourierSchur.DiscreteGaussianSpec

end
end

-- Small Uniform Chronology Part TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun a => rootWidth (g a) (p₀ a)) := by sorry

theorem pairWidth_fast (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => pairWidth (g a) (p₀ a)) := by sorry

theorem partFee_fast (hg : Fast g) (hp : Fast p₀) :
    Fast (fun a => partFee (g a) (p₀ a)) := by sorry

theorem radPartWord_fast (hl : Fast l) (hg : Fast g) (hp : Fast p₀) :
    TableBits (fun a => radPartWord (l a) (g a) (p₀ a)) := by sorry

theorem partRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hp : Fast p₀)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun a => partRows (l a) (f a) (g a) (p₀ a) (S a) (T a) (U a)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Half Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+slopeFee d p) (ratioWidth d p) (slopeWord n z d p) := by sorry

theorem slope_safe (hz : z+2 ≤ n) (hx : Accepts n (d+1) X) (p : ℕ) :
    Live n (slopeFee d p) (slopeRows n z d p X) := by sorry

theorem slope_run {s : BitVec (d+1)} (hz : FixedPair v z) (hx : Stores v X s)
    (h : Runs n (slopeFee d p) (slopeRows n z d p X) v) :
    Stores v (slopeWord n z d p) (COneRotation.ratio p s) := by sorry

theorem slope_bound (d p : ℕ) : slopeFee d p ≤ 2*COneRotation.ratioFee d p := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Half Ratio TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun a => slopeFee (g a) (p₀ a)) := by sorry

theorem slopeWord_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hp : Fast p₀) :
    TableBits (fun a => slopeWord (l a) (f a) (g a) (p₀ a)) := by sorry

theorem slopeRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hp : Fast p₀) (hs : TableBits S) :
    TableRows (fun a => slopeRows (l a) (f a) (g a) (p₀ a) (S a)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Angle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (2^frac L ≤ x.toNat → val (angleEval x) = 0) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Angle Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem angle_before (n L : ℕ) : Accepts (n+angleCost L) (bitsOut L) (angleWord n L) := by sorry

theorem angleWidth_pos (L : ℕ) : 0 < angleWidth L := by sorry

theorem angle_safe (hz : z+2 ≤ n) (hx : Accepts n (frac L+1) X) :
    Live n (angleCost L) (angleRows n z L X) := by sorry

theorem angle_run (hz : FixedPair v z) (hx : Stores v X u₀)
    (h : Runs n (angleCost L) (angleRows n z L X) v) :
    Stores v (angleWord n L) (angleEval u₀) := by sorry

theorem angle_bound (L : ℕ) : angleCost L ≤ 2*angleFee L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Angle TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem frac_small (h : Small L₀) : Small (fun a => frac (L₀ a)) := by sorry

theorem prec_small (h : Small L₀) : Small (fun a => prec (L₀ a)) := by sorry

theorem angleDigits_small (h : Small L₀) : Small (fun a => COneRotation.digits (L₀ a)) := by sorry

theorem bitsOut_small (h : Small L₀) : Small (fun a => bitsOut (L₀ a)) := by sorry

theorem ratioWidth_small (hg : Small g) (hp : Small p₀) :
    Small (fun a => ratioWidth (g a) (p₀ a)) := by sorry

theorem angleWidth_small (h : Small L₀) : Small (fun a => angleWidth (L₀ a)) := by sorry

theorem angleCost_fast (h : Small L₀) : Fast (fun a => angleCost (L₀ a)) := by sorry

theorem angleWord_fast (hl : Fast l) (h : Small L₀) :
    TableBits (fun a => angleWord (l a) (L₀ a)) := by sorry

theorem angleRows_fast (hl : Fast l) (hf : Fast f) (h : Small L₀) (hs : TableBits S) :
    TableRows (fun a => angleRows (l a) (f a) (L₀ a) (S a)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ k : Fin (n-1), bitLayout i (.inr k) = j := by sorry

def controlDigit (i j : Fin n) (hij : i ≠ j) : Fin (n-1) :=
  (digit_exists i j hij).choose

def turning (i j : Fin n) (hij : i ≠ j) (a : ℝ) : Circuit n :=
  digitGate (bitLayout i) (controlDigit i j hij) (rotate a)

theorem turning_run (i j : Fin n) (hij : i ≠ j) (φ : ℝ) (p : Bool → Bits n)
    (h : ∀ b, p b i = b) (hp : ∀ b t, t ≠ i → p b t = p false t) (θ : ℝ) :
    run (turning i j hij φ) (line p θ) = line p (θ + if p false j then φ else 0) := by sorry

def turnMatrix (a : ℝ) : UnitaryOn 2 :=
  multiplex (flat 1 1) (fun t => if t 0 then rotate a else LinearIsometryEquiv.refl ℂ (Space 1))

def turnGate (i j : Fin n) (hij : i ≠ j) (a : ℝ) : Gate n :=
  ⟨2, Or.inr rfl, _, promote (bitLayout i) (bitLayout (controlDigit i j hij)), turnMatrix a⟩

theorem describe_turn (i j : Fin n) (hij : i ≠ j) (a : ℝ) (r : ℕ)
    (A : Numerators 2) (h : Accurate (turnMatrix a) A r) :
    Describes r (turnGate i j hij a) (recordTwo i.val j.val A) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Turn Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    if t = s then (if t 0 then entry 1 (rotate a) x y else if x = y then 1 else 0) else 0 := by sorry

theorem rotation_printer (hφ : Printable φ) (hb : ∀ q, |φ q| ≤ 4) (x y : Bits 1) :
    Printable (fun q => (entry 1 (rotate (φ q)) x y).re) ∧
    Printable (fun q => (entry 1 (rotate (φ q)) x y).im) := by sorry

theorem turn_printer (hφ : Printable φ) (hb : ∀ q, |φ q| ≤ 4) (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ q, Accurate (turnMatrix (φ q)) (A q) (p q) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Turn TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters W (fun q => turning (i q) (j q) (hij q) (φ q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    |val (angleEval x)| < 2 := by sorry

theorem compact_exact (x : W p) (h : |val x| < 2) :
    (x.setWidth (p+2)).toInt = x.toInt := by sorry

def spinWeight (p i : ℕ) : ℝ := 2*(2:ℝ)^(min i p) / 2^p

theorem spinWeight_bound (p i : ℕ) : |spinWeight p i| ≤ 4 := by sorry

theorem short_angle (y : BitVec (p+2)) :
    (∑ i ∈ Finset.range (p+1), if y.getLsbD i then spinWeight p i else 0)
      + (if y.getLsbD (p+1) then (-4:ℝ) else 0) =
    2*((y.toInt:ℝ)/2^p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    spinTarget n u ≠ spinControl n h i := by sorry

def spinStep (n : ℕ) (h : p+2 ≤ u) (i : ℕ) :=
  turning _ _ (spinApart n h i) (spinWeight p i)

def spinRows (n : ℕ) (h : p+2 ≤ u) :=
  rowRange (spinStep n h) (p+1) ++ turning _ _ (spinApart n h (p+1)) (-4)

theorem spinRows_length (n : ℕ) (h : p+2 ≤ u) :
    (spinRows n h).length = p+2 := by sorry

theorem spinRows_run (h : p+2 ≤ u) (v : Bool → Bits (n+1+u)) (y : BitVec (p+2))
    (h₁ : ∀ b, v b (spinTarget n u) = b)
    (h₂ : ∀ b i, i ≠ spinTarget n u → v b i = v false i)
    (hv : AtBits (observe (v false)) (n+1) (code y)) (θ : ℝ) :
    run (spinRows n h) (line v θ) = line v (θ + 2*((y.toInt:ℝ)/2^p)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun q => spinStep (n₀ q) (h q) (j q)) := by sorry

theorem spinRows_print (hn : Fast n₀) (hp : Small p₀) (hu : Fast u₀)
    (h : ∀ q, p₀ q+2 ≤ u₀ q) :
    Uniform parameters (fun q => n₀ q+1+u₀ q)
      (fun q => spinRows (n₀ q) (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (spinning h C) (line (plain u x) θ) = line (plain u x) (θ + 2*((y.toInt:ℝ)/2^p)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Windows (n+1+u) 0 n (n+1) (p+2) (n+1+(p+2)) t := by sorry

theorem spinRoom (h : p+2+t < u) : p+2 ≤ u := by sorry

def spinBank (h : p+2+t < u) (hr : Live n t R) (ho : Accepts (n+t) (p+2) O) :=
  spinning (spinRoom h) (windowEmit (spinWindow n h) hr ho)

theorem spinBank_length (h : p+2+t < u) (hr : Live n t R) (ho : Accepts (n+t) (p+2) O) :
    p+2 ≤ (spinBank h hr ho).length ∧ (spinBank h hr ho).length ≤ 24*t + 3*(p+2) := by sorry

theorem spinBank_run (h : p+2+t < u) (hr : Live n t R) (ho : Accepts (n+t) (p+2) O)
    {x : BitVec n} {y : W p} (hb : |val y| < 2)
    (he : ∀ v, AtBits v 0 (code x) → Runs n t R v → Stores v O y) (θ : ℝ) :
    run (spinBank h hr ho) (line (plain u x) θ) = line (plain u x) (θ + 2*val y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Spin Bank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun q => n₀ q+1+u₀ q) (fun q => spinBank (h q) (hs q) (ha q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Polar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (polarFee t L) (polarRows n t L R O) := by sorry

theorem polar_before (n t L : ℕ) :
    Accepts (n+polarFee t L) (COneRotation.digits L+2) (angleWord (n+2+t) L) := by sorry

def polar (h : COneRotation.digits L+2+polarFee t L < u)
    (hr : Live (n+2) t R) (ho : Accepts (n+2+t) (frac L+1) O) :=
  spinBank h (polar_safe hr ho) (polar_before n t L)

theorem polar_run (h : COneRotation.digits L+2+polarFee t L < u)
    (hr : Live (n+2) t R) (ho : Accepts (n+2+t) (frac L+1) O)
    {x : BitVec n} {y : COneRotation.Word L}
    (he : ∀ v, AtBits v 0 (code x) → FixedPair v n → Runs (n+2) t R v → Stores v O y)
    (θ : ℝ) :
    run (polar h hr ho) (line (plain u x) θ) = line (plain u x) (θ + 2*val (angleEval y)) := by sorry

def polarCoeff (y : COneRotation.Word L) := amplitude (val (angleEval y))
theorem polar_unit (y : COneRotation.Word L) : (∑ b, ‖polarCoeff y b‖^2) = 1 := by sorry

theorem polar_error (y : COneRotation.Word L) :
    (∑ b, ‖polarCoeff y b - ideal y b‖^2) ≤ ((2:ℝ)^L)⁻¹^12 := by sorry

theorem polar_top (y : COneRotation.Word L) (h : 2^(12*L+1) ≤ y.toNat) :
    polarCoeff y false = 1 ∧ polarCoeff y true = 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Polar TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun q => n₀ q+1+u₀ q) (fun q => polar (h q) (hs q) (ha q)) := by sorry

theorem polar_space (t L : ℕ) :
    COneRotation.digits L+2+polarFee t L < t+(16*angleFee L+1) := by sorry

theorem polar_length (h : COneRotation.digits L+2+polarFee t L < u)
    (hr : Live (n+2) t R) (ho : Accepts (n+2+t) (frac L+1) O) :
    L+1 ≤ (polar h hr ho).length ∧
    (polar h hr ho).length ≤ 24*t+(bitsOut L+1)*(384*angleFee L+3) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    v (exactAddr n w) = (v c && decide (x = y)) := by sorry

def prefixFlag (z i j : ℕ) (b : Bool) := bitAddr z (if b then !j.testBit i else true)
def prefixRows (n z a i j : ℕ) (b : Bool) :=
  exactRows n i (fun l => a+l) (fixedWord z j) (prefixFlag z i j b)

theorem prefix_safe (hz : z+2 ≤ n) (ha : a+w ≤ n) (j : ℕ) (b : Bool) :
    Live n (exactCost w) (prefixRows n z a w j b) := by sorry

theorem prefix_run (i : Fin (digits N)) (j : Fin N) (x : Bits i.val) (b : Bool)
    (hz : FixedPair v z) (hx : AtBits v a x)
    (h : Runs n (exactCost i.val) (prefixRows n z a i.val j.val b) v) :
    v (exactAddr n i.val) = decide (test (extend x) i b (code j)) := by sorry

theorem prefixRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hi : Fast i)
    (hj : Fast j) (b : Bool) :
    TableRows (fun q => prefixRows (l q) (e q) (f q) (i q) (j q) b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Piece
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem picked_before (n L i : ℕ) : Accepts (n+pieceWork L i) (wide L) (picked n i) := by sorry

theorem scorePiece_safe (hz : z+2 ≤ n) (ha : prefixInput N L w ≤ n) (j : Fin N) (b : Bool) :
    Live n (pieceWork L w) (scorePiece n z N L w j.val b) := by sorry

def pickedNat (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) (b : Bool) (j : Fin N) :=
  if test (extend x) i b (code j) then (s j).toNat else 0

theorem scorePiece_run (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val)
    (b : Bool) (j : Fin N) (hz : FixedPair v z)
    (hs : AtBits v 0 (code (Packed.mk s))) (hx : AtBits v (tableWidth N L) x)
    (h : Runs n (pieceWork L i.val) (scorePiece n z N L i.val j.val b) v) :
    Stores v (picked n i.val) (BitVec.ofNat (wide L) (pickedNat s i x b j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Amount
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    amountBase n L i (j+1) = amountBase n L i j+pieceWork L i+sumFee (wide L) := by sorry

theorem amountPort_next (n z L i j : ℕ) :
    amountPort n z L i (j+1) = sumWord (amountBase n L i j+pieceWork L i) := by sorry

theorem amount_before (hz : z < n) (L i j : ℕ) :
    Accepts (amountBase n L i j) (wide L) (amountPort n z L i j) := by sorry

theorem amount_safe (hz : z+2 ≤ n) (ha : prefixInput N L w ≤ n) (b : Bool) :
    Live n (amountWork N L w) (amountRows n z N L w b) := by sorry

theorem amount_run (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val)
    (b : Bool) (hz : FixedPair v z)
    (hs : AtBits v 0 (code (Packed.mk s))) (hx : AtBits v (tableWidth N L) x)
    (h : Runs n (amountWork N L i.val) (amountRows n z N L i.val b) v) :
    Stores v (amountPort n z L i.val N) (SmallPrepare.word s (extend x) i b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Amount TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => tableWidth (N₀ q) (L₀ q)) := by sorry

theorem prefixInput_fast (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => prefixInput (N₀ q) (L₀ q) (i q)) := by sorry

theorem wideAmount_fast (hL : Fast L₀) : Fast (fun q => wide (L₀ q)) := by sorry

theorem scorePiece_fast (hl : Fast l) (he : Fast e) (hN : Fast N₀) (hL : Fast L₀)
    (hi : Fast i) (hj : Fast j) (b : Bool) :
    TableRows (fun q => scorePiece (l q) (e q) (N₀ q) (L₀ q) (i q) (j q) b) := by sorry

theorem pieceWork_fast (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => pieceWork (L₀ q) (i q)) := by sorry

theorem amountTile_fast (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => amountTile (L₀ q) (i q)) := by sorry

theorem amountWork_fast (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => amountWork (N₀ q) (L₀ q) (i q)) := by sorry

theorem amountBase_fast (hl : Fast l) (hL : Fast L₀) (hi : Fast i) (hj : Fast j) :
    Fast (fun q => amountBase (l q) (L₀ q) (i q) (j q)) := by sorry

theorem amountPort_fast (hl : Fast l) (he : Fast e) (hL : Fast L₀) (hi : Fast i) (hj : Fast j) :
    TableBits (fun q => amountPort (l q) (e q) (L₀ q) (i q) (j q)) := by sorry

theorem amountRows_fast (hl : Fast l) (he : Fast e) (hN : Fast N₀) (hL : Fast L₀)
    (hi : Fast i) (b : Bool) :
    TableRows (fun q => amountRows (l q) (e q) (N₀ q) (L₀ q) (i q) b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Saturate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+saturateWork w p) (p+1) (saturatePort n w p) := by sorry

theorem saturate_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (p : ℕ) : Live n (saturateWork w p) (saturateRows n z w p X Y) := by sorry

theorem saturate_run {x y : BitVec w} (hw : 0 < w) (hz : FixedPair v z)
    (hx : Stores v X x) (hy : Stores v Y y) (hs : 0 ≤ x.toInt * y.toInt)
    (h : Runs n (saturateWork w p) (saturateRows n z w p X Y) v) :
    Stores v (saturatePort n w p) (clip w p (division p (x,y))) := by sorry

theorem saturate_bound (w p : ℕ) : saturateWork w p ≤
    2*ElementaryRatio.divCharge w p + CTwoRound.clipCost w p := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Score
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem readPort_before (n N L i : ℕ) : Accepts (n+readWork N L i) (frac L+1) (readPort n N L i) := by sorry

theorem readScore_safe (hz : z+2 ≤ n) (ha : prefixInput N L w ≤ n) :
    Live n (readWork N L w) (readRows n z N L w) := by sorry

theorem readScore_run (hN : N ≤ 2^L) (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val)
    (hz : FixedPair v z) (hs : AtBits v 0 (code (Packed.mk s))) (hx : AtBits v (tableWidth N L) x)
    (h : Runs n (readWork N L i.val) (readRows n z N L i.val) v) :
    Stores v (readPort n N L i.val) (reading s (extend x) i) := by sorry

theorem amount_bound_fee (N L : ℕ) (i : Fin (digits N)) :
    amountWork N L i.val ≤ 8*SmallPrepare.wordPrice N L := by sorry

theorem readWork_bound (N L : ℕ) (i : Fin (digits N)) :
    readWork N L i.val ≤ 8*SmallPrepare.ratioPrice N L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Score TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => saturateWork (e q) (g q)) := by sorry

theorem saturatePort_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => saturatePort (l q) (e q) (g q)) := by sorry

theorem saturateRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => saturateRows (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

theorem frac_binary (hL : Fast L₀) : Fast (fun q => frac (L₀ q)) := by sorry

theorem readWork_fast (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    Fast (fun q => readWork (N₀ q) (L₀ q) (i q)) := by sorry

theorem readPort_fast (hl : Fast l) (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    TableBits (fun q => readPort (l q) (N₀ q) (L₀ q) (i q)) := by sorry

theorem readRows_fast (hl : Fast l) (he : Fast e) (hN : Fast N₀) (hL : Fast L₀) (hi : Fast i) :
    TableRows (fun q => readRows (l q) (e q) (N₀ q) (L₀ q) (i q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    COneRotation.digits L+2+polarFee (readWork N L i.val) L < price N L := by sorry

def readTurn (L : ℕ) (i : Fin (digits N)) :=
  let n := prefixInput N L i.val
  polar (readTurn_space L i)
    (readScore_safe (le_refl (n+2)) (show prefixInput N L i.val ≤ n+2 from Nat.le_add_right _ _))
    (readPort_before (n+2) N L i.val)

theorem readTurn_length (L : ℕ) (i : Fin (digits N)) :
    L+1 ≤ (readTurn L i).length ∧ (readTurn L i).length ≤ per (capacity N L) L := by sorry

def scoresAndPrefix (s : Scores N L) (x : Bits w) : BitVec (prefixInput N L w) :=
  bitvec _ (join (code (Packed.mk s)) x)

theorem scoresAndPrefix_code (s : Scores N L) (x : Bits w) :
    code (scoresAndPrefix s x) = join (code (Packed.mk s)) x := by sorry

theorem readTurn_run (hN : N ≤ 2^L) (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) :
    run (readTurn L i) (ket (plain (price N L) (scoresAndPrefix s x) false)) =
      ∑ b, polarCoeff (reading s (extend x) i) b • ket (plain (price N L) (scoresAndPrefix s x) b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Read Turn TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun q => readTurn (L₀ q) (J q)) := by sorry

theorem readTurn_print (hN : Fast N₀) (hL : Fast L₀) (hi : Fast (fun q => (J q).val)) :
    Uniform parameters (fun q => prefixInput (N₀ q) (L₀ q) (J q).val + 1 + price (N₀ q) (L₀ q))
      (fun q => readTurn (L₀ q) (J q)) := by sorry

abbrev treeWidth (N L : ℕ) := tableWidth N L + digits N + price N L

theorem treeFits (L : ℕ) (i : Fin (digits N)) :
    prefixInput N L i.val+1+price N L ≤ treeWidth N L := by sorry

def treeLayer (L : ℕ) (i : Fin (digits N)) := widen (treeFits L i) (readTurn L i)

theorem treeLayer_length (L : ℕ) (i : Fin (digits N)) :
    L+1 ≤ (treeLayer L i).length ∧ (treeLayer L i).length ≤ per (capacity N L) L := by sorry

theorem treeWidth_fast (hN : Fast N₀) (hL : Fast L₀) :
    Fast (fun q => treeWidth (N₀ q) (L₀ q)) := by sorry

theorem treeLayer_print (hN : Fast N₀) (hL : Fast L₀) (hi : Fast (fun q => (J q).val)) :
    Uniform parameters (fun q => treeWidth (N₀ q) (L₀ q)) (fun q => treeLayer (L₀ q) (J q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prefix Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ReachPad (Nat.add_le_add_left h a) (ket (join s x)) = ket (join s (extend x)) := by sorry

theorem prefixPad_clean (h : w ≤ m) (s : Bits a) (x : Bits w) (u : ℕ) :
    ReachPad (Nat.add_le_add_right (Nat.add_le_add_left h a) u)
      (ket (join (join s x) (zeros u))) = ket (join (join s (extend x)) (zeros u)) := by sorry

theorem snocBits (s : Bits a) (x : Bits w) (b : Bool) :
    join (join s x) (fun _ : Fin 1 => b) = join s (snoc w (x,b)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Tree Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      prefixKet s (snoc i.val (x,b)) := by sorry

theorem plain_initial (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) :
    ReachPad (treeFits L i) (ket (plain (price N L) (scoresAndPrefix s x) false)) =
      prefixKet s x := by sorry

theorem treeLayer_run (hN : N ≤ 2^L) (s : Scores N L) (i : Fin (digits N)) (x : Bits i.val) :
    run (treeLayer L i) (prefixKet s x) =
      ∑ b, polarCoeff (reading s (extend x) i) b • prefixKet s (snoc i.val (x,b)) := by sorry

def clippedDepth (h : 0 < digits N) (j : ℕ) : Fin (digits N) :=
  ⟨min j (digits N-1),by omega⟩

theorem clippedDepth_val (h : 0 < digits N) (i : Fin (digits N)) : clippedDepth h i.val = i := by sorry

def treePart (h : 0 < digits N) (L j : ℕ) := treeLayer L (clippedDepth h j)

def treeList (h : 0 < digits N) (L : ℕ) := rowRange (treePart h L) (digits N)

theorem treeList_bound (h : 0 < digits N) (L : ℕ) :
    (treeList h L).length ≤ price N L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Tree List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∑ x, branch (branchCoeff s) r x • prefixKet s x := by sorry

theorem treeList_column {A : Type} (h : 0 < digits N) (hN : N ≤ 2^L)
    (s : A → Packed N (BitVec (precision L+1))) :
    COneCost.Column s (fun x => branch (branchCoeff (s x).data) (digits N))
      (price N L) (treeList h L) := by sorry

theorem treeList_print (hN : Fast N₀) (hL : Fast L₀) (h : ∀ q, 0 < digits (N₀ q)) :
    Uniform parameters (fun q => treeWidth (N₀ q) (L₀ q)) (fun q => treeList (h q) (L₀ q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Tree Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem positiveDepth (hk : 0 < k) : 0 < digits (cap k) := by sorry

def treeDriver (hk : 0 < k) (L : ℕ) : PackedDriver k L := treeList (positiveDepth hk) L

theorem treeDriver_run (hk : 0 < k) (hc : cap k ≤ 2^L) :
    PackedDrives k L (treeDriver hk L) := by sorry

theorem treeDriver_print (hK : Fast K) (hL : Fast L₀) (h : ∀ q, 0 < K q) :
    Uniform parameters (fun q => driverWidth (K q) (L₀ q))
      (fun q => treeDriver (h q) (L₀ q)) := by sorry

def actualAddress (hk : 0 < k) (hn : SmallGrowth.room k L ≤ N) :=
  packedAddress hk hn (treeDriver hk L)

theorem actualAddress_pass (hk : 0 < k) (hc : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ N) :
    InitialPass k L (SmallGrowth.fits hn).1 (SmallGrowth.fits hn).2.1 (actualAddress hk hn) := by sorry

theorem actualAddress_print (hK : Fast K) (hL : Fast L₀) (hW : Fast W) (h : ∀ q, 0 < K q)
    (hn : ∀ q, SmallGrowth.room (K q) (L₀ q) ≤ W q) :
    Uniform parameters W (fun q => actualAddress (h q) (hn q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Conditional Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Complex.exp (signAngle x * Complex.I) = if x 0 && x 1 then -1 else 1 := by sorry

theorem pairedSign_run (i j : Fin n) (h : i ≠ j) (x : Bits n) :
    run [pairedSign i j h] (ket x) = (if x i && x j then (-1:ℂ) else 1) • ket x := by sorry

theorem signAngle_printer {α : Type} [Data α] {p : α → ℕ} (hp : Small p) :
    ∃ A : α → Numerators 2, Fast A ∧ ∀ q, Accurate (diag signAngle) (A q) (p q) := by sorry

theorem pairedSign_print {W : ℕ → ℕ} {i j : ∀ q, Fin (W q)} (hij : ∀ q, i q ≠ j q)
    (hw : Fast W) (hi : Fast (fun q => (i q).val)) (hj : Fast (fun q => (j q).val)) :
    Uniform parameters W (fun q => [pairedSign (i q) (j q) (hij q)]) := by sorry

end FourierSchur.SmallUniform

end
end

-- Exterior Power Wire Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ((w.setWidth (p+1)).toNat:ℝ) / 2^p := by sorry

theorem low_residue (w : W p) :
    (w.setWidth (p+1)).toNat = (w.toInt % (2:ℤ)^(p+1)).toNat := by sorry

theorem sum_digits (w : W p) (hw : |val w| ≤ 1) :
    ∑ i ∈ range (p+2), part p (code w) i = val w := by sorry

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

theorem length_row (p m j : ℕ) : (phaseRow p m j).length = p+2 := by sorry

theorem length (p m : ℕ) : (gates p m).length = (m+1)*(p+2) := by sorry

theorem run_digit (j i : ℕ) (ψ : Space (size p m)) (x : Bits (2*p+4)) (y : Bits (m+1)) :
    run (digit p m j i) ψ (join x y) =
      Complex.exp (Complex.I * (part p x i:ℂ) * (y (mask m j)).toNat) * ψ (join x y) := by sorry

theorem fold {n : ℕ} (C : ℕ → Circuit n) (f : ℕ → ℂ) (z : Bits n)
    (h : ∀ i ψ, run (C i) ψ z = Complex.exp (f i) * ψ z) (N : ℕ) (ψ : Space n) :
    run ((List.range N).flatMap C) ψ z = Complex.exp (∑ i ∈ range N, f i) * ψ z := by sorry

theorem run_row (j : ℕ) (ψ : Space (size p m)) (w : W p) (hw : |val w| ≤ 1)
    (y : Bits (m+1)) :
    run (phaseRow p m j) ψ (join (code w) y) =
      Complex.exp (Complex.I * val w * (y (mask m j)).toNat) * ψ (join (code w) y) := by sorry

def active (y : Bits (m+1)) := (univ.filter fun j => y j).card

theorem count (y : Bits (m+1)) :
    ∑ j ∈ range (m+1), ((y (mask m j)).toNat:ℂ) = active y := by sorry

theorem run_gates (ψ : Space (size p m)) (w : W p) (hw : |val w| ≤ 1) (y : Bits (m+1)) :
    run (gates p m) ψ (join (code w) y) =
      Complex.exp (Complex.I * val w * active y) * ψ (join (code w) y) := by sorry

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
      Complex.exp (-(Complex.I * val w * active y)) * ψ (join (code w) y) := by sorry

theorem zeros_out (x : Bits (size p m)) (ψ : Space (size p m)) (h : ψ x = 0) :
    run (gates p m) ψ x = 0 := by sorry

theorem ket_action (w : W p) (hw : |val w| ≤ 1) (y : Bits (m+1)) :
    run (gates p m) (ket (join (code w) y)) =
      Complex.exp (Complex.I * val w * active y) • ket (join (code w) y) := by sorry

theorem coherent {ι : Type} [Fintype ι] (w : ι → W p) (hw : ∀ i, |val (w i)| ≤ 1)
    (y : ι → Bits (m+1)) (a : ι → ℂ) :
    run (gates p m) (∑ i, a i • ket (join (code (w i)) (y i))) =
      ∑ i, (a i * Complex.exp (Complex.I * val (w i) * active (y i))) •
        ket (join (code (w i)) (y i)) := by sorry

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

theorem rad_bound (p i : ℕ) : |rad p i| ≤ 4 := by sorry

theorem clipped (hm : Fast m) (hq : Small q) :
    Small (fun a => if m a ≤ q a then m a else 0) := by sorry

theorem printable_rad (hm : Fast m) (hj : Fast j) :
    Printable (fun a => rad (m a) (j a)) := by sorry

theorem entries (hm : Fast m) (hj : Fast j) (hq : Small q) :
    ∃ A : α → Numerators 2, Fast A ∧
      ∀ a, Accurate (diag (angle (m a) (j a))) (A a) (q a) := by sorry

theorem tapeSize (hm : Fast m) : Fast (fun a => 2*m a + 4) := by sorry

theorem digit_addr (hm : Fast m) (hi : Fast j) :
    Fast (fun a => (addr (m a) (j a)).val) := by sorry

theorem mask_addr (hm : Fast m) (hi : Fast j) :
    Fast (fun a => (mask (m a) (j a)).val) := by sorry

theorem digit_print {P M J I : ℕ → ℕ} (hp : Fast P) (hm : Fast M) (hj : Fast J) (hi : Fast I) :
    Uniform parameters (fun z => size (P z) (M z)) (fun z => digit (P z) (M z) (J z) (I z)) := by sorry

theorem row_print {P M J : ℕ → ℕ} (hp : Fast P) (hm : Fast M) (hj : Fast J) :
    Uniform parameters (fun z => size (P z) (M z)) (fun z => phaseRow (P z) (M z) (J z)) := by sorry

theorem uniform {P M : ℕ → ℕ} (hp : Fast P) (hm : Fast M) :
    Uniform parameters (fun z => size (P z) (M z)) (fun z => gates (P z) (M z)) := by sorry

end FourierSchur.ExteriorPowerWire.Clock

end
end

-- Small Uniform Chronology Axial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (axialFee L) (axialRows n z w L X) := by sorry

theorem axial_before (hz : z < n) (L : ℕ) :
    Accepts (n+axialFee L) (frac L+1) (axialPort n z L) := by sorry

theorem axial_run (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (axialFee L) (axialRows n z w L X) v) :
    Stores v (axialPort n z L) (probability L x) := by sorry

theorem axial_bound (L : ℕ) : axialFee L ≤ 2*wordCost L := by sorry

end FourierSchur.SmallUniform

end
end

-- Exterior Power Wire Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The paired binary parameters are the retained precision p and one less
than the physical mask capacity. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExteriorPowerWire.Clock
open Model Model.Generation SmallEraseTM

theorem binary : Uniform parameters (fun z => size z.unpair.1 z.unpair.2)
    (fun z => gates z.unpair.1 z.unpair.2) := by sorry

theorem inverse : Uniform parameters (fun z => size z.unpair.1 z.unpair.2)
    (fun z => dagger (gates z.unpair.1 z.unpair.2)) := by sorry

end FourierSchur.ExteriorPowerWire.Clock

end
end

-- Small Uniform Chronology Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (maskedFee L) (maskedRows n z w c L X) := by sorry

theorem masked_before (n L : ℕ) :
    Accepts (n+maskedFee L) (frac L+1) (maskedPort n L) := by sorry

theorem masked_run (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (maskedFee L) (maskedRows n z w c L X) v) :
    Stores v (maskedPort n L) (maskedWord L (v c) x) := by sorry

theorem masked_idle (L : ℕ) (x : BitVec w) : val (angleEval (maskedWord L false x)) = 0 := by sorry

theorem masked_bound (L : ℕ) : maskedFee L ≤ 3*wordCost L := by sorry

theorem masked_space (L : ℕ) :
    COneRotation.digits L+2+polarFee (maskedFee L) L < YoungRotation.cost L := by sorry

theorem masked_length (L : ℕ) :
    1+(24*maskedFee L+(bitsOut L+1)*(384*angleFee L+3)) ≤ YoungRotation.cost L := by sorry

end FourierSchur.SmallUniform

end
end
