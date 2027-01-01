import FourierSchur.Uniformity.PositiveForwardSite
import FourierSchur.Uniformity.CosetMiddleCircuit
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.MatrixMultiplication.EndAggregate
import FourierSchur.CircuitPrimitives.TwistFlatChart

-- Main Bundle Stable Print
section

/-! # Binary uniform descriptions of both stable routing passes -/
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

theorem mbInput_fast (hl : Fast f) (ha : Fast g) :
    Fast (fun i => mbInput (f i) (g i)) :=
  nplus (digitLength_fast hl ha) (digitLength_fast hl (nplus ha (fast_const 1)))

theorem mbPair_fast (ha : Fast g) : Fast (fun i => (g i+1)*g i) :=
  nprod (nplus ha (fast_const 1)) ha

theorem mbOutput_fast (hl : Fast f) (ha : Fast g) :
    Fast (fun i => mbOutput (f i) (g i)) :=
  digitLength_fast hl (mbPair_fast ha)

theorem mbY_fast (ha : Fast g) : BinaryBank (fun i => mbY (g i)) :=
  wordAt_fast (fast_const 0) (index_fast.comp ha)

theorem mbW_fast (hl : Fast f) (ha : Fast g) : BinaryBank (fun i => mbW (f i) (g i)) :=
  wordAt_fast (nplus (fast_const 0) (digitLength_fast hl ha)) (bits_small.binary.comp ha)

theorem mbPlace_fast (hl : Fast f) (ha : Fast g) : BinaryBank (fun i => mbPlace (f i) (g i)) :=
  placeBank_fast (fast_const 0) (stableBank_fast (mbInput_fast hl ha) hl
    (bits_small.binary.comp ha) (fast_const 0) (mbW_fast hl ha) (mbW_fast hl ha))

theorem mbPass_fast (hl : Fast f) (ha : Fast g) :
    Fast (fun i => mbPass (f i) (g i)) :=
  stableCost_fast hl (bits_small.binary.comp ha) (fast_const 0)

theorem mbBase_fast (hl : Fast f) (ha : Fast g) :
    Fast (fun i => mbBase (f i) (g i)) := nplus (mbInput_fast hl ha) (mbPass_fast hl ha)

theorem mbReturn_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbReturn (hl i) (ha i)) := by
  have h₁ := hf.comp TMPair.unpair.fst
  have h₂ := hg.comp TMPair.unpair.fst
  have hy : BinaryBank (fun i => mbY (g (Nat.unpair i).1)) := mbY_fast h₂
  have hw : BinaryBank (fun i => mbW (f (Nat.unpair i).1) (g (Nat.unpair i).1)) := mbW_fast h₁ h₂
  have h₃ := bits_small.binary.comp h₂
  have h₄ := index_fast.comp h₂
  exact ⟨stableCost_fast hf (bits_small.binary.comp hg) (index_fast.comp hg),
    stableRows_fast (mbInput_fast h₁ h₂) h₁ h₃ h₄ hw hy,
    joinAt_fast (digitLength_fast h₁ h₂)
      (interleave_fast h₄ (stableBank_fast (mbInput_fast h₁ h₂) h₁ h₃ h₄ hw hy))
      (interleave_fast h₃ hw)⟩

theorem mbScatter_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbScatter (hl i) (ha i)) := by
  have h₁ := hf.comp TMPair.unpair.fst
  have h₂ := hg.comp TMPair.unpair.fst
  have hy : BinaryBank (fun i => mbY (g (Nat.unpair i).1)) := mbY_fast h₂
  have hw : BinaryBank (fun i => mbW (f (Nat.unpair i).1) (g (Nat.unpair i).1)) := mbW_fast h₁ h₂
  have h₃ := bits_small.binary.comp h₂
  have h₄ := index_fast.comp h₂
  have ht := bits_small.binary.comp h₁
  have hz := mbBase_fast h₁ h₂
  have hp : BinaryBank (fun i => mbPlace (f (Nat.unpair i).1) (g (Nat.unpair i).1)) := mbPlace_fast h₁ h₂
  exact ⟨nplus (mbPass_fast hf hg) (stableCost_fast hf (bits_small.binary.comp hf) (index_fast.comp hg)),
    concat_fast (mbPass_fast h₁ h₂)
      (stableRows_fast (mbInput_fast h₁ h₂) h₁ h₃ (fast_const 0) hw hw)
      (stableRows_fast hz h₁ ht h₄ hp hy),
    joinAt_fast (digitLength_fast h₁ h₂)
      (interleave_fast h₄ (stableBank_fast hz h₁ ht h₄ hp hy))
      (interleave_fast h₃ hw)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Joiner
section

/-! # Clean composition of the sorted input, one Fourier call and reversed decoder -/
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

/-- A middle circuit need only be accurate on the packed, normalized input slices. -/
def JoinerMiddleAction (d : ℕ) {n a : ℕ} (F : Circuit (W n+a)) (δ : ℝ) : Prop :=
  ∀ x : UnitInput n d,
    ‖run (cosetMiddle d F) (ReachPad (cosetMiddleFit n d a) (packedMiddleInput x)) -
      ReachPad (cosetMiddleFit n d a) (packedMiddleOutput x)‖ ≤ δ

theorem joiner_reach (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hm : JoinerMiddleAction d F₀ δ) (x : UnitInput n d) :
    ‖run (joiner n d q F₀ C) (ReachPad (joinerIn n d q a N) (joinerInput x)) -
      ReachPad (joinerIn n d q a N) (joinerOutput x)‖ ≤ 1/(q:ℝ)+δ+η := by
  have h₁ := joinerWiden (cosetFrontIn n d q) (cosetFrontOut n d q) (joinerFront n d q a N)
    (x:=joinerInput x) (y:=packedMiddleInput x) (cosetFront_run hn hd hq x)
  have h₂ := joinerWiden (cosetMiddleFit n d a) (cosetMiddleFit n d a) (joinerMiddle n d q a N)
    (x:=packedMiddleInput x) (y:=packedMiddleOutput x) (hm x)
  have h₃ := joinerWiden hb ha (joinerBack n d q a N) (joinerBack_run ha hb hc he x)
  exact joinerAppend (joinerAppend h₁ h₂) h₃

theorem joiner_clean (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hm : JoinerMiddleAction d F₀ δ) :
    CleanImplements (joiner n d q F₀ C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) := by
  intro x hx
  let y := Physical.read (SchurCode.code n d).input x.val
  have hy : load (SchurCode.code n d).input y = x.val := Physical.load_read _ x.property
  let u : UnitInput n d := ⟨y,by rw [hy]; exact hx⟩
  have ht := joiner_reach hn hd hq ha hb hc he hm u
  rw [ReachPad_add] at ht
  have hi : joinerInput u = x.val := hy
  rw [hi] at ht
  exact ht

theorem joiner_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hf : Krovi.Fourier n a F₀ δ) :
    CleanImplements (joiner n d q F₀ C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) :=
  joiner_clean hn hd hq ha hb hc he (cosetMiddle_run hf (joinerFourier_nonneg hf))

theorem joiner_short (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hf : ∀ s t : Space (W n), (GateBounds.short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run F₀ (clean _ a s) - clean _ a t‖ ≤ δ) (hδ : 0≤δ) :
    CleanImplements (joiner n d q F₀ C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) :=
  joiner_clean hn hd hq ha hb hc he (cosetMiddle_short hf hδ)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Amplitude
section

/-! # Both normalized amplitudes and the finite threshold error -/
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

def pcChance (x : BitVec w) := min (1:ℝ) (x.toNat/(2:ℝ)^(w-1))
def pcProb (x : BitVec w) (f : Bool) := if f then pcChance x else 1 - pcChance x
def pcAmp (x : BitVec w) (f : Bool) := Real.sqrt (pcProb x f)

theorem pcChance_eq (x : BitVec w) :
    pcChance x = (pcClip x:ℝ) / pcHalf w := by
  have hp : (0:ℝ)<pcHalf w := by exact_mod_cast pcHalf_pos w
  change min 1 ((x.toNat:ℝ)/(2:ℝ)^(w-1)) = _
  rw [show (2:ℝ)^(w-1) = (pcHalf w:ℝ) by simp [pcHalf],pcClip]
  by_cases h : x.toNat ≤ pcHalf w
  · rw [min_eq_right ((div_le_one hp).mpr (by exact_mod_cast h)),min_eq_left h]
  · have hh := le_of_not_ge h
    rw [min_eq_left ((one_le_div hp).mpr (by exact_mod_cast hh)),min_eq_right hh,div_self hp.ne']

theorem pcProb_eq (x : BitVec w) (f : Bool) :
    pcProb x f = (pcNumer x f:ℝ) / pcHalf w := by
  have hp : (0:ℝ)<pcHalf w := by exact_mod_cast pcHalf_pos w
  have he : pcClip x ≤ pcHalf w := min_le_right _ _
  cases f
  · change 1 - pcChance x = ((↑(pcHalf w - pcClip x):ℝ)/pcHalf w)
    rw [pcChance_eq,Nat.cast_sub he,sub_div,div_self hp.ne']
  · exact pcChance_eq x

theorem pcProb_le (x : BitVec w) (f : Bool) : pcProb x f ≤ 1 := by
  rw [pcProb_eq]
  exact div_le_one_of_le₀ (by exact_mod_cast pcNumer_le x f) (by positivity)

theorem pcAmp_le (x : BitVec w) (f : Bool) : pcAmp x f ≤ 1 :=
  Real.sqrt_le_one.mpr (pcProb_le x f)

theorem pcAmp_sq (x : BitVec w) (f : Bool) : pcAmp x f ^ 2 = pcProb x f :=
  Real.sq_sqrt (by rw [pcProb_eq]; positivity)

theorem pcRate_error (x : BitVec w) (f : Bool) (p : ℕ) :
    |pcRate x f p - (1/2:ℝ)*pcAmp x f| ≤ ((2:ℝ)^p)⁻¹ := by
  let r := Real.sqrt ((pcNumer x f:ℝ) / pcDenom w)
  have hp : (0:ℝ)<pcHalf w := by exact_mod_cast pcHalf_pos w
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hu : r ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (show pcNumer x f ≤ pcDenom w by have := pcNumer_le x f; unfold pcDenom;omega)
  have he : (1/2:ℝ) * pcAmp x f = r * (Real.sqrt 2)⁻¹ := by
    have ha : 0 ≤ pcAmp x f := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    unfold r
    rw [mul_pow,mul_pow,pcAmp_sq,pcProb_eq,Real.sq_sqrt (by positivity),inv_pow,
      Real.sq_sqrt (by norm_num)]
    unfold pcDenom
    push_cast
    field_simp
    <;> ring
  have h₁ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [pcRate,pcRad,he,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(Real.sqrt 2)⁻¹)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ h₁)).trans
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using radicalAverage_error (pcNumer x f) (pcDenom w) (q:=2^p) (by positivity) hu)

end FourierSchur.SmallUniform

end
end

-- Main Dag Program
section

/-! A single binary map for the original sampled occupation program. -/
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

open LinearOccupationEval (gaussian evaluate)
open LinearOccupation (unit)
open ElementaryPower (cpow)

def radial (n b p l : ℕ) := (gauss p l).comp (scaled n b p)

def factorWord (p : ℕ) := LinearOccupationError.round p unit

def monoBase (n b p l : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  let t := timesC p
  let tmp := t.comp ((scaled n b p).pair (constC (lengthIn n b p) p (factorWord p)))
  t.comp (tmp.pair (radial n b p l))

def coefficient (n b p l : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  (timesC p).comp ((gainInput n b p).pair (radial n b p l))

def monomial (n b p l : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  (power p b).comp (appendField (monoBase n b p l) _ (u_room n b p))

def program (n b p l : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  (timesC p).comp ((coefficient n b p l).pair (monomial n b p l))

def y (l : ℕ) (z : Input n b p) :=
  cmul (cmul (point z) (factorWord p)) (gaussian l (point z))

theorem radial_run (l : ℕ) (z : Input n b p) :
    ComputesBits (radial n b p l) (code z) (code (gaussian l (point z))) :=
  (gauss_run l (point z)).comp (scaled_run z)

theorem monoBase_run (l : ℕ) (z : Input n b p) :
    ComputesBits (monoBase n b p l) (code z) (code (y l z)) := by
  have ht := (timesC_run (point z) (factorWord p)).comp
    ((scaled_run z).pair (constC_run (code z) (factorWord p)))
  exact (timesC_run (cmul (point z) (factorWord p)) (gaussian l (point z))).comp
    (ht.pair (radial_run l z))

theorem coefficient_run (l : ℕ) (z : Input n b p) :
    ComputesBits (coefficient n b p l) (code z)
      (code (cmul z.2.2.2 (gaussian l (point z)))) :=
  (timesC_run z.2.2.2 (gaussian l (point z))).comp ((gainInput_run z).pair (radial_run l z))

theorem monomial_run (l : ℕ) (z : Input n b p) :
    ComputesBits (monomial n b p l) (code z) (code (cpow (y l z) z.2.1)) :=
  (power_run (y l z) z.2.1).comp (appendField_run (monoBase_run l z)
    (u_room n b p) (fun _ h => (fields (z:=z) h).2.2.1))

theorem program_run (l : ℕ) (z : Input n b p) :
    ComputesBits (program n b p l) (code z) (code (LinearOccupationDAG.program l z)) :=
  (timesC_run (cmul z.2.2.2 (gaussian l (point z))) (cpow (y l z) z.2.1)).comp
    ((coefficient_run l z).pair (monomial_run l z))

theorem program_print (hn : Small N) (hb : Fast B) (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => program (N q) (B q) (P q) (L q)) := by
  have hw := lengthIn_fast hn.binary hb hp
  have ht := timesC_print hp
  have hx := scaled_print hn hb hp
  have hg := (gauss_print hp hl).comp hx
  have ht₂ := ht.comp (hx.pair (unit_print hw hp))
  have hy := ht.comp (ht₂.pair hg)
  have hc := ht.comp ((gainInput_print hn.binary hb hp).pair hg)
  have hm := (power_print hp hb).comp (appendField_print hy hb
    (nplus hn.binary hn.binary) (fun _ => u_room _ _ _))
  exact ht.comp (hc.pair hm)

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Program
section

/-! # Uniform reversible in-place circuit for a retained dyadic control -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM MainShear
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

theorem prec_small (hκ : Small e) (hd : Small l) :
    Small (fun a => precision (e a) (l a)) :=
  ((((Small.const 3).mul hκ).add (Small.const 4)).add
    (Small.const (Nat.clog 2 1))).add (hd.mul (A2TMHorner.depth_small hκ))

theorem work_small (hp : Small u) (hκ : Small e) (hd : Small l) :
    Small (fun a => work (u a) (e a) (l a)) :=
  ((hp.add (prec_small hκ hd)).add (Small.const 3)).add ((Small.const 2).mul hκ)

theorem work_pos (p κ d : ℕ) : 0<work p κ d := by unfold work; omega
theorem work_fit (p κ d : ℕ) : precision κ d + 1 + 2*κ ≤ work p κ d := by unfold work; omega
theorem two_pos (hk : 2≤κ) : 0<2*κ := by omega

def forward (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    BinaryMap (regWidth n p (2*κ)) (regWidth n p (2*κ)) :=
  let H := process F hn hp (work_pos p κ d) κ d
  let C := BinaryMap.fst (sz hn hp) (planeWidth n (2*κ))
  let Z := BinaryMap.snd (size n p) (pl hn (two_pos hk))
  let A := pushTriple F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
  let B := BinaryMap.snd (size n (work p κ d)) (pl hn (two_pos hk))
  C.pair (B.comp (A.comp ((H.comp C).pair Z)))

def backward (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    BinaryMap (regWidth n p (2*κ)) (regWidth n p (2*κ)) :=
  let H := process F hn hp (work_pos p κ d) κ d
  let C := BinaryMap.fst (sz hn hp) (planeWidth n (2*κ))
  let Z := BinaryMap.snd (size n p) (pl hn (two_pos hk))
  let A := pullTriple F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
  let B := BinaryMap.snd (size n (work p κ d)) (pl hn (two_pos hk))
  C.pair (B.comp (A.comp ((H.comp C).pair Z)))

theorem forward_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    ComputesBits (forward F hn hp hk d) (reg x)
      (reg ((relative (control κ d (work p κ d)) (2*κ)) x)) := by
  have C := ComputesBits.fst (sz hn hp) (block x.1) (join (block x.2.1) (block x.2.2))
  have Z := ComputesBits.snd (pl hn (two_pos hk)) (block x.1) (join (block x.2.1) (block x.2.2))
  have H := process_run F hn hp (work_pos p κ d) κ d x.1
  have A := pushTriple_run F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
    (prepare κ d (work p κ d) x.1,x.2)
  exact C.pair ((ComputesBits.snd (pl hn (two_pos hk)) _ _).comp (A.comp ((H.comp C).pair Z)))

theorem forward_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    WordPrinted (fun a => forward F (hn a) (h₁ a) (hk a) (l a)) := by
  have hw := work_small hp hκ hd
  have hq := nprod (fast_const 2) hκ.binary
  have h₂ : ∀ a, 0 < work (u a) (e a) (l a) := fun _ => work_pos ..
  have h₃ : ∀ a, 0 < 2 * e a := fun a => two_pos (hk a)
  have hb : ∀ a, precision (e a) (l a) + 1 + 2*e a ≤ work (u a) (e a) (l a) :=
    fun _ => work_fit ..
  have H := process_print F hf hp.binary hw hn h₁ h₂ hκ hd
  have C := WordPrinted.fst (zf hf hp.binary) (pf hf hq) (fun a => sz (hn a) (h₁ a))
  have Z := WordPrinted.snd (zf hf hp.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))
  have A := pushMap_print F hf hw hq (prec_small hκ hd).binary hn h₂ h₃ hb
  have B := WordPrinted.snd (zf hf hw.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))
  exact C.pair (B.comp (((A false).comp ((A true).comp (A false))).comp ((H.comp C).pair Z)))

theorem backward_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    ComputesBits (backward F hn hp hk d) (reg x)
      (reg ((relative (control κ d (work p κ d)) (2*κ)).symm x)) := by
  have C := ComputesBits.fst (sz hn hp) (block x.1) (join (block x.2.1) (block x.2.2))
  have Z := ComputesBits.snd (pl hn (two_pos hk)) (block x.1) (join (block x.2.1) (block x.2.2))
  have H := process_run F hn hp (work_pos p κ d) κ d x.1
  have A := pullTriple_run F hn (work_pos p κ d) (two_pos hk) (work_fit p κ d)
    (prepare κ d (work p κ d) x.1,x.2)
  exact C.pair ((ComputesBits.snd (pl hn (two_pos hk)) _ _).comp (A.comp ((H.comp C).pair Z)))

theorem backward_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    WordPrinted (fun a => backward F (hn a) (h₁ a) (hk a) (l a)) := by
  have hw := work_small hp hκ hd
  have hq := nprod (fast_const 2) hκ.binary
  have h₂ : ∀ a, 0 < work (u a) (e a) (l a) := fun _ => work_pos ..
  have h₃ : ∀ a, 0 < 2 * e a := fun a => two_pos (hk a)
  have hb : ∀ a, precision (e a) (l a) + 1 + 2*e a ≤ work (u a) (e a) (l a) :=
    fun _ => work_fit ..
  have H := process_print F hf hp.binary hw hn h₁ h₂ hκ hd
  have C := WordPrinted.fst (zf hf hp.binary) (pf hf hq) (fun a => sz (hn a) (h₁ a))
  have Z := WordPrinted.snd (zf hf hp.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))
  have A := pullMap_print F hf hw hq (prec_small hκ hd).binary hn h₂ h₃ hb
  have B := WordPrinted.snd (zf hf hw.binary) (pf hf hq) (fun a => pl (hn a) (h₃ a))
  exact C.pair (B.comp (((A false).comp ((A true).comp (A false))).comp ((H.comp C).pair Z)))

def room (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  bridgeRoom (forward F hn hp hk d) (backward F hn hp hk d)

def program (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    Circuit (room F hn hp hk d) :=
  codec (forward F hn hp hk d) (backward F hn hp hk d)

theorem reg_fit (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regWidth n p (2*κ) ≤ room F hn hp hk d :=
  (Nat.le_add_right ..).trans (bridgeSpan (forward F hn hp hk d) (backward F hn hp hk d))

theorem program_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    run (program F hn hp hk d) (basisPad (room F hn hp hk d) (reg x)) =
      basisPad (room F hn hp hk d)
        (reg (relative (control κ d (work p κ d)) (2*κ) x)) := by
  have hb := backward_run F hn hp hk d (relative (control κ d (work p κ d)) (2*κ) x)
  rw [Equiv.symm_apply_apply] at hb
  rw [basisPad_eq (reg_fit F hn hp hk d),basisPad_eq (reg_fit F hn hp hk d)]
  exact codec_run (forward_run F hn hp hk d x) hb

theorem room_fast (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Fast (fun a => room F (hn a) (h₁ a) (hk a) (l a)) := by
  have hf' := forward_print F hf hp hκ hd hn h₁ hk
  exact bridgeRoom_fast hf'.input hf'.output hf'.printed (backward_print F hf hp hκ hd hn h₁ hk).printed

theorem program_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Uniform parameters (fun a => room F (hn a) (h₁ a) (hk a) (l a))
      (fun a => program F (hn a) (h₁ a) (hk a) (l a)) := by
  have hf' := forward_print F hf hp hκ hd hn h₁ hk
  exact codec_print hf'.input hf'.output hf'.printed (backward_print F hf hp hκ hd hn h₁ hk).printed

end FourierSchur.MainHorner

end
end

-- Main Shear Ports
section

/-! # Constant-size Boolean maps for packing the occupation register into the shear frame -/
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
variable {v R d n w p m k t i j L A Z N M a κ b s r : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {F : ℕ → ℕ} {V : ℕ → Bool}
open MainShearEnd (modes controlWidth widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}
open DigitalPulse.Edge.Binary (result matrix)
open ShearEndJoint (State operator)

abbrev labelSpan (a : ℕ) := (a*a)*bits (a*a)
abbrev fullSpan (a : ℕ) := modes a*bits (modes a)
abbrev shell (a p H : ℕ) := result a p+(H+labelSpan a)
abbrev core (a p H Z b : ℕ) := H+(((Z+fullSpan a)+MainShearEnd.controlWidth a p)+b)

def exterior (h : Block a p) (x : Bits A) (u : ↥(cutoff a L)) : Bits (shell a p A) :=
  join (matrix h) (join x (MainTensor.labels (TensorShear.label u)))

def interior (h : Block a p) (x : Bits A) (u : ↥(cutoff a L)) (Z b : ℕ) :
    Bits (core a p A Z b) :=
  join x (join (join (join (zeros Z) (MainCount.label (MainShearEnd.label u.val)))
    (MainHorner.block h)) (zeros b))

theorem shell_pos (ha : 2≤a) (p A : ℕ) : 0<shell a p A :=
  Nat.add_pos_right _ (Nat.add_pos_right _ (countWidth_pos ha))

theorem core_pos (ha : 2≤a) (p A Z b : ℕ) : 0<core a p A Z b :=
  Nat.add_pos_right _ (Nat.add_pos_left (Nat.add_pos_left
    (Nat.add_pos_right _ (labelWidth_pos ha)) _) _)

def offset (s i : ℕ) := s+i

theorem offset_safe (h : s+n≤N) : Accepts N n (offset s) :=
  fun _ hi => (Nat.add_lt_add_left hi _).trans_le h

theorem offset_fast (hf : Fast f) : TableBits (fun q => offset (f q)) :=
  fun {_} hi => nplus hf hi

theorem control_eq (a p : ℕ) : MainShearEnd.controlWidth a p = result a p := size_eq a p

def incoming (ha : 2≤a) (p A Z b : ℕ) : BinaryMap (shell a p A) (core a p A Z b) where
  count := 2
  rows := firstPair
  out :=
    let z := shell a p A
    let wide := stretch (result a p+A) z (a*a) (bits (a*a)) (bits (modes a))
    let data := joinAt Z (fun _ => z) wide
    let all := joinAt (Z+fullSpan a) data id
    joinAt A (offset (result a p)) (joinAt (Z+fullSpan a+MainShearEnd.controlWidth a p) all (fun _ => z))
  pos := core_pos ha p A Z b
  safe := firstPair_safe _
  ready := by
    have hz : shell a p A < shell a p A + 2 := by omega
    have hw := stretch_safe
      (s:=result a p+A) (n:=a*a) (b:=bits (a*a))
      (by unfold shell labelSpan;omega) hz (bits (modes a)) (modes a)
    have hc : Accepts (shell a p A+2) (MainShearEnd.controlWidth a p) id := by
      rw [control_eq]
      exact (seq_safe _).weaken (by unfold shell; omega)
    exact join_safe (offset_safe (by unfold shell;omega))
      (join_safe (join_safe (join_safe (fun _ _ => hz) hw) hc) (fun _ _ => hz))

def outgoing (ha : 2≤a) (p A Z b : ℕ) : BinaryMap (core a p A Z b) (shell a p A) where
  count := 2
  rows := firstPair
  out := joinAt (result a p) (offset (A+(Z+fullSpan a))) (joinAt A id
    (stretch (A+Z) (core a p A Z b) (modes a) (bits (modes a)) (bits (a*a))))

  pos := shell_pos ha p A
  safe := firstPair_safe _
  ready := by
    have hz : core a p A Z b < core a p A Z b + 2 := by omega
    have hw := stretch_safe (s:=A+Z) (n:=modes a) (b:=bits (modes a))
      (by unfold core fullSpan;omega) hz (bits (a*a)) (a*a)
    exact join_safe (offset_safe (by unfold core; rw [control_eq]; omega))
      (join_safe ((seq_safe A).weaken (by unfold core; omega)) hw)

theorem incoming_run (ha : 2≤a) (hL : L≤a^2) (h : Block a p) (x : Bits A)
    (u : ↥(cutoff a L)) (Z b : ℕ) :
    ComputesBits (incoming ha p A Z b) (exterior h x u) (interior h x u Z b) := by
  intro V hv hs
  obtain ⟨hc,ht⟩ := at_join.mp hv
  obtain ⟨hx,hu⟩ := at_join.mp ht
  rw [Nat.zero_add] at hx hu
  have hz := (firstPair_run hs).1
  have h₀ (k : ℕ) : Reads V (fun _ => shell a p A) (zeros k) := fun _ => hz
  have hm : Reads V id (MainHorner.block h) :=
    fun i => ((reads_seq hc) (Fin.cast (size_eq a p) i)).trans (matrix_eq h i)
  have hw := stretch_run _ _ (forward_label ha hL u) hu hz
  exact (reads_at hx).joined ((((h₀ Z).joined hw).joined hm).joined (h₀ b))

theorem outgoing_run (ha : 2≤a) (hL : L≤a^2) (h : Block a p) (x : Bits A)
    (u : ↥(cutoff a L)) (Z b : ℕ) :
    ComputesBits (outgoing ha p A Z b) (interior h x u Z b) (exterior h x u) := by
  intro V hv hs
  obtain ⟨hx,ht⟩ := at_join.mp hv
  obtain ⟨hy,_⟩ := at_join.mp ht
  obtain ⟨hz,hc⟩ := at_join.mp hy
  obtain ⟨_,hu⟩ := at_join.mp hz
  rw [Nat.zero_add] at hc hu
  have hm : Reads V (offset (A+(Z+fullSpan a))) (matrix h) := by
    intro i
    obtain ⟨j,rfl⟩ := (finCongr (size_eq a p)).surjective i
    exact (hc j).trans (matrix_eq h j).symm
  have hw := stretch_run _ _ (backward_label ha hL u) hu (firstPair_run hs).1
  exact hm.joined ((reads_seq hx).joined hw)

end FourierSchur.MainShear

end
end

-- Main Shear Levels
section

/-! # Uniform depth for an arbitrary fixed radix -/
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

theorem log2_small : Small (Nat.clog 2) := by
  have hs := SmallEraseTM.bits_small.comp
    (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x
    · simp
    · rw [Nat.succ_sub_one]
  rwa [he] at hs

theorem log_small (hv : 2≤v) : Small (Nat.clog v) := by
  have hu := fast_id (α:=ℕ × Ix)
  have hp := power_fast (fast_const v) (Small.of_fast hu.snd)
  have hx := Exact.sum log2_small (fun n i => if v^i < n then (1:ℝ) else 0)
    (Exact.branch (p:=fun x : ℕ × Ix => v^(x.2.val) < x.1)
      (nat_lt.comp (hp.pair hu.fst)) Exact.one Exact.zero)
  have he (n : ℕ) :
      (∑ i ∈ Finset.range (Nat.clog 2 n), if v^i < n then (1:ℝ) else 0) = (Nat.clog v n:ℝ) := by
    have hs : (Finset.range (Nat.clog 2 n)).filter (fun i => v^i < n) =
        Finset.range (Nat.clog v n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, ← Nat.lt_clog_iff_pow_lt hv]
      exact and_iff_right_of_imp (fun h => h.trans_le (Nat.clog_anti_left (by decide) hv))
    rw [← Finset.sum_filter,hs]
    simp
  have h := EffectiveLibraryBinary.magnitude.comp hx.floor
  have hf : Fast (Nat.clog v) := by
    simpa only [he,Int.floor_natCast,Int.natAbs_natCast] using h
  exact small_le hf log2_small (fun _ => Nat.clog_anti_left (by decide) hv)

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Update
section

/-! # Full state update with list resets and the distinguished own site -/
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

def own (L : ℕ) := (positiveFlag (frame L) true).pair (current L)
def lastSlot (L t : ℕ) := positiveFlag (frame L) (decide (t=(L+1)*3))
def nextSlot (L : ℕ) (cont : Bool) (t : ℕ) :=
  positiveChoose (lastSlot L t) (own L) (if cont then collect L t else empty L)

theorem own_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (own L) (inputBits z q) (positiveSlotBits (true,z)) :=
  (positiveFlag_run _ true).pair (current_run z q)

theorem lastSlot_run (z : SiteInfo L) (q : SlotState L) (i : Fin (positiveCodes L)) :
    ComputesBits (lastSlot L i.val) (inputBits z q) (positiveBool (decide (positiveCode i=none))) := by
  have he : positiveCode i=none ↔ i.val=(L+1)*3 := by
    rw [← (positiveEnum L).symm.injective.eq_iff]
    change positiveIndex (positiveCode i) = positiveIndex none ↔ _
    rw [positiveIndex_code,Fin.ext_iff]
    rfl
  simp only [he]
  exact positiveFlag_run _ _

theorem nextSlot_run (z : SiteInfo L) (q : SlotState L) (cont : Bool)
    (i : Fin (positiveCodes L)) :
    ComputesBits (nextSlot L cont i.val) (inputBits z q)
      (positiveSlotBits ((if cont then positiveStep q z else CBuildScan.first L z) (positiveCode i))) := by
  cases cont
  · have he := positiveChoose_run (lastSlot_run z q i) (own_run z q) (empty_run z q)
    by_cases hi : positiveCode i=none
    · simp only [decide_eq_true hi,if_true] at he
      simp only [Bool.false_eq_true,if_false,CBuildScan.first,hi,if_true]
      exact he
    simp only [decide_eq_false hi,Bool.false_eq_true,if_false] at he
    simp only [Bool.false_eq_true,if_false,CBuildScan.first,if_neg hi]
    exact he
  have he := positiveChoose_run (lastSlot_run z q i) (own_run z q) (collect_run z q i)
  by_cases hi : positiveCode i=none
  · simp only [decide_eq_true hi,if_true] at he
    simp only [if_true,positiveStep,hi]
    exact he
  simp only [decide_eq_false hi,Bool.false_eq_true,if_false] at he
  simp only [if_true,positiveStep,if_neg hi]
  exact he

theorem collect_count (L t : ℕ) :
    (collect L t).count=(empty L).count+BinaryMap.foldFee (roll L 0 0).count
      (positiveSlotWidth L)*positiveCodes L := by
  change (empty L).count+BinaryMap.foldFee (roll L t 0).count
    (positiveSlotWidth L)*positiveCodes L = _
  rw [roll_count L t 0]

theorem nextSlot_count (L : ℕ) (cont : Bool) (t : ℕ) :
    (nextSlot L cont t).count ≤ (nextSlot L cont 0).count := by
  cases cont <;> simp only [nextSlot,lastSlot,count_choice,count_flag,Bool.false_eq_true,if_false,
    if_true,collect_count,le_refl]

def state (L : ℕ) (cont : Bool) :=
  positiveTab (nextSlot L cont) (codes_pos L) (nextSlot_count L cont)

theorem state_run (z : SiteInfo L) (q : SlotState L) (cont : Bool) :
    ComputesBits (state L cont) (inputBits z q)
      (positiveStateBits (if cont then positiveStep q z else CBuildScan.first L z)) :=
  positiveTab_run _ (nextSlot_run z q cont) _

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Print
section

/-! # Printing and polynomial costs of both forward-sweep maps -/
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

theorem psCurrentMap_print {a b : ∀ q, Fin (f q)}
    (hf : Fast f) (he : Fast e) (hu : Fast u)
    (ha : Fast (fun q => (a q).val)) (hb : Fast (fun q => (b q).val)) :
    BinaryPrinted (fun q => psCurrentMap (e q) (u q) (a q) (b q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hw := he.comp TMPair.unpair.fst
  have hp := hu.comp TMPair.unpair.fst
  have hz := psJoint_fast ht hw
  have hn := nplus hz (fast_const 2)
  refine ⟨nplus (fast_const 2) (pmAFee_fast hf he hu),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (pmAnswer_fast hn hz ht hw hp (ha.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst)
        (pmInput_fast ht hw 1) (pmInput_fast ht hw 0) (pmInput_fast ht hw 2)) hi
  · intro i hi
    exact pmAWord_fast hn ht hw hp hi

theorem psAdvanceMap_print (hf : Fast f) (he : Fast e) (hr : ∀ q, 0<f q) :
    BinaryPrinted (fun q => psAdvanceMap (hr q) (e q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hw := he.comp TMPair.unpair.fst
  have hb := psJoint_fast ht hw
  have hz := nplus hb (fast_const 1)
  have hn := nplus hz (fast_const 2)
  have hm := nplus hn (psChooseFee_fast ht hw)
  refine ⟨nplus (fast_const 2) (nplus (psChooseFee_fast hf he) (pmCFee_fast hf he)),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (concat_fast (psChooseFee_fast ht hw)
        (psChoose_fast hn hb ht hw (pmInput_fast ht hw 4) (pmInput_fast ht hw 3))
        (pmCombine_fast hm hz ht hw (psChosen_fast hn ht hw) (pmInput_fast ht hw 0)
          (pmInput_fast ht hw 5) (pmInput_fast ht hw 6))) hi
  · intro i hi
    exact pmWrite_fast ht hw (pmCBank_fast hm ht hw) hi

theorem psCurrentMap_bound (w L : ℕ) (a b : Fin r) :
    (psCurrentMap w L a b).count ≤ 170000000*(r+w+L+1)^8 :=
  pmFinish_bound w L a b

theorem psAdvanceMap_bound (hr : 0<r) (w : ℕ) :
    (psAdvanceMap hr w).count ≤ 170000024*(r+w+1)^8 := by
  have hq : 0<r+w+1 := Nat.succ_pos _
  have ha := PMCharge.arg hq (show r≤r+w+1 by omega)
  have hb := PMCharge.arg hq (show w≤r+w+1 by omega)
  have hm := pmCombine_bound ha hb
  have hh := (((hb.mulNum 2).add (PMCharge.num hq 4)).mulNum 4).mul ha
  have hu : PMCharge (r+w+1) (psChooseFee r w) 24 8 := (hh.mul ha).more le_rfl (by decide)
  change 2+(psChooseFee r w+pmCFee r w) ≤ _
  have ht := (hm.add hu).le
  rw [show 2+(psChooseFee r w+pmCFee r w) = (2+pmCFee r w)+psChooseFee r w by omega]
  exact ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Keys
section

/-! # Bit representation of the independent refinement keys -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model BitCircuit LabelConversion
variable {n h : ℕ}

def psKeys (K : RefineCode.Keys n h) : Bits (n*h) :=
  code (Packed.mk (fun i => BitVec.ofFin (K i)))

theorem psKeys_injective : Function.Injective (psKeys (n := n) (h := h)) := by
  intro K K' e
  unfold psKeys at e
  have hK := congrArg Packed.data (Encoding.inj e)
  funext i
  exact congrArg BitVec.toFin (congrFun hK i)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Counts
section

/-! # Counts and address ranges for strip selection -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def stripCount (n : ℕ) (P : ℕ → Prop) [DecidablePred P] := ((Finset.range n).filter P).card

theorem stripCount_zero {P : ℕ → Prop} [DecidablePred P] :
    stripCount n P = 0 ↔ ∀ i<n, ¬P i := by
  simp [stripCount,Finset.filter_eq_empty_iff]

theorem stripCount_bound (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : stripCount n P ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem stripCount_sum (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ i ∈ Finset.range n, (if P i then (1:ℤ) else 0) = (stripCount n P:ℤ) := by
  simp [stripCount]

def stripWork (n d w : ℕ) := bits d + bits n + w + 1

theorem stripWork_pos (n d w : ℕ) : 0 < stripWork n d w := Nat.succ_pos _

theorem stripWork_room (n d w : ℕ) :
    n < 2^(stripWork n d w-1) ∧ d < 2^(stripWork n d w-1) ∧ w ≤ stripWork n d w := by
  have h (k : ℕ) : k < 2^bits k := Nat.le_pow_clog (by decide) (k+1)
  unfold stripWork
  exact ⟨(h n).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    (h d).trans_le (Nat.pow_le_pow_right (by decide) (by omega)), by omega⟩

/-- Mask the unobserved tail by a value outside the row-major address range. -/
def stripPast (n k : ℕ) (X : ℕ → ℕ) (i : ℕ) := if i<k then X i else n

def stripUsed (n k : ℕ) (X : ℕ → ℕ) (j : ℕ) :=
  stripCount n (fun i => stripPast n k X i = j)

def stripLess (n : ℕ) (A L : ℕ → ℕ) (j : ℕ) :=
  stripCount n (fun i => A i=0 ∧ L i<L j)

def stripField (n : ℕ) (Y : Fin n → ℕ) (i : ℕ) :=
  if hi : i<n then Y ⟨i,hi⟩ else 0

def stripDigit (G : SSYT μ d) := stripField n (fun i => (G.val (rowMajor μ i)).val)
def stripRow (μ : Shape n) := stripField n (fun i => (row (rowMajor μ i)).val)
def stripCol (μ : Shape n) := stripField n (fun i => (col (rowMajor μ i)).val)

theorem stripDigit_small (G : SSYT μ d) (hi : i<n) : stripDigit G i < d := by
  rw [stripDigit,stripField,dif_pos hi]
  exact Fin.isLt _

theorem stripPast_small (T : SYT μ) (k t i : ℕ) :
    stripPast n k (rfHistory t T) i ≤ n := by
  unfold stripPast rfHistory
  split
  · split
    · exact (rfIndex_lt _).le
    · omega
  exact le_rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Slot Wire
section

/-! # Binary addresses for swapping one retained index with the trailing cell -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

def rfSlotBase (n d k : ℕ) := compactCellsSize n d+k*bits n

theorem rfSlot_fit (hk : k<n) (d : ℕ) :
    rfSlotBase n d k + bits n ≤ rfPrefixSpan n d := by
  unfold rfSlotBase rfPrefixSpan
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _

def rfMasked (n d k : ℕ) (x : Bits (rfPrefixSpan n d)) : Bits (rfPrefixSpan n d) :=
  fun i => if rfSlotBase n d k ≤ i.val ∧ i.val < rfSlotBase n d k + bits n then false else x i

def rfSelected (n d k : ℕ) (x : Bits (rfPrefixSpan n d)) : Bits (bits n) :=
  fun i => if h : rfSlotBase n d k + i.val < rfPrefixSpan n d then
    x ⟨rfSlotBase n d k+i.val,h⟩ else false

theorem rfSelected_bit (hk : k<n) (x : Bits (rfPrefixSpan n d)) (i : Fin (bits n)) :
    rfSelected n d k x i =
    x ⟨rfSlotBase n d k+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (rfSlot_fit hk d)⟩ :=
  dif_pos ((Nat.add_lt_add_left i.isLt _).trans_le (rfSlot_fit hk d))

abbrev rfSwapSpan (n d w : ℕ) := rfPrefixSpan n d + (n*w+bits n)

def rfSwapPickup (n d w k i : ℕ) :=
  if rfSlotBase n d k ≤ i ∧ i < rfSlotBase n d k+bits n then
    rfPrefixSpan n d + n*w + (i-rfSlotBase n d k)
  else i

def rfSwapTaps (n d w k : ℕ) :=
  joinAt (rfPrefixSpan n d) (rfSwapPickup n d w k)
    (joinAt (n*w) (fun i => rfPrefixSpan n d+i) (fun i => rfSlotBase n d k+i))

theorem rfSwap_safe (n d w k : ℕ) (hk : k<n) :
    Accepts (rfSwapSpan n d w+2) (rfSwapSpan n d w) (rfSwapTaps n d w k) := by
  have ht := rfSlot_fit hk d
  unfold rfSwapSpan rfSwapTaps
  apply join_safe
  · intro i hi
    unfold rfSwapPickup
    split <;> omega
  exact join_safe ((seq_at _ _).weaken (by omega)) ((seq_at _ _).weaken (by omega))

theorem rfSwap_forward (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    (tapRule (rfSwap_safe n d w k hk)).Maps
      (join x (join y (zeros (bits n))))
      (join (rfMasked n d k x) (join y (rfSelected n d k x))) := by
  intro v hv _
  simp only [at_join,Nat.zero_add] at hv
  obtain ⟨hx,hy,ht⟩ := hv
  refine Reads.joined (X:=rfSwapPickup n d w k) ?_ ((reads_at hy).joined (Y:=fun i => rfSlotBase n d k+i) ?_)
  · intro i
    unfold rfSwapPickup rfMasked
    split
    · rename_i h
      exact ht ⟨i.val-rfSlotBase n d k,by omega⟩
    exact reads_seq hx i
  · intro i
    rw [rfSelected_bit hk]
    exact reads_seq hx ⟨rfSlotBase n d k+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (rfSlot_fit hk d)⟩

theorem rfSwap_reverse (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    (tapRule (rfSwap_safe n d w k hk)).Maps
      (join (rfMasked n d k x) (join y (rfSelected n d k x)))
      (join x (join y (zeros (bits n)))) := by
  intro v hv _
  simp only [at_join,Nat.zero_add] at hv
  obtain ⟨hx,hy,ht⟩ := hv
  refine Reads.joined (X:=rfSwapPickup n d w k) ?_ ((reads_at hy).joined (Y:=fun i => rfSlotBase n d k+i) ?_)
  · intro i
    unfold rfSwapPickup
    split
    · rename_i h
      let j : Fin (bits n) := ⟨i.val-rfSlotBase n d k,by omega⟩
      rw [ht j,rfSelected_bit hk]
      exact congrArg x (Fin.ext (Nat.add_sub_of_le h.1))
    exact (reads_seq hx i).trans (if_neg (by assumption))
  · intro i
    have ht := rfSlot_fit hk d
    let j : Fin (rfPrefixSpan n d) := ⟨rfSlotBase n d k+i.val,by omega⟩
    change v j.val = false
    have hh : rfSlotBase n d k ≤ j.val ∧ j.val < rfSlotBase n d k + bits n :=
      ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
    exact (reads_seq hx j).trans (if_pos hh)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Join
section

/-! # Replace a query register by its table values, retaining the source data -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open RoutingRecord (Word)
open LabelConversion (Updates Queries Packed Tableau)
open BitCircuit (width code)
open NandCompiler (ket join zeros)
open Tableaux (Shape SSYT SYT Cell)
open SchurCode (rowMajor)
open scoped Classical
variable {n m N k t u w z i j d a b c : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S R : ℕ → DataBank}

def rtLen (c n a : ℕ) := c+n*a+1
def rtCost (n a b : ℕ) := 2+ledgerExactSize n n a b
def rtOut (c n a b : ℕ) :=
  ledgerExactBank (rtLen c n a+2) n n a b

theorem rtReady (c n a : ℕ) :
    Available (rtLen c n a+2) n a (wordAt c a) :=
  lift_bank (wordAt_before _ _ _) (by unfold rtLen;omega)

theorem rtBefore (hr : ReadyRows (rtLen c n a+2) a b n X Y) :
    Available (rtLen c n a+rtCost n a b) n b (rtOut c n a b) := by
  rw [rtCost,← Nat.add_assoc]
  exact (ledgerExact_before hr (rtReady _ _ _)).2

def rtMap (hr : ReadyRows (rtLen c n a+2) a b n X Y) :
    BinaryMap (rtLen c n a) (rtLen c n b) where
  count := rtCost n a b
  rows := concatAt 2 firstPair (ledgerExactRows (rtLen c n a+2) n n a b X Y (wordAt c a))
  out := joinAt (c+n*b) (joinAt c id (interleave b (rtOut c n a b))) (fixedWord (rtLen c n a) 0)
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (ledgerExact_safe hr (rtReady _ _ _))
  ready := join_safe (join_safe (fun i hi => by dsimp;unfold rtLen;omega)
    (interleave_safe (rtBefore hr))) ((fixedWord_safe _ _ _).weaken
      (Nat.add_le_add_left (Nat.le_add_right 2 _) _))

theorem rtLookup {p : Updates a b n} {q : Queries a n} {y : Fin n → Word b}
    (hp : RecordInputs v p X Y) (hq : WordBank v (wordAt c a) q)
    (hi : Function.Injective (fun i => (p i).1))
    (he : ∀ i, ∃ j, p j = (q i,y i))
    (h : Runs (rtLen c n a+2) (ledgerExactSize n n a b)
      (ledgerExactRows (rtLen c n a+2) n n a b X Y (wordAt c a)) v) :
    WordBank v (rtOut c n a b) y := by
  intro i
  have ht := (ledgerExact_action hp hq h i).2
  obtain ⟨j,hj⟩ := he i
  rcases LabelRankJoin.spec (p,q) i with ⟨_,hf⟩|⟨j',hj',hs⟩
  · exact (hf j (congrArg Prod.fst hj)).elim
  have hjj : j'=j := hi (hj'.trans (congrArg Prod.fst hj).symm)
  subst j'
  change LabelRankJoin.lookup (p,q) i = (true,(p j).2) at hs
  rw [hs,hj] at ht
  exact ht

theorem rtMap_action (hr : ReadyRows (rtLen c n a+2) a b n X Y)
    {x : Bits c} {r : Bits (n*a)} {s : Bits (n*b)}
    {p : Updates a b n} {q : Queries a n} {y : Fin n → Word b}
    (hp : ∀ {v}, AtBits v 0 x → FixedPair v (rtLen c n a) → RecordInputs v p X Y)
    (hq : ∀ {v}, AtBits v c r → WordBank v (wordAt c a) q)
    (hi : Function.Injective (fun i => (p i).1))
    (he : ∀ i, ∃ j, p j = (q i,y i))
    (hs : ∀ {v A}, WordBank v A y → Reads v (interleave b A) s) :
    ComputesBits (rtMap hr) (join (join x r) (zeros 1)) (join (join x s) (zeros 1)) := by
  intro v hv h
  obtain ⟨hx,hu⟩ := at_join.mp (at_join.mp hv).1
  rw [Nat.zero_add] at hu
  obtain ⟨hz,hj⟩ := concat_run h
  have hz' := firstPair_run hz
  have hh := rtLookup (hp hx hz') (hq hu) hi he hj
  exact ((reads_seq hx).joined (hs hh)).joined
    (fun i => ((fixedWord_run hz' 0 1) _ i.isLt).trans (Nat.testBit_lt_two_pow (Nat.two_pow_pos _)))

end FourierSchur.SmallUniform

end
end
