import Reference.Uniformity.PositiveForwardSite
import Reference.Uniformity.CosetMiddleCircuit
import Reference.Uniformity.AlphabetSupport
import Reference.ExteriorPowers.WireOperations
import Reference.MatrixMultiplication.EndAggregate
import Reference.CircuitPrimitives.TwistFlatChart

-- Main Bundle Stable Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => mbInput (f i) (g i)) := by sorry

theorem mbPair_fast (ha : Fast g) : Fast (fun i => (g i+1)*g i) := by sorry

theorem mbOutput_fast (hl : Fast f) (ha : Fast g) :
    Fast (fun i => mbOutput (f i) (g i)) := by sorry

theorem mbY_fast (ha : Fast g) : BinaryBank (fun i => mbY (g i)) := by sorry

theorem mbW_fast (hl : Fast f) (ha : Fast g) : BinaryBank (fun i => mbW (f i) (g i)) := by sorry

theorem mbPlace_fast (hl : Fast f) (ha : Fast g) : BinaryBank (fun i => mbPlace (f i) (g i)) := by sorry

theorem mbPass_fast (hl : Fast f) (ha : Fast g) :
    Fast (fun i => mbPass (f i) (g i)) := by sorry

theorem mbBase_fast (hl : Fast f) (ha : Fast g) :
    Fast (fun i => mbBase (f i) (g i)) := by sorry

theorem mbReturn_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbReturn (hl i) (ha i)) := by sorry

theorem mbScatter_print (hf : Fast f) (hg : Fast g) (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbScatter (hl i) (ha i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Joiner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ReachPad (joinerIn n d q a N) (joinerOutput x)‖ ≤ 1/(q:ℝ)+δ+η := by sorry

theorem joiner_clean (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hm : JoinerMiddleAction d F₀ δ) :
    CleanImplements (joiner n d q F₀ C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) := by sorry

theorem joiner_run (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hf : Krovi.Fourier n a F₀ δ) :
    CleanImplements (joiner n d q F₀ C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) := by sorry

theorem joiner_short (hn : 2≤n) (hd : 2≤d) (hq : 0<q)
    (ha : SchurCode.wires n d ≤ N) (hb : decodeSrcSpan n d ≤ N)
    (hc : R.Implements C η) (he : JoinerColumns n d R)
    (hf : ∀ s t : Space (W n), (GateBounds.short Main.data n d).valid s t → ‖s‖ = 1 →
      ‖run F₀ (clean _ a s) - clean _ a t‖ ≤ δ) (hδ : 0≤δ) :
    CleanImplements (joiner n d q F₀ C) (Physical.Source n d) (Bridge.ideal n d)
      (1/(q:ℝ)+δ+η) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Amplitude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pcChance x = (pcClip x:ℝ) / pcHalf w := by sorry

theorem pcProb_eq (x : BitVec w) (f : Bool) :
    pcProb x f = (pcNumer x f:ℝ) / pcHalf w := by sorry

theorem pcProb_le (x : BitVec w) (f : Bool) : pcProb x f ≤ 1 := by sorry

theorem pcAmp_le (x : BitVec w) (f : Bool) : pcAmp x f ≤ 1 := by sorry

theorem pcAmp_sq (x : BitVec w) (f : Bool) : pcAmp x f ^ 2 = pcProb x f := by sorry

theorem pcRate_error (x : BitVec w) (f : Bool) (p : ℕ) :
    |pcRate x f p - (1/2:ℝ)*pcAmp x f| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (radial n b p l) (code z) (code (gaussian l (point z))) := by sorry

theorem monoBase_run (l : ℕ) (z : Input n b p) :
    ComputesBits (monoBase n b p l) (code z) (code (y l z)) := by sorry

theorem coefficient_run (l : ℕ) (z : Input n b p) :
    ComputesBits (coefficient n b p l) (code z)
      (code (cmul z.2.2.2 (gaussian l (point z)))) := by sorry

theorem monomial_run (l : ℕ) (z : Input n b p) :
    ComputesBits (monomial n b p l) (code z) (code (cpow (y l z) z.2.1)) := by sorry

theorem program_run (l : ℕ) (z : Input n b p) :
    ComputesBits (program n b p l) (code z) (code (LinearOccupationDAG.program l z)) := by sorry

theorem program_print (hn : Small N) (hb : Fast B) (hp : Small P) (hl : Small L) :
    WordPrinted (fun q => program (N q) (B q) (P q) (L q)) := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Small (fun a => precision (e a) (l a)) := by sorry

theorem work_small (hp : Small u) (hκ : Small e) (hd : Small l) :
    Small (fun a => work (u a) (e a) (l a)) := by sorry

theorem work_pos (p κ d : ℕ) : 0<work p κ d := by sorry

theorem work_fit (p κ d : ℕ) : precision κ d + 1 + 2*κ ≤ work p κ d := by sorry

theorem two_pos (hk : 2≤κ) : 0<2*κ := by sorry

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
      (reg ((relative (control κ d (work p κ d)) (2*κ)) x)) := by sorry

theorem forward_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    WordPrinted (fun a => forward F (hn a) (h₁ a) (hk a) (l a)) := by sorry

theorem backward_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    ComputesBits (backward F hn hp hk d) (reg x)
      (reg ((relative (control κ d (work p κ d)) (2*κ)).symm x)) := by sorry

theorem backward_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    WordPrinted (fun a => backward F (hn a) (h₁ a) (hk a) (l a)) := by sorry

def room (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :=
  bridgeRoom (forward F hn hp hk d) (backward F hn hp hk d)

def program (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    Circuit (room F hn hp hk d) :=
  codec (forward F hn hp hk d) (backward F hn hp hk d)

theorem reg_fit (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    regWidth n p (2*κ) ≤ room F hn hp hk d := by sorry

theorem program_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) (x : Reg n p (2*κ)) :
    run (program F hn hp hk d) (basisPad (room F hn hp hk d) (reg x)) =
      basisPad (room F hn hp hk d)
        (reg (relative (control κ d (work p κ d)) (2*κ) x)) := by sorry

theorem room_fast (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Fast (fun a => room F (hn a) (h₁ a) (hk a) (l a)) := by sorry

theorem program_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<u a) (hk : ∀ a, 2≤e a) :
    Uniform parameters (fun a => room F (hn a) (h₁ a) (hk a) (l a))
      (fun a => program F (hn a) (h₁ a) (hk a) (l a)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem shell_pos (ha : 2≤a) (p A : ℕ) : 0<shell a p A := by sorry

theorem core_pos (ha : 2≤a) (p A Z b : ℕ) : 0<core a p A Z b := by sorry

def offset (s i : ℕ) := s+i

theorem offset_safe (h : s+n≤N) : Accepts N n (offset s) := by sorry

theorem offset_fast (hf : Fast f) : TableBits (fun q => offset (f q)) := by sorry

theorem control_eq (a p : ℕ) : MainShearEnd.controlWidth a p = result a p := by sorry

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
    ComputesBits (incoming ha p A Z b) (exterior h x u) (interior h x u Z b) := by sorry

theorem outgoing_run (ha : 2≤a) (hL : L≤a^2) (h : Block a p) (x : Bits A)
    (u : ↥(cutoff a L)) (Z b : ℕ) :
    ComputesBits (outgoing ha p A Z b) (interior h x u Z b) (exterior h x u) := by sorry

end FourierSchur.MainShear

end
end

-- Main Shear Levels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem log2_small : Small (Nat.clog 2) := by sorry

theorem log_small (hv : 2≤v) : Small (Nat.clog v) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Update
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (own L) (inputBits z q) (positiveSlotBits (true,z)) := by sorry

theorem lastSlot_run (z : SiteInfo L) (q : SlotState L) (i : Fin (positiveCodes L)) :
    ComputesBits (lastSlot L i.val) (inputBits z q) (positiveBool (decide (positiveCode i=none))) := by sorry

theorem nextSlot_run (z : SiteInfo L) (q : SlotState L) (cont : Bool)
    (i : Fin (positiveCodes L)) :
    ComputesBits (nextSlot L cont i.val) (inputBits z q)
      (positiveSlotBits ((if cont then positiveStep q z else CBuildScan.first L z) (positiveCode i))) := by sorry

theorem collect_count (L t : ℕ) :
    (collect L t).count=(empty L).count+BinaryMap.foldFee (roll L 0 0).count
      (positiveSlotWidth L)*positiveCodes L := by sorry

theorem nextSlot_count (L : ℕ) (cont : Bool) (t : ℕ) :
    (nextSlot L cont t).count ≤ (nextSlot L cont 0).count := by sorry

def state (L : ℕ) (cont : Bool) :=
  positiveTab (nextSlot L cont) (codes_pos L) (nextSlot_count L cont)

theorem state_run (z : SiteInfo L) (q : SlotState L) (cont : Bool) :
    ComputesBits (state L cont) (inputBits z q)
      (positiveStateBits (if cont then positiveStep q z else CBuildScan.first L z)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryPrinted (fun q => psCurrentMap (e q) (u q) (a q) (b q)) := by sorry

theorem psAdvanceMap_print (hf : Fast f) (he : Fast e) (hr : ∀ q, 0<f q) :
    BinaryPrinted (fun q => psAdvanceMap (hr q) (e q)) := by sorry

theorem psCurrentMap_bound (w L : ℕ) (a b : Fin r) :
    (psCurrentMap w L a b).count ≤ 170000000*(r+w+L+1)^8 := by sorry

theorem psAdvanceMap_bound (hr : 0<r) (w : ℕ) :
    (psAdvanceMap hr w).count ≤ 170000024*(r+w+1)^8 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem psKeys_injective : Function.Injective (psKeys (n := n) (h := h)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Counts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    stripCount n P = 0 ↔ ∀ i<n, ¬P i := by sorry

theorem stripCount_bound (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : stripCount n P ≤ n := by sorry

theorem stripCount_sum (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ i ∈ Finset.range n, (if P i then (1:ℤ) else 0) = (stripCount n P:ℤ) := by sorry

def stripWork (n d w : ℕ) := bits d + bits n + w + 1

theorem stripWork_pos (n d w : ℕ) : 0 < stripWork n d w := by sorry

theorem stripWork_room (n d w : ℕ) :
    n < 2^(stripWork n d w-1) ∧ d < 2^(stripWork n d w-1) ∧ w ≤ stripWork n d w := by sorry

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

theorem stripDigit_small (G : SSYT μ d) (hi : i<n) : stripDigit G i < d := by sorry

theorem stripPast_small (T : SYT μ) (k t i : ℕ) :
    stripPast n k (rfHistory t T) i ≤ n := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Slot Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    rfSlotBase n d k + bits n ≤ rfPrefixSpan n d := by sorry

def rfMasked (n d k : ℕ) (x : Bits (rfPrefixSpan n d)) : Bits (rfPrefixSpan n d) :=
  fun i => if rfSlotBase n d k ≤ i.val ∧ i.val < rfSlotBase n d k + bits n then false else x i

def rfSelected (n d k : ℕ) (x : Bits (rfPrefixSpan n d)) : Bits (bits n) :=
  fun i => if h : rfSlotBase n d k + i.val < rfPrefixSpan n d then
    x ⟨rfSlotBase n d k+i.val,h⟩ else false

theorem rfSelected_bit (hk : k<n) (x : Bits (rfPrefixSpan n d)) (i : Fin (bits n)) :
    rfSelected n d k x i =
    x ⟨rfSlotBase n d k+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (rfSlot_fit hk d)⟩ := by sorry

abbrev rfSwapSpan (n d w : ℕ) := rfPrefixSpan n d + (n*w+bits n)

def rfSwapPickup (n d w k i : ℕ) :=
  if rfSlotBase n d k ≤ i ∧ i < rfSlotBase n d k+bits n then
    rfPrefixSpan n d + n*w + (i-rfSlotBase n d k)
  else i

def rfSwapTaps (n d w k : ℕ) :=
  joinAt (rfPrefixSpan n d) (rfSwapPickup n d w k)
    (joinAt (n*w) (fun i => rfPrefixSpan n d+i) (fun i => rfSlotBase n d k+i))

theorem rfSwap_safe (n d w k : ℕ) (hk : k<n) :
    Accepts (rfSwapSpan n d w+2) (rfSwapSpan n d w) (rfSwapTaps n d w k) := by sorry

theorem rfSwap_forward (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    (tapRule (rfSwap_safe n d w k hk)).Maps
      (join x (join y (zeros (bits n))))
      (join (rfMasked n d k x) (join y (rfSelected n d k x))) := by sorry

theorem rfSwap_reverse (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    (tapRule (rfSwap_safe n d w k hk)).Maps
      (join (rfMasked n d k x) (join y (rfSelected n d k x)))
      (join x (join y (zeros (bits n)))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (rtLen c n a+2) n a (wordAt c a) := by sorry

theorem rtBefore (hr : ReadyRows (rtLen c n a+2) a b n X Y) :
    Available (rtLen c n a+rtCost n a b) n b (rtOut c n a b) := by sorry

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
    WordBank v (rtOut c n a b) y := by sorry

theorem rtMap_action (hr : ReadyRows (rtLen c n a+2) a b n X Y)
    {x : Bits c} {r : Bits (n*a)} {s : Bits (n*b)}
    {p : Updates a b n} {q : Queries a n} {y : Fin n → Word b}
    (hp : ∀ {v}, AtBits v 0 x → FixedPair v (rtLen c n a) → RecordInputs v p X Y)
    (hq : ∀ {v}, AtBits v c r → WordBank v (wordAt c a) q)
    (hi : Function.Injective (fun i => (p i).1))
    (he : ∀ i, ∃ j, p j = (q i,y i))
    (hs : ∀ {v A}, WordBank v A y → Reads v (interleave b A) s) :
    ComputesBits (rtMap hr) (join (join x r) (zeros 1)) (join (join x s) (zeros 1)) := by sorry

end FourierSchur.SmallUniform

end
end
