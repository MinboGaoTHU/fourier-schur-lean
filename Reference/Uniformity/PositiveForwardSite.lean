import Reference.Uniformity.PositiveFixed
import Reference.Uniformity.CosetMiddleCircuit
import Reference.Uniformity.CosetBack

-- Small Uniform Chronology Positive Forward Site
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical fields of a C.1 site beside the incoming correction -/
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

def psJoint (r w : ℕ) := pmWidth r w+psSiteWidth r w

theorem psJoint_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => psJoint (f q) (e q)) := by sorry

theorem psJoint_safe (hi : i<7) (hn : psJoint r w ≤ n) :
    PMReady n r (2*w+4) (pmInput r w i) := by sorry

structure psJointRead (v : ℕ → Bool) (Q : psBand m r w) (j : Fin m) (V : psM r w) : Prop where
  prior : PMRead v (pmInput r w 0) V
  main : PMRead v (pmInput r w 1) (diag Q j none)
  right : PMRead v (pmInput r w 2) (psRight Q j)
  off : PMRead v (pmInput r w 3) (Q j).2.1
  on : PMRead v (pmInput r w 4) (Q j).2.2.1
  ahead : PMRead v (pmInput r w 5) (psAhead Q j)
  side : PMRead v (pmInput r w 6) (side Q true j)

theorem psJoint_read (hv : AtBits v 0 (join (pmBits V) (psSite Q j₀))) :
    psJointRead v Q j₀ V := by sorry

def psCurrentMap (w L : ℕ) (a b : Fin r) :
    BinaryMap (pmWidth r w+psSiteWidth r w) (12*L+2) where
  count := 2+pmAFee r w L
  rows := concatAt 2 firstPair
    (pmAnswer (psJoint r w+2) (psJoint r w) r w L a.val b.val
      (pmInput r w 1) (pmInput r w 0) (pmInput r w 2))
  out := pmAWord (psJoint r w+2) r w L
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (pmAnswer_safe le_rfl
    (psJoint_safe (by decide) (Nat.le_add_right ..))
    (psJoint_safe (by decide) (Nat.le_add_right ..))
    (psJoint_safe (by decide) (Nat.le_add_right ..)) _ a b)
  ready := by
    rw [← Nat.add_assoc]
    exact pmAnswer_before _ _ _ _

theorem psCurrentMap_run (Q : psBand m r w) (j : Fin m) (L : ℕ) (a b : Fin r) (V : psM r w) :
    ComputesBits (psCurrentMap w L a b) (join (pmBits V) (psSite Q j))
      (code (psCurrent Q j L a b V)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Judge TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generation of guarded product tests on the tape -/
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

variable {l f e g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {B : ℕ → ℕ → ℕ → ℕ}

theorem rfCountBase_fast (hl : Fast l) (he : Fast e) (hn : Fast n') :
    Fast (fun q => rfCountBase (l q) (e q) (n' q)) := by sorry

theorem rfRoundBase_fast (hl : Fast l) (he : Fast e) (hn : Fast n') :
    Fast (fun q => rfRoundBase (l q) (e q) (n' q)) := by sorry

theorem rfFinal_fast (hl : Fast l) (he : Fast e) (hn : Fast n') :
    Fast (fun q => rfFinal (l q) (e q) (n' q)) := by sorry

theorem rfMeterFee_fast (hn : Fast n') (he : Fast e) :
    Fast (fun q => rfMeterFee (n' q) (e q)) := by sorry

theorem rfProbe_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hn : Fast n') :
    TableBits (fun q => rfProbe (l q) (f q) (e q) (n' q)) := by sorry

theorem rfMeter_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hn : Fast n') (hg : Fast g)
    (hb : ∀ {i}, Fast i → TableBits (fun q => B q (i q))) (hs : TableBits S) :
    TableRows (fun q => rfMeter (l q) (f q) (e q) (n' q) (g q) (B q) (S q)) := by sorry

variable {J F : ℕ → ℕ → ℕ}

theorem rfExamFields_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : Fast n') (hg : Fast g) (hp : Fast p') (hj : TableBits J)
    (ht : TableBits T) (hF : TableBits F) (r : RfExam) :
    TableBits (fun q => rfExamFields (l q) (f q) (e q) (n' q) (g q) (p' q) (J q) (T q) (F q) r) := by sorry

theorem rfTestRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : Fast n') (hg : Fast g) (hp : Fast p')
    (hb : ∀ {i}, Fast i → TableBits (fun q => B q (i q))) (hs : TableBits S)
    (hj : TableBits J) (ht : TableBits T) (hF : TableBits F) :
    TableRows (fun q => rfTestRows (l q) (f q) (e q) (n' q) (g q) (p' q)
      (B q) (S q) (J q) (T q) (F q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unsorting by the stable row permutation and its exact inverse -/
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

def mbRecoverCost (l a : ℕ) := stableCost l (bits (a+1)) (bits a)
def mbRecoverBank (l a : ℕ) := stableBank (mbInput l a) l (bits (a+1)) (bits a)
  (mbW l a) (mbY a)

theorem mbInput_pos (hl : 0<l) (ha : 2≤a) : 0<mbInput l a := by sorry

theorem mbRecover_ready (l a : ℕ) :
    ReadyRows (mbInput l a) (bits (a+1)) (bits a) l (mbW l a) (mbY a) := by sorry

def mbReturn (hl : 0<l) (ha : 2≤a) : BinaryMap (mbInput l a) (mbInput l a) where
  count := mbRecoverCost l a
  rows := stableRows (mbInput l a) l (bits (a+1)) (bits a) (mbW l a) (mbY a)
  out := joinAt (digitLength l a) (interleave (bits a) (mbRecoverBank l a))
    (interleave (bits (a+1)) (mbW l a))
  pos := mbInput_pos hl ha
  safe := stable_safe (mbRecover_ready l a)
  ready := join_safe (interleave_safe (stable_ranges (stable_before (mbRecover_ready l a))).1)
    (interleave_safe (lift_bank (mbW_ready l a) (Nat.le_add_right ..)))

theorem mbReturn_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :
    ComputesBits (mbReturn hl ha) (mbRow y u) (mbRow (mbSorted y u) u) := by sorry

def mbPlace (l a : ℕ) := placeBank 0
  (rankSortBank (mbInput l a) l (bits (a+1)) (mbW l a))
def mbPass (l a : ℕ) := stableCost l (bits (a+1)) 0
def mbBase (l a : ℕ) := mbInput l a+mbPass l a
def mbScatterCost (l a : ℕ) := mbPass l a+stableCost l (bits (l+1)) (bits a)
def mbScatterBank (l a : ℕ) := stableBank (mbBase l a) l (bits (l+1)) (bits a)
  (mbPlace l a) (mbY a)

theorem mbRank_ready (l a : ℕ) :
    ReadyRows (mbInput l a) (bits (a+1)) 0 l (mbW l a) (mbW l a) := by sorry

theorem mbPlace_ready (l a : ℕ) :
    ReadyRows (mbBase l a) (bits (l+1)) (bits a) l (mbPlace l a) (mbY a) := by sorry

def mbScatter (hl : 0<l) (ha : 2≤a) : BinaryMap (mbInput l a) (mbInput l a) where
  count := mbScatterCost l a
  rows := concatAt (mbPass l a) (stableRows (mbInput l a) l (bits (a+1)) 0 (mbW l a) (mbW l a))
    (stableRows (mbBase l a) l (bits (l+1)) (bits a) (mbPlace l a) (mbY a))
  out := joinAt (digitLength l a) (interleave (bits a) (mbScatterBank l a))
    (interleave (bits (a+1)) (mbW l a))
  pos := mbInput_pos hl ha
  safe := concat_safe (stable_safe (mbRank_ready l a)) (stable_safe (mbPlace_ready l a))
  ready := by
    rw [mbScatterCost,← Nat.add_assoc]
    exact join_safe (interleave_safe (stable_ranges (stable_before (mbPlace_ready l a))).1)
      (interleave_safe (lift_bank (mbW_ready l a) ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))

theorem mbScatter_run (hl : 0<l) (ha : 2≤a)
    (y : TensorBundle.Data l a) (u : TensorBundle.RowWord l a) :
    ComputesBits (mbScatter hl ha) (mbRow y u) (mbRow (mbUndo y u) u) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Joiner Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One-call uniform circuit with a common wire bound -/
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

abbrev joinerExtra (n d q a N : ℕ) :=
  cosetFrontWidth n d q + cosetMiddleWidth n d a + N

abbrev joinerWidth (n d q a N : ℕ) := SchurCode.wires n d + joinerExtra n d q a N

theorem joinerIn (n d q a N : ℕ) : SchurCode.wires n d ≤ joinerWidth n d q a N := by sorry

theorem joinerFront (n d q a N : ℕ) : cosetFrontWidth n d q ≤ joinerWidth n d q a N := by sorry

theorem joinerMiddle (n d q a N : ℕ) : cosetMiddleWidth n d a ≤ joinerWidth n d q a N := by sorry

theorem joinerBack (n d q a N : ℕ) : N ≤ joinerWidth n d q a N := by sorry

/-- The Fourier circuit appears once, acting on the suffix of the middle register. -/
def joiner (n d q : ℕ) {a N : ℕ} (F : Circuit (W n+a)) (C : Circuit N) :
    Circuit (joinerWidth n d q a N) :=
  widen (joinerFront n d q a N) (cosetFront n d q) ++
  widen (joinerMiddle n d q a N) (cosetMiddle d F) ++
  widen (joinerBack n d q a N) (dagger C)

theorem joiner_length (n d q : ℕ) {a N : ℕ} (F : Circuit (W n+a)) (C : Circuit N) :
    (joiner n d q F C).length = (cosetFront n d q).length + F.length + C.length := by sorry

theorem joinerExtra_fast (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N') :
    Fast (fun i => joinerExtra (n' i) (d' i) (q' i) (a' i) (N' i)) := by sorry

theorem joinerWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N') :
    Fast (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i)) := by sorry

theorem joiner_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => joiner (n' i) (d' i) (q' i) (F i) (C i)) := by sorry

theorem joiner_reverse_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => dagger (joiner (n' i) (d' i) (q' i) (F i) (C i))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean blocks of the forward wave and its inverse -/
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

open SmallBatch (clear clear_iff tail)

theorem pcVacant (b : Bits n) :
    vacancy n N (Reach.zeroFill N b) = true := by sorry

theorem pcProject_fixed (b : Bits n) :
    tagProject n N (basisPad N b) = basisPad N b := by sorry

theorem pcProject_ext (h : n≤N) (z y : Space N)
    (hy : tagProject n N y = y)
    (he : ∀ b : Bits n, ⟪basisPad N b,z⟫_ℂ = ⟪basisPad N b,y⟫_ℂ) :
    tagProject n N z = y := by sorry

theorem pcForward (x : BitVec w) (p : ℕ) :
    tagProject (w+1) (pcRoom w p) (run (pcWave w p) (basisPad (pcRoom w p) (code x))) =
      ∑ f : Bool, (pcRate x f p:ℂ) • basisPad (pcRoom w p) (pcLabel x f) := by sorry

theorem pcReverse (x : BitVec w) (f : Bool) (p : ℕ) :
    tagProject w (pcRoom w p) ((run (pcWave w p)).symm (basisPad (pcRoom w p) (pcLabel x f))) =
      (pcRate x f p:ℂ) • basisPad (pcRoom w p) (code x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Inputs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Scaling the two input coordinates by the retained real amplitude and retrieving the retained complex factor. -/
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

def scaleInput (n b p : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  (BinaryMap.slice (width_pos p) _ (s_room n b p)).pair (constant (lengthIn n b p) p 0)

def gainInput (n b p : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  BinaryMap.slice (span_pos p) _ (g_room n b p)

def point (z : Input n b p) : C p :=
  cmul (LinearOccupationDAG.digits p z.1) (z.2.2.1,0)

def scaled (n b p : ℕ) : BinaryMap (lengthIn n b p) (span p) :=
  (timesC p).comp ((coords n b p).pair (scaleInput n b p))

theorem scaleInput_run (z : Input n b p) :
    ComputesBits (scaleInput n b p) (code z) (code (z.2.2.1,(0 : W p))) := by sorry

theorem gainInput_run (z : Input n b p) :
    ComputesBits (gainInput n b p) (code z) (code z.2.2.2) := by sorry

theorem scaled_run (z : Input n b p) :
    ComputesBits (scaled n b p) (code z) (code (point z)) := by sorry

theorem scaleInput_print (hn : Fast N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => scaleInput (N q) (B q) (P q)) := by sorry

theorem gainInput_print (hn : Fast N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => gainInput (N q) (B q) (P q)) := by sorry

theorem scaled_print (hn : Small N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => scaled (N q) (B q) (P q)) := by sorry

def scaledFee (p : ℕ) := digitFee p + digitFee p + 2 + (timesC p).count

theorem scaled_count (n b p : ℕ) : (scaled n b p).count = scaledFee p := by sorry

theorem scaled_cost : IsPolynomial scaledFee := by sorry

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two directions of the reversible three-step rotation -/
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
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

abbrev planeWidth (n q : ℕ) := size n q + size n q
abbrev regWidth (n p q : ℕ) := size n p + planeWidth n q
def reg (x : Reg n p q) : Bits (regWidth n p q) :=
  join (block x.1) (join (block x.2.1) (block x.2.2))

theorem pl (hn : 0<n) (hq : 0<q) : 0<planeWidth n q := by sorry

theorem pf (hf : Fast f) (hh : Fast h) : Fast (fun a => planeWidth (f a) (h a)) := by sorry

theorem rf (hf : Fast f) (hp : Fast u) (hh : Fast h) :
    Fast (fun a => regWidth (f a) (u a) (h a)) := by sorry

def pushMap (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    BinaryMap (regWidth n w q) (regWidth n w q) :=
  let C := BinaryMap.fst (sz hn hw) (planeWidth n q)
  let Z := BinaryMap.snd (size n w) (pl hn hq)
  let I := (BinaryMap.fst (sz hn hq) (size n q)).comp Z
  let J := (BinaryMap.snd (size n q) (sz hn hq)).comp Z
  let D := (vector .diff hn hq).comp (J.pair ((shift F hn hw hq hb t).comp (C.pair I)))
  C.pair (D.pair I)

theorem pushMap_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (x : Reg n w q) :
    ComputesBits (pushMap F hn hw hq hb t) (reg x) (reg (push w b t x)) := by sorry

def pullMap (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    BinaryMap (regWidth n w q) (regWidth n w q) :=
  let C := BinaryMap.fst (sz hn hw) (planeWidth n q)
  let Z := BinaryMap.snd (size n w) (pl hn hq)
  let I := (BinaryMap.fst (sz hn hq) (size n q)).comp Z
  let J := (BinaryMap.snd (size n q) (sz hn hq)).comp Z
  let D := (vector .plus hn hq).comp (I.pair ((shift F hn hw hq hb t).comp (C.pair J)))
  C.pair (J.pair D)

theorem pullMap_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (x : Reg n w q) :
    ComputesBits (pullMap F hn hw hq hb t) (reg x) (reg (pull w b t x)) := by sorry

theorem pushMap_print (F : Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    WordPrinted (fun a => pushMap F (hn a) (hw a) (hq a) (hb a) t) := by sorry

def pushTriple (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pushMap F hn hw hq hb false
  let B := pushMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pushTriple_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    ComputesBits (pushTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q) x)) := by sorry

theorem pullMap_print (F : Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    WordPrinted (fun a => pullMap F (hn a) (hw a) (hq a) (hb a) t) := by sorry

def pullTriple (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pullMap F hn hw hq hb false
  let B := pullMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pullTriple_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    ComputesBits (pullTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q).symm x)) := by sorry

end FourierSchur.MainHorner

end
end

-- Main Shear End Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Combined physical basis with explicit real and imaginary row-major coefficients -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd
open Model Control GridFlagAux Finset
open NandCompiler (join ket zeros clean_ket)
open MainHorner (block)
open ShearGatesWords (Block)
open ShearGatesReference (Levels)
open ShearGatesTensor (Joint)
open ShearEndAction ShearEndUnitary
open ShearEndJoint (State)
open scoped Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p l κ t a : ℕ}

def encode (κ t a : ℕ) (v : State R n p l) : Joint R (widthAll n p κ t + a) :=
  registered κ t a (cutoff n l) (fun _ _ => (1:ℂ)) (fun r h => coefs n l (v r h))

theorem register_sum (κ t : ℕ) (s : Finset (Levels n)) (x : Block n p → Levels n → ℂ) :
    register κ t s (fun _ => 1) x =
      ∑ h, branch (block h) (start κ t s (x h)) := by sorry

theorem start_sum (κ t : ℕ) (x : Occupation n l) :
    start κ t (cutoff n l) (coefs n l x) =
      ∑ u : ↥(cutoff n l), x u • ket (join (zeros (N (modes n) κ+t))
        (MainCount.label (label u.val))) := by sorry

omit [Fintype R] in
theorem encode_eq_sum (κ t a : ℕ) (v : State R n p l) (r : R) :
    encode κ t a v r = ∑ h, ∑ u : ↥(cutoff n l), v r h u • ket (join
      (join (join (zeros (N (modes n) κ+t)) (MainCount.label (label u.val)))
        (MainHorner.block h)) (zeros a)) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear End Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Forward and backward comparison of the packed finite shear with the ideal action -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Matrix CountLayout NandCompiler Finset
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift recover sandwich)
open ShearEndAction ShearEndLayout
open ShearEndEncoder (threshold threshold_bound)
open ShearEndCircuit (transfer output norm_transfer formula)
open scoped Matrix.Norms.L2Operator Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p κ l a t u : ℕ} {A c L : ℝ}

omit [Fintype R] in
theorem pullback (μ : R → Block n p → ℂ) (x : R → Block n p → Coeff n)
    (U : Block n p → Mat n) (hu : ∀ r h, μ r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ) :
    prepared (2*κ) (cutoff n l) μ (output l U x) =
      transformed (2*κ) (cutoff n l) μ x U := by sorry

def Applied (F : Block n p → Mat n) (S : Circuit (widthAll n p κ t + a)) : Prop :=
  ∀ v : Space (regSize n p (2*κ)), run S (embed (activeLayout n p κ t a) v) =
    embed (activeLayout n p κ t a) (quantum (bitPerm F (2*κ)) v)

theorem staged_error {F : Block n p → Mat n} {S : Circuit (widthAll n p κ t + a)}
    (hS : Applied (κ:=κ) (a:=a) (t:=t) F S)
    (v w : R → Space (regSize n p (2*κ))) :
    ‖lift S (staged n p κ t a v) - staged n p κ t a w‖^2 =
      ∑ r, ‖quantum (bitPerm F (2*κ)) (v r) - w r‖^2 := by sorry

theorem simulate (hn : 1 ≤ n) (hl : l ≤ n^2) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hk : threshold A c * L ≤ (κ:ℝ))
    {F U : Block n p → Mat n}
    (J : Circuit (SumWidth n κ t))
    (hJ : Tested (κ:=κ) (t:=t) (cutoff n l) (Real.exp (-A*L)/5) J)
    (S : Circuit (widthAll n p κ t + a)) (hS : Applied (κ:=κ) (a:=a) (t:=t) F S)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Coeff n)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ j ∈ cutoff n l, ‖x r h j‖^2 = 1)
    (hu : ∀ r h, μ r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, μ r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^(2*κ)) ^ 2) :
    ‖lift (sandwich (prepareGate n p κ t a J) S) (registered κ t a (cutoff n l) μ x) -
      registered κ t a (cutoff n l) μ (output l U x)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Inlet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Padding and loading both factors into the uniform multiplication network -/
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

def inlet (n N : ℕ) (hM : 0<M) (hp : 0<p) (hw : 0<w) :
    BinaryMap (span n p) (M*w) :=
  BinaryMap.tab (fun i => padCell n hp hw (row N i) (col N i)) 2
    (fun _ => le_rfl) hM

def start (M N w : ℕ) (X : Words n p) : Bank M w :=
  fun i => extendCell w X (row N i.val) (col N i.val)

theorem inlet_run (N : ℕ) (hM : 0<M) (hp : 0<p) (hw : 0<w) (X : Words n p) :
    ComputesBits (inlet n N hM hp hw) (table X) (frame (start M N w X)) := by sorry

theorem start_view {N : ℕ} (hM : 0<M) (h : N^2 ≤ M) (X : Words n p) :
    view hM N 0 (start M N w X) = ModularProduct.extend N w X := by sorry

theorem span_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => span (f q) (e q)) := by sorry

theorem inlet_print (hf : Fast f) (hl : Fast l) (hh : Fast h)
    (he : Fast e) (hg : Fast g) (hM : ∀ q, 0<h q) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => inlet (f q) (l q) (hM q) (hp q) (hw q)) := by sorry

def scaledMap (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ)
    (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    BinaryMap (span n p + span n p) (R^k*w) :=
  let S := inlet n (v^k) (lanes hR k) hp hw
  let h := Nat.mul_pos hn (Nat.mul_pos hn hp)
  (passes hR hv a b c k hw).comp
    ((S.comp (BinaryMap.fst h (span n p))).pair (S.comp (BinaryMap.snd (span n p) h)))

def scaledResult (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k w : ℕ)
    (x : Inputs n p) :=
  above hR hv a b c k (start (R^k) (v^k) w x.1) (start (R^k) (v^k) w x.2) k

theorem scaledMap_run (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (k : ℕ)
    (hn : 0<n) (hp : 0<p) (hw : 0<w) (x : Inputs n p) :
    ComputesBits (scaledMap hR hv a b c k hn hp hw) (join (table x.1) (table x.2))
      (frame (scaledResult hR hv a b c k w x)) := by sorry

theorem scaledMap_print (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (hl : Small l)
    (hf : Fast f) (he : Fast e) (hg : Small g)
    (hn : ∀ q, 0<f q) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => scaledMap hR hv a b c (l q) (hn q) (hp q) (hw q)) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Collect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing every source contribution to one target slot -/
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

def empty (L : ℕ) :=
  (positiveFlag (frame L) false).pair (((readTick L).comp (current L)).pair
    (positiveZeros (frame L) (powers_pos L)))

theorem empty_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (empty L) (inputBits z q) (positiveSlotBits (positiveEmpty z)) := by sorry

def roll (L t i : ℕ) :=
  let u := BinaryMap.fst (frame_pos L) (positiveSlotWidth L)
  let v := BinaryMap.snd (frame L) (slot_pos L)
  (merge L).comp (((hitOne L t i).comp u).pair (((source L i).comp u).pair v))

theorem roll_run (z : SiteInfo L) (q : SlotState L) (t i : Fin (positiveCodes L)) (y : PositiveSlot L) :
    ComputesBits (roll L t.val i.val) (join (inputBits z q) (positiveSlotBits y))
      (positiveSlotBits (positiveMerge (CBuildScan.hit L (q,z) (positiveCode t) (positiveCode i))
        (q (positiveCode i)) y)) := by sorry

theorem count_comp (P : BinaryMap n m) (Q : BinaryMap m k) :
    (Q.comp P).count=P.count+Q.count := by sorry

theorem count_pair (P : BinaryMap n m) (Q : BinaryMap n k) :
    (P.pair Q).count=P.count+Q.count := by sorry

theorem count_choice (A : BinaryMap n 1) (P Q : BinaryMap n m) :
    (positiveChoose A P Q).count=A.count+(P.count+Q.count)+4*m := by sorry

theorem count_at (hm : 0<m) (ht : 0<t) (i : ℕ) :
    (positiveAt hm ht i).count=0 := by sorry

theorem count_bit (hn : 0<n) (i : ℕ) : (bitRead hn i).count=0 := by sorry

theorem count_flag (n : ℕ) (b : Bool) : (positiveFlag n b).count=2 := by sorry

theorem count_tileBit (L i t : ℕ) :
    ((bitRead (codes_pos L) t).comp (routeOne L i)).count=0+0+positiveCellFee L true+0 := by sorry

theorem roll_count (L t i : ℕ) : (roll L t i).count=(roll L 0 0).count := by sorry

def collect (L t : ℕ) := positiveLoop (empty L) (roll L t) (positiveCodes L)
  (fun i => by rw [roll_count L t i,roll_count L t 0])

theorem collect_run (z : SiteInfo L) (q : SlotState L) (t : Fin (positiveCodes L)) :
    ComputesBits (collect L t.val) (inputBits z q)
      (positiveSlotBits (positiveAccum q z (positiveCode t) (positiveCodes L))) := by sorry

theorem empty_print (hf : Fast f) : BinaryPrinted (fun q => empty (f q)) := by sorry

theorem roll_print (hf : Fast f) (ht : Fast g) (hi : Fast h) :
    BinaryPrinted (fun q => roll (f q) (g q) (h q)) := by sorry

theorem collect_print (hf : Fast f) (ht : Fast g) :
    BinaryPrinted (fun q => collect (f q) (g q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Advance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete forward correction, selected by the actual retained bit -/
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

def psAdvanceInput (r w : ℕ) := psJoint r w+1
def psAdvanceAt (r w : ℕ) := psAdvanceInput r w+2+psChooseFee r w

def psAdvanceMap (hr : 0<r) (w : ℕ) :
    BinaryMap ((pmWidth r w+psSiteWidth r w)+1) (pmWidth r w) where
  count := 2+(psChooseFee r w+pmCFee r w)
  rows := concatAt 2 firstPair
    (concatAt (psChooseFee r w)
      (psChoose (psAdvanceInput r w+2) (psJoint r w) r w (pmInput r w 4) (pmInput r w 3))
      (pmCombine (psAdvanceAt r w) (psAdvanceInput r w) r w
        (psChosen (psAdvanceInput r w+2) r w) (pmInput r w 0) (pmInput r w 5) (pmInput r w 6)))
  out := pmWrite r w (pmCBank (psAdvanceAt r w) r w)
  pos := pmWidth_pos hr _
  safe := by
    have ha : psJoint r w < psAdvanceInput r w+2 := by unfold psAdvanceInput; omega
    have hb := Nat.le_add_right (psAdvanceInput r w+2) (psChooseFee r w)
    have hc := ha.le.trans hb
    exact concat_safe (firstPair_safe _)
      (concat_safe (psChoose_safe ha (psJoint_safe (by decide) ha.le) (psJoint_safe (by decide) ha.le))
        (pmCombine_safe hb (psChoose_before _ _ _) (psJoint_safe (by decide) hc)
          (psJoint_safe (by decide) hc) (psJoint_safe (by decide) hc)))
  ready := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact pmWrite_safe (pmCombine_before _ _ _)

theorem psAdvanceMap_run (hr : 0<r) (Q : psBand m r w) (j : Fin m) (V : psM r w) (f : Bool) :
    ComputesBits (psAdvanceMap hr w)
      (join (join (pmBits V) (psSite Q j)) (fun _ : Fin 1 => f))
      (pmBits (psAdvance Q j V f)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Retained registers through each refining insertion -/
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

open LabelConversion (Packed Tableau)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}

def rfWord (n w : ℕ) (V : ℕ → ℕ) : Bits (n*w) :=
  code (Packed.mk (fun j : Fin n => BitVec.ofNat w (V j.val)))

def rfPrefixSpan (n d : ℕ) := compactCellsSize n d+n*(bits n)

def rfHistory (k : ℕ) (T : SYT μ) (i : ℕ) :=
  if h : i<n ∧ i<k then rfIndex (T.val.symm ⟨i,h.1⟩) else 0

def rfPrefixBits (J : Tableau n d) (k : ℕ) (T : SYT J.1) : Bits (rfPrefixSpan n d) :=
  join (decodeData J) (rfWord n (bits n) (rfHistory k T))

theorem rfPrefixSpan_fast {f g : ℕ → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rfPrefixSpan (f q) (g q)) := by sorry

end FourierSchur.SmallUniform

end
end
