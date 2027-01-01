import FourierSchur.Uniformity.PositiveFixed
import FourierSchur.Uniformity.CosetMiddleCircuit
import FourierSchur.Uniformity.CosetBack

-- Small Uniform Chronology Positive Forward Site
section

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
    Fast (fun q => psJoint (f q) (e q)) := nplus (pmWidth_fast hf he) (psSiteWidth_fast hf he)

theorem psJoint_safe (hi : i<7) (hn : psJoint r w ≤ n) :
    PMReady n r (2*w+4) (pmInput r w i) := by
  apply pmInput_safe
  rw [pmBase_eq,← Nat.succ_mul]
  exact (Nat.mul_le_mul_right (pmWidth r w) hi).trans
    ((show 7*pmWidth r w ≤ psJoint r w by unfold psJoint psSiteWidth psDataWidth;omega).trans hn)

structure psJointRead (v : ℕ → Bool) (Q : psBand m r w) (j : Fin m) (V : psM r w) : Prop where
  prior : PMRead v (pmInput r w 0) V
  main : PMRead v (pmInput r w 1) (diag Q j none)
  right : PMRead v (pmInput r w 2) (psRight Q j)
  off : PMRead v (pmInput r w 3) (Q j).2.1
  on : PMRead v (pmInput r w 4) (Q j).2.2.1
  ahead : PMRead v (pmInput r w 5) (psAhead Q j)
  side : PMRead v (pmInput r w 6) (side Q true j)

theorem psJoint_read (hv : AtBits v 0 (join (pmBits V) (psSite Q j₀))) :
    psJointRead v Q j₀ V := by
  obtain ⟨ha,hb⟩ := at_join.mp hv
  obtain ⟨hc,hd⟩ := at_join.mp hb
  obtain ⟨he,hf⟩ := at_join.mp hd
  obtain ⟨hg,hh⟩ := at_join.mp hf
  obtain ⟨hi,hj⟩ := at_join.mp hh
  obtain ⟨hk,hl⟩ := at_join.mp hj
  exact ⟨pmPorts_read ha,pmPorts_read hc,pmPorts_read he,pmPorts_read hg,pmPorts_read hi,
    pmPorts_read hk,pmPorts_read hl⟩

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
      (code (psCurrent Q j L a b V)) := by
  intro v hv hh
  have hs := psJoint_read hv
  obtain ⟨ha,hb⟩ := concat_run hh
  exact stores_code.mp (pmAnswer_run (diag Q j none,V,psRight Q j) L a b (firstPair_run ha)
    hs.main hs.prior hs.right hb)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Judge TM
section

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
    Fast (fun q => rfCountBase (l q) (e q) (n' q)) :=
  nplus hl (nprod (eUnit_fast rfLook he) hn)

theorem rfRoundBase_fast (hl : Fast l) (he : Fast e) (hn : Fast n') :
    Fast (fun q => rfRoundBase (l q) (e q) (n' q)) :=
  nplus (rfCountBase_fast hl he hn) (nprod (eUnit_fast rfPop he) hn)

theorem rfFinal_fast (hl : Fast l) (he : Fast e) (hn : Fast n') :
    Fast (fun q => rfFinal (l q) (e q) (n' q)) :=
  nplus (rfRoundBase_fast hl he hn) (nprod (rfUnit_fast he) hn)

theorem rfMeterFee_fast (hn : Fast n') (he : Fast e) :
    Fast (fun q => rfMeterFee (n' q) (e q)) :=
  nplus (nprod (eUnit_fast rfLook he) hn)
    (nplus (nprod (eUnit_fast rfPop he) hn) (nprod (rfUnit_fast he) hn))

theorem rfProbe_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hn : Fast n') :
    TableBits (fun q => rfProbe (l q) (f q) (e q) (n' q)) :=
  ePort_fast rfLook hl hf he hn

theorem rfMeter_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hn : Fast n') (hg : Fast g)
    (hb : ∀ {i}, Fast i → TableBits (fun q => B q (i q))) (hs : TableBits S) :
    TableRows (fun q => rfMeter (l q) (f q) (e q) (n' q) (g q) (B q) (S q)) := by
  have hA {i : ℕ → ℕ} (hi : Fast i) (r : RfArg) :
      TableBits (fun q => rfRead (f q) (B q) (S q) (i q) r) := by
    cases r
    · exact hb hi
    · exact hs
    · exact fixedWord_fast hf hi
  have hc := rfCountBase_fast hl he hn
  have hr := rfRoundBase_fast hl he hn
  intro j hj
  exact concat_fast (nprod (eUnit_fast rfLook he) hn) (eRows_fast rfLook hl hf he hA)
    (concat_fast (nprod (eUnit_fast rfPop he) hn) (eRows_fast rfPop hc hf he hA)
      (rfRows_fast hr hf he hg hb (rfProbe_fast hl hf he hn))) hj

variable {J F : ℕ → ℕ → ℕ}

theorem rfExamFields_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : Fast n') (hg : Fast g) (hp : Fast p') (hj : TableBits J)
    (ht : TableBits T) (hF : TableBits F) (r : RfExam) :
    TableBits (fun q => rfExamFields (l q) (f q) (e q) (n' q) (g q) (p' q) (J q) (T q) (F q) r) := by
  cases r
  · exact rfProbe_fast hl hf he hn
  · exact rfPort_fast (rfRoundBase_fast hl he hn) hf he hg hn
  · exact ePort_fast rfPop (rfCountBase_fast hl he hn) hf he hn
  · exact powerWord_fast hf hg
  · exact hj
  · exact ht
  · exact powerWord_fast hf hp
  · exact hF

theorem rfTestRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hn : Fast n') (hg : Fast g) (hp : Fast p')
    (hb : ∀ {i}, Fast i → TableBits (fun q => B q (i q))) (hs : TableBits S)
    (hj : TableBits J) (ht : TableBits T) (hF : TableBits F) :
    TableRows (fun q => rfTestRows (l q) (f q) (e q) (n' q) (g q) (p' q)
      (B q) (S q) (J q) (T q) (F q)) := by
  intro j h
  exact concat_fast (rfMeterFee_fast hn he) (rfMeter_fast hl hf he hn hg hb hs)
    (exprRows_fast rfFlag (rfFinal_fast hl he hn) hf he
      (rfExamFields_fast hl hf he hn hg hp hj ht hF)) h

end FourierSchur.SmallUniform

end
end

-- Main Bundle Stable
section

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

theorem mbInput_pos (hl : 0<l) (ha : 2≤a) : 0<mbInput l a :=
  Nat.add_pos_left (Nat.mul_pos hl (Nat.clog_pos (by decide) ha)) _

theorem mbRecover_ready (l a : ℕ) :
    ReadyRows (mbInput l a) (bits (a+1)) (bits a) l (mbW l a) (mbY a) :=
  ⟨mbW_ready l a,mbY_ready l a⟩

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
    ComputesBits (mbReturn hl ha) (mbRow y u) (mbRow (mbSorted y u) u) := by
  intro v hx h
  obtain ⟨hy,hu⟩ := mbRow_read hx
  have hv := (cosetSort_result hu (mbY_word hy) h).2.1
  have he : mbSorted y u = y ∘ Tuple.sort u := by
    rw [mbSorted,Coset.move,Coset.sorter,inv_inv]
  rw [he]
  exact (digitLetters_write (mbY_letter hv)).joined (digitLetters_write hu)

def mbPlace (l a : ℕ) := placeBank 0
  (rankSortBank (mbInput l a) l (bits (a+1)) (mbW l a))
def mbPass (l a : ℕ) := stableCost l (bits (a+1)) 0
def mbBase (l a : ℕ) := mbInput l a+mbPass l a
def mbScatterCost (l a : ℕ) := mbPass l a+stableCost l (bits (l+1)) (bits a)
def mbScatterBank (l a : ℕ) := stableBank (mbBase l a) l (bits (l+1)) (bits a)
  (mbPlace l a) (mbY a)

theorem mbRank_ready (l a : ℕ) :
    ReadyRows (mbInput l a) (bits (a+1)) 0 l (mbW l a) (mbW l a) :=
  letterRank_init (mbW_ready l a)

theorem mbPlace_ready (l a : ℕ) :
    ReadyRows (mbBase l a) (bits (l+1)) (bits a) l (mbPlace l a) (mbY a) :=
  ⟨(stable_ranges (stable_before (mbRank_ready l a))).2.1,
    lift_bank (mbY_ready l a) (Nat.le_add_right ..)⟩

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
    ComputesBits (mbScatter hl ha) (mbRow y u) (mbRow (mbUndo y u) u) := by
  intro v hx h
  obtain ⟨hy,hu⟩ := mbRow_read hx
  dsimp only [mbScatter,mbScatterCost] at h
  obtain ⟨hp,hs⟩ := concat_run h
  have hz : WordBank v (mbW l a) (fun _ : Fin l => (0:RoutingRecord.Word 0)) :=
    fun _ _ h => by omega
  have hr := (cosetSort_result hu hz hp).2.2
  have hv := (cosetRestore_result hr (mbY_word hy) hs).1
  have he : mbUndo y u = y ∘ (Tuple.sort u).symm := by
    rw [mbUndo,Coset.move,inv_inv]
    rfl
  rw [he]
  exact (digitLetters_write (mbY_letter hv)).joined (digitLetters_write hu)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Joiner Circuit
section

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

theorem joinerIn (n d q a N : ℕ) : SchurCode.wires n d ≤ joinerWidth n d q a N :=
  Nat.le_add_right ..
theorem joinerFront (n d q a N : ℕ) : cosetFrontWidth n d q ≤ joinerWidth n d q a N :=
  ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_left ..)
theorem joinerMiddle (n d q a N : ℕ) : cosetMiddleWidth n d a ≤ joinerWidth n d q a N :=
  ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_left ..)
theorem joinerBack (n d q a N : ℕ) : N ≤ joinerWidth n d q a N :=
  (Nat.le_add_left ..).trans (Nat.le_add_left ..)

/-- The Fourier circuit appears once, acting on the suffix of the middle register. -/
def joiner (n d q : ℕ) {a N : ℕ} (F : Circuit (W n+a)) (C : Circuit N) :
    Circuit (joinerWidth n d q a N) :=
  widen (joinerFront n d q a N) (cosetFront n d q) ++
  widen (joinerMiddle n d q a N) (cosetMiddle d F) ++
  widen (joinerBack n d q a N) (dagger C)

theorem joiner_length (n d q : ℕ) {a N : ℕ} (F : Circuit (W n+a)) (C : Circuit N) :
    (joiner n d q F C).length = (cosetFront n d q).length + F.length + C.length := by
  rw [joiner,List.length_append,List.length_append,widen_length,widen_length,widen_length,
    cosetMiddle_length,dagger_cost]

theorem joinerExtra_fast (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N') :
    Fast (fun i => joinerExtra (n' i) (d' i) (q' i) (a' i) (N' i)) :=
  nplus (nplus (cosetFrontWidth_fast hn hd hq) (cosetMiddleWidth_fast hn hd ha)) hN

theorem joinerWidth_fast (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N') :
    Fast (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i)) :=
  nplus (packetInWires_fast hn hd) (joinerExtra_fast hn hd hq ha hN)

theorem joiner_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => joiner (n' i) (d' i) (q' i) (F i) (C i)) := by
  have hw := joinerWidth_fast hn hd hq ha hN
  have h₁ := widen_uniform (cosetFront_print hn hd hq hn' hd') hw
    (fun _ => joinerFront _ _ _ _ _)
  have h₂ := widen_uniform (cosetMiddle_print (w':=a') hn hd hF) hw
    (fun _ => joinerMiddle _ _ _ _ _)
  have h₃ := widen_uniform (TMAdjoint.uniform_dagger hC) hw (fun _ => joinerBack _ _ _ _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) h₃

theorem joiner_reverse_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q') (ha : Fast a') (hN : Fast N')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => dagger (joiner (n' i) (d' i) (q' i) (F i) (C i))) :=
  TMAdjoint.uniform_dagger (joiner_print hn hd hq ha hN hn' hd' hF hC)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Projection
section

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
    vacancy n N (Reach.zeroFill N b) = true := by
  apply (clear_iff _ _).mpr
  intro i hi
  have hn : n ≤ i.val := (Finset.mem_filter.mp hi).2
  erw [Reach.zeroFill,dif_neg (Nat.not_lt_of_ge hn)]

theorem pcProject_fixed (b : Bits n) :
    tagProject n N (basisPad N b) = basisPad N b := by
  apply PiLp.ext
  intro x
  rw [tagProject_apply,basisPad,ket,EuclideanSpace.single,PiLp.single_apply]
  split_ifs with h he
  · rfl
  · rfl
  · subst x
    exact (h (pcVacant _)).elim
  · rfl

theorem pcProject_ext (h : n≤N) (z y : Space N)
    (hy : tagProject n N y = y)
    (he : ∀ b : Bits n, ⟪basisPad N b,z⟫_ℂ = ⟪basisPad N b,y⟫_ℂ) :
    tagProject n N z = y := by
  apply PiLp.ext
  intro x
  rw [tagProject_apply]
  split
  · rename_i hx
    have hu : x = @Reach.zeroFill n N (x ∘ Fin.castLE h) := by
      funext i
      by_cases hi : i.val<n
      · rw [Reach.zeroFill,dif_pos hi]
        rfl
      rw [Reach.zeroFill,dif_neg hi]
      exact (clear_iff _ _).mp hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_not_lt hi⟩)
    rw [hu]
    have hs := he (x ∘ Fin.castLE h)
    unfold basisPad at hs
    erw [ExactThree.ket_inner,ExactThree.ket_inner] at hs
    exact hs
  · rename_i hx
    rw [← hy,tagProject_apply,if_neg hx]

theorem pcForward (x : BitVec w) (p : ℕ) :
    tagProject (w+1) (pcRoom w p) (run (pcWave w p) (basisPad (pcRoom w p) (code x))) =
      ∑ f : Bool, (pcRate x f p:ℂ) • basisPad (pcRoom w p) (pcLabel x f) := by
  have h := (pcDataFit w p).le
  apply pcProject_ext h
  · simp only [map_sum,map_smul,pcProject_fixed]
  intro b
  obtain ⟨u,f,rfl⟩ := pcLabel_surj b
  rw [pcWave_entry]
  simp only [inner_sum,inner_smul_right,basisPad_delta h,pcLabel_eq]
  by_cases e : u=x <;> cases f <;> simp [e]

theorem pcReverse (x : BitVec w) (f : Bool) (p : ℕ) :
    tagProject w (pcRoom w p) ((run (pcWave w p)).symm (basisPad (pcRoom w p) (pcLabel x f))) =
      (pcRate x f p:ℂ) • basisPad (pcRoom w p) (code x) := by
  have h := (pcSrcFit w p).le
  apply pcProject_ext h
  · simp only [map_smul,pcProject_fixed]
  intro b
  obtain ⟨u,rfl⟩ := pcBits_surj b
  rw [← LinearIsometryEquiv.inner_map_eq_flip,← inner_conj_symm,pcWave_entry,inner_smul_right,
    basisPad_delta h]
  have hj : Function.Injective (@code (BitVec w) _) := BitCircuit.Encoding.inj
  by_cases e : x=u <;> simp [hj.eq_iff,e,eq_comm]

end FourierSchur.SmallUniform

end
end

-- Main Dag Inputs
section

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
    ComputesBits (scaleInput n b p) (code z) (code (z.2.2.1,(0 : W p))) := by
  apply assemble (p:=p)
  · intro v hv _
    exact reads_at (fields (z:=z) hv).2.2.2.1
  exact constant_run _ _

theorem gainInput_run (z : Input n b p) :
    ComputesBits (gainInput n b p) (code z) (code z.2.2.2) :=
  fun _ hv _ => reads_at (fields (z:=z) hv).2.2.2.2

theorem scaled_run (z : Input n b p) :
    ComputesBits (scaled n b p) (code z) (code (point z)) :=
  (timesC_run (LinearOccupationDAG.digits p z.1) (z.2.2.1,0)).comp
    ((coords_run z).pair (scaleInput_run z))

theorem scaleInput_print (hn : Fast N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => scaleInput (N q) (B q) (P q)) := by
  have hw := lengthIn_fast hn hb hp
  have hz : WordPrinted (fun q => BinaryMap.slice (width_pos (P q)) _
      (s_room (N q) (B q) (P q))) :=
    ⟨hw,(width_small hp).binary,BinaryPrinted.slice (fun _ => width_pos _)
      (fun _ => s_room _ _ _) (nplus (nplus hn hn) hb)⟩
  exact hz.pair (zero_print hw hp)

theorem gainInput_print (hn : Fast N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => gainInput (N q) (B q) (P q)) :=
  ⟨lengthIn_fast hn hb hp,span_fast hp,BinaryPrinted.slice (fun _ => span_pos _)
    (fun _ => g_room _ _ _) (nplus (nplus (nplus hn hn) hb) (width_small hp).binary)⟩

theorem scaled_print (hn : Small N) (hb : Fast B) (hp : Small P) :
    WordPrinted (fun q => scaled (N q) (B q) (P q)) :=
  (timesC_print hp).comp ((coords_print hn hb hp).pair (scaleInput_print hn.binary hb hp))

def scaledFee (p : ℕ) := digitFee p + digitFee p + 2 + (timesC p).count

theorem scaled_count (n b p : ℕ) : (scaled n b p).count = scaledFee p := rfl

theorem scaled_cost : IsPolynomial scaledFee :=
  ((digitFee_cost.add digitFee_cost).add (const 2)).add timesC_cost

end MainDag

end FourierSchur.SmallUniform

end
end

-- Main Horner Rotation
section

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

theorem pl (hn : 0<n) (hq : 0<q) : 0<planeWidth n q := Nat.add_pos_left (sz hn hq) _
theorem pf (hf : Fast f) (hh : Fast h) : Fast (fun a => planeWidth (f a) (h a)) :=
  nplus (zf hf hh) (zf hf hh)
theorem rf (hf : Fast f) (hp : Fast u) (hh : Fast h) :
    Fast (fun a => regWidth (f a) (u a) (h a)) :=
  nplus (zf hf hp) (pf hf hh)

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
    ComputesBits (pushMap F hn hw hq hb t) (reg x) (reg (push w b t x)) := by
  have C := ComputesBits.fst (sz hn hw) (block x.1) (join (block x.2.1) (block x.2.2))
  have Z := ComputesBits.snd (pl hn hq) (block x.1) (join (block x.2.1) (block x.2.2))
  have I := (ComputesBits.fst (sz hn hq) (block x.2.1) (block x.2.2)).comp Z
  have J := (ComputesBits.snd (sz hn hq) (block x.2.1) (block x.2.2)).comp Z
  have D := (diff_run hn hq x.2.2 (shiftWords w b t x.1 x.2.1)).comp
    (J.pair ((shift_run F hn hw hq hb t x.1 x.2.1).comp (C.pair I)))
  exact C.pair (D.pair I)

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
    ComputesBits (pullMap F hn hw hq hb t) (reg x) (reg (pull w b t x)) := by
  have C := ComputesBits.fst (sz hn hw) (block x.1) (join (block x.2.1) (block x.2.2))
  have Z := ComputesBits.snd (pl hn hq) (block x.1) (join (block x.2.1) (block x.2.2))
  have I := (ComputesBits.fst (sz hn hq) (block x.2.1) (block x.2.2)).comp Z
  have J := (ComputesBits.snd (sz hn hq) (block x.2.1) (block x.2.2)).comp Z
  have D := (plus_run hn hq x.2.1 (shiftWords w b t x.1 x.2.2)).comp
    (I.pair ((shift_run F hn hw hq hb t x.1 x.2.2).comp (C.pair J)))
  exact C.pair (J.pair D)

theorem pushMap_print (F : Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    WordPrinted (fun a => pushMap F (hn a) (hw a) (hq a) (hb a) t) := by
  have C := WordPrinted.fst (zf hf hg.binary) (pf hf hh) (fun a => sz (hn a) (hw a))
  have Z := WordPrinted.snd (zf hf hg.binary) (pf hf hh) (fun a => pl (hn a) (hq a))
  have I := (WordPrinted.fst (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a))).comp Z
  have J := (WordPrinted.snd (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a))).comp Z
  have D := (vector_print .diff hf hh hn hq).comp
    (J.pair ((shift_print F hf hg hh hl hn hw hq hb t).comp (C.pair I)))
  exact C.pair (D.pair I)

def pushTriple (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pushMap F hn hw hq hb false
  let B := pushMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pushTriple_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    ComputesBits (pushTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q) x)) := by
  rw [← ShearGatesPhysical.execute_eq hq hb]
  have h := pushMap_run F hn hw hq hb
  exact (h false _).comp ((h true _).comp (h false x))

theorem pullMap_print (F : Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    WordPrinted (fun a => pullMap F (hn a) (hw a) (hq a) (hb a) t) := by
  have C := WordPrinted.fst (zf hf hg.binary) (pf hf hh) (fun a => sz (hn a) (hw a))
  have Z := WordPrinted.snd (zf hf hg.binary) (pf hf hh) (fun a => pl (hn a) (hq a))
  have I := (WordPrinted.fst (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a))).comp Z
  have J := (WordPrinted.snd (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a))).comp Z
  have D := (vector_print .plus hf hh hn hq).comp
    (I.pair ((shift_print F hf hg hh hl hn hw hq hb t).comp (C.pair J)))
  exact C.pair (J.pair D)

def pullTriple (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pullMap F hn hw hq hb false
  let B := pullMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pullTriple_run (F : Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    ComputesBits (pullTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q).symm x)) := by
  rw [← ShearGatesPhysical.execute_eq hq hb]
  have h := pullMap_run F hn hw hq hb
  exact (h false _).comp ((h true _).comp (h false x))

end FourierSchur.MainHorner

end
end

-- Main Shear End Basis
section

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
      ∑ h, branch (block h) (start κ t s (x h)) := by
  apply (split (flat (SumWidth n κ t) (controlWidth n p))).injective
  apply PiLp.ext
  intro i
  obtain ⟨h,rfl⟩ := (controls n p).surjective i
  change split _ (register _ _ _ _ _) (block h) = split _ _ (block h)
  rw [read_register,one_smul,map_sum,WithLp.ofLp_sum,Finset.sum_apply,sum_eq_single h]
  · rw [branch_at,if_pos rfl]
  · intro j _ hne
    rw [branch_at,if_neg (fun he => hne (block_inj he.symm))]
  · simp

theorem start_sum (κ t : ℕ) (x : Occupation n l) :
    start κ t (cutoff n l) (coefs n l x) =
      ∑ u : ↥(cutoff n l), x u • ket (join (zeros (N (modes n) κ+t))
        (MainCount.label (label u.val))) := by
  rw [start,← Finset.sum_coe_sort]
  refine sum_congr rfl fun u _ => ?_
  rw [coefs_on]
  exact congrArg (x u • ·) (branch_ket _ _)

omit [Fintype R] in
theorem encode_eq_sum (κ t a : ℕ) (v : State R n p l) (r : R) :
    encode κ t a v r = ∑ h, ∑ u : ↥(cutoff n l), v r h u • ket (join
      (join (join (zeros (N (modes n) κ+t)) (MainCount.label (label u.val)))
        (MainHorner.block h)) (zeros a)) := by
  change clean _ a (register κ t (cutoff n l) (fun _ => 1) (fun h => coefs n l (v r h))) = _
  rw [register_sum,map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [start_sum,map_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul,map_smul,branch_ket,clean_ket]

end FourierSchur.MainShearEnd

end
end

-- Main Shear End Circuit
section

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
      transformed (2*κ) (cutoff n l) μ x U := by
  funext r
  unfold prepared transformed
  apply congrArg vector
  funext h j
  by_cases hz : μ r h = 0
  · simp [hz]
  · rw [output,formula (hu r h hz)]

def Applied (F : Block n p → Mat n) (S : Circuit (widthAll n p κ t + a)) : Prop :=
  ∀ v : Space (regSize n p (2*κ)), run S (embed (activeLayout n p κ t a) v) =
    embed (activeLayout n p κ t a) (quantum (bitPerm F (2*κ)) v)

theorem staged_error {F : Block n p → Mat n} {S : Circuit (widthAll n p κ t + a)}
    (hS : Applied (κ:=κ) (a:=a) (t:=t) F S)
    (v w : R → Space (regSize n p (2*κ))) :
    ‖lift S (staged n p κ t a v) - staged n p κ t a w‖^2 =
      ∑ r, ‖quantum (bitPerm F (2*κ)) (v r) - w r‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun r _ => ?_
  rw [PiLp.sub_apply]
  change ‖run S (embed (activeLayout n p κ t a) (v r)) -
    embed (activeLayout n p κ t a) (w r)‖ ^ 2 = _
  rw [hS (v r),← map_sub,LinearIsometry.norm_map]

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
      registered κ t a (cutoff n l) μ (output l U x)‖ ≤ Real.exp (-A*L) := by
  obtain ⟨hκ,_,hb⟩ := threshold_bound hL hk
  have hd : ∀ i ∈ cutoff n l, ∑ j, i j ≤ n^2 := fun i hi => (degree i hi).trans hl
  let δ := Real.exp (-A*L)/5
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hr := preparation (a:=a) hn _ hd J hJ hδ μ hμ x hx
  have hy : ∀ r h, μ r h ≠ 0 → ∑ i ∈ cutoff n l, ‖output l U x r h i‖^2 = 1 := by
    intro r h hz
    rw [output, norm_transfer, hx r h hz]
  have hs := preparation (a:=a) hn _ hd J hJ hδ μ hμ (output l U x) hy
  rw [pullback μ x U hu] at hs
  have htr : δ ≤ 2 * δ := by linarith
  refine (recover _ _ _ _ _ _ (δ:=δ) (hr.trans htr) (hs.trans htr) ?_).trans
    (by unfold δ; linarith)
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [staged_error hS]
  have he := reference (by omega) F U (cutoff n l) degree μ hμ x hx hu hf
  exact he.trans (ShearGatesDecay.exponential hn hl hL ha hb)

end FourierSchur.MainShearEnd

end
end

-- Main Shear Inlet
section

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
    ComputesBits (inlet n N hM hp hw) (table X) (frame (start M N w X)) :=
  ComputesBits.tab (D:=fun i => padCell n hp hw (row N i) (col N i)) (k:=2)
    (fun _ => le_rfl) hM (fun _ => padCell_run hp hw X _ _)

theorem start_view {N : ℕ} (hM : 0<M) (h : N^2 ≤ M) (X : Words n p) :
    view hM N 0 (start M N w X) = ModularProduct.extend N w X := by
  funext i j
  have hu : 1*N^2 ≤ M := by simpa only [one_mul] using h
  simp only [view,start,lookup hM (show 0<1 by decide) hu,row_eq,col_eq,extendCell,
    ModularProduct.extend]
  split_ifs <;> first | rfl | omega

theorem span_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => span (f q) (e q)) := nprod hf (nprod hf he)

theorem inlet_print (hf : Fast f) (hl : Fast l) (hh : Fast h)
    (he : Fast e) (hg : Fast g) (hM : ∀ q, 0<h q) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => inlet (f q) (l q) (hM q) (hp q) (hw q)) := by
  refine BinaryPrinted.tab (D:=fun q i => padCell (f q) (hp q) (hw q) (row (l q) i) (col (l q) i))
    (span_fast hf he) hg (fast_const 2) hh (fun _ _ => le_rfl) hM ?_
  have hx := TMPair.unpair.fst
  exact padCell_print (hf.comp hx) (he.comp hx)
    (fun q => hp q.unpair.1) (fun q => hw q.unpair.1)
    (row_fast (hl.comp hx) TMPair.unpair.snd) (col_fast (hl.comp hx) TMPair.unpair.snd)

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
      (frame (scaledResult hR hv a b c k w x)) := by
  have h := Nat.mul_pos hn (Nat.mul_pos hn hp)
  have ht := (inlet_run (v^k) (lanes hR k) hp hw x.1).comp
    (ComputesBits.fst h (table x.1) (table x.2))
  have hu := (inlet_run (v^k) (lanes hR k) hp hw x.2).comp
    (ComputesBits.snd h (table x.1) (table x.2))
  exact (passes_run hR hv a b c k hw _ _).comp (ht.pair hu)

theorem scaledMap_print (hR : 0<R) (hv : 0<v) (a b c : Fin R → ZMat v) (hl : Small l)
    (hf : Fast f) (he : Fast e) (hg : Small g)
    (hn : ∀ q, 0<f q) (hp : ∀ q, 0<e q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => scaledMap hR hv a b c (l q) (hn q) (hp q) (hw q)) := by
  have hi := power_fast (fast_const R) hl
  have hM := fun q => lanes hR (l q)
  have hz := fun q => Nat.mul_pos (hn q) (Nat.mul_pos (hn q) (hp q))
  have ht := inlet_print hf (power_fast (fast_const v) hl) hi he hg.binary hM hp hw
  have hh := span_fast hf he
  have ha := nplus hh hh
  have hb := nprod hi hg.binary
  have hd := (ht.comp (BinaryPrinted.fst hz _) ha hh).pair
    (ht.comp (BinaryPrinted.snd hh hz) ha hh) ha hb
  exact (passes_print hR hv a b c hl hg hw).comp hd ha (nplus hb hb)

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Collect
section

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
    ComputesBits (empty L) (inputBits z q) (positiveSlotBits (positiveEmpty z)) := by
  apply ComputesBits.pair (positiveFlag_run _ false)
  apply ComputesBits.pair ((readTick_run _).comp (current_run z q))
  apply positiveZeros_run
  intro i
  obtain ⟨⟨j,r⟩,rfl⟩ := (finProdFinEquiv : Deg L × Fin (positivePowerWidth L) ≃ Fin _).surjective i
  refine (SchurCode.pack_bit (fun a : Deg L => code ((positiveEmpty z).2.2 a)) j r).trans ?_
  change (0 : Power L).getLsbD r = false
  simp

def roll (L t i : ℕ) :=
  let u := BinaryMap.fst (frame_pos L) (positiveSlotWidth L)
  let v := BinaryMap.snd (frame L) (slot_pos L)
  (merge L).comp (((hitOne L t i).comp u).pair (((source L i).comp u).pair v))

theorem roll_run (z : SiteInfo L) (q : SlotState L) (t i : Fin (positiveCodes L)) (y : PositiveSlot L) :
    ComputesBits (roll L t.val i.val) (join (inputBits z q) (positiveSlotBits y))
      (positiveSlotBits (positiveMerge (CBuildScan.hit L (q,z) (positiveCode t) (positiveCode i))
        (q (positiveCode i)) y)) := by
  have hu := ComputesBits.fst (frame_pos L) (inputBits z q) (positiveSlotBits y)
  have hv := ComputesBits.snd (slot_pos L) (inputBits z q) (positiveSlotBits y)
  exact (merge_run _ _ _).comp (((hitOne_run z q t i).comp hu).pair
    (((source_run z q i).comp hu).pair hv))

theorem count_comp (P : BinaryMap n m) (Q : BinaryMap m k) :
    (Q.comp P).count=P.count+Q.count := rfl

theorem count_pair (P : BinaryMap n m) (Q : BinaryMap n k) :
    (P.pair Q).count=P.count+Q.count := rfl

theorem count_choice (A : BinaryMap n 1) (P Q : BinaryMap n m) :
    (positiveChoose A P Q).count=A.count+(P.count+Q.count)+4*m := rfl

theorem count_at (hm : 0<m) (ht : 0<t) (i : ℕ) :
    (positiveAt hm ht i).count=0 := rfl

theorem count_bit (hn : 0<n) (i : ℕ) : (bitRead hn i).count=0 := rfl

theorem count_flag (n : ℕ) (b : Bool) : (positiveFlag n b).count=2 := rfl

theorem count_tileBit (L i t : ℕ) :
    ((bitRead (codes_pos L) t).comp (routeOne L i)).count=0+0+positiveCellFee L true+0 := rfl

theorem roll_count (L t i : ℕ) : (roll L t i).count=(roll L 0 0).count := by
  simp only [roll,hitOne,positiveAnd,source,count_tileBit,count_comp,count_pair,count_choice,count_at]

def collect (L t : ℕ) := positiveLoop (empty L) (roll L t) (positiveCodes L)
  (fun i => by rw [roll_count L t i,roll_count L t 0])

theorem collect_run (z : SiteInfo L) (q : SlotState L) (t : Fin (positiveCodes L)) :
    ComputesBits (collect L t.val) (inputBits z q)
      (positiveSlotBits (positiveAccum q z (positiveCode t) (positiveCodes L))) := by
  refine positiveLoop_run (u':=fun j => positiveSlotBits (positiveAccum q z (positiveCode t) j))
    (empty_run z q) ?_ _
  intro i hi
  rw [positiveAccum,positiveSlot_eq (L:=L) ⟨i,hi⟩]
  exact roll_run z q t ⟨i,hi⟩ _

theorem empty_print (hf : Fast f) : BinaryPrinted (fun q => empty (f q)) := by
  have hu := frame_fast hf
  exact (positiveFlag_print hu false).pair
    (((readTick_print f).comp (current_print f) hu (site_fast hf)).pair
      (positiveZeros_print hu (fun _ => powers_pos _)) hu (tick_fast hf)) hu (fast_const 1)

theorem roll_print (hf : Fast f) (ht : Fast g) (hi : Fast h) :
    BinaryPrinted (fun q => roll (f q) (g q) (h q)) := by
  have hu := frame_fast hf
  have hs := slot_fast hf
  have hh := nplus hu hs
  have hx := BinaryPrinted.fst (fun q => frame_pos (f q)) (fun q => positiveSlotWidth (f q))
  have hy := BinaryPrinted.snd hu (fun q => slot_pos (f q))
  exact (merge_print hf).comp (((hitOne_print hf ht hi).comp hx hh hu).pair
    (((source_print hf hi).comp hx hh hu).pair hy hh hs) hh (fast_const 1))
    hh (nplus (fast_const 1) (nplus hs hs))

theorem collect_print (hf : Fast f) (ht : Fast g) :
    BinaryPrinted (fun q => collect (f q) (g q)) := by
  apply positiveLoop_print (frame_fast hf) (slot_fast hf) (positiveCodes_fast hf) (empty_print hf)
  intro a b ha hb
  exact roll_print (hf.comp ha) (ht.comp ha) hb

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Advance
section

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
      (pmBits (psAdvance Q j V f)) := by
  intro v hv hh
  obtain ⟨hs,hf⟩ := at_join.mp hv
  have hu := psJoint_read hs
  have ht : v (psJoint r w) = f := by
    have hhf := hf 0
    change v (0+psJoint r w+0) = f at hhf
    rwa [Nat.add_zero,Nat.zero_add] at hhf
  obtain ⟨ha,hb⟩ := concat_run hh
  obtain ⟨hc,hd⟩ := concat_run hb
  have he := psChoose_run Q j ht hu.on hu.off hc
  exact pmWrite_read (pmCombine_run (diag Q j (some f),V,psAhead Q j,side Q true j) hr
    (firstPair_run ha) he hu.prior hu.ahead hu.side hd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Address
section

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
    Fast (fun q => rfPrefixSpan (f q) (g q)) :=
  nplus (compactCellsSize_fast hf hg) (nprod hf (bits_small.binary.comp hf))
end FourierSchur.SmallUniform

end
end
