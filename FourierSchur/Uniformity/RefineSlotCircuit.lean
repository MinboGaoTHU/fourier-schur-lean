import FourierSchur.CircuitAssembly.StablePrint
import FourierSchur.Uniformity.RefinementMap
import FourierSchur.Uniformity.PositiveScanIter
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Uniformity.PositiveForwardSite
import FourierSchur.MatrixMultiplication.Restore

-- Small Uniform Chronology Refine Slot Circuit
section

/-! # Uniform-width reversible relocation of the next refinement index -/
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

theorem rfSwap_pos (hn : 0<n) (d w : ℕ) : 0 < rfSwapSpan n d w := by
  have := prefix_positive hn
  unfold rfSwapSpan
  omega

def rfSwapWidth (n d w : ℕ) := rfSwapSpan n d w + rfSwapSpan n d w + 3

theorem rfSwap_room (n d w : ℕ) :
    rfSwapSpan n d w + rfSwapSpan n d w + 2 < rfSwapWidth n d w := by unfold rfSwapWidth;omega

theorem rfSwap_fit (n d w : ℕ) : rfPrefixSpan n d + (n*w+bits n) ≤ rfSwapWidth n d w := by
  unfold rfSwapWidth rfSwapSpan
  omega

def rfSwapWord (n d w k : ℕ) (hk : k<n) : Circuit (rfSwapWidth n d w) :=
  let h := rfSwap_pos (Nat.zero_lt_of_lt hk) d w
  wireBridge (tapRule (rfSwap_safe n d w k hk)) (tapRule (rfSwap_safe n d w k hk))
    h h (rfSwap_room n d w)

theorem rfSwapWord_run (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    run (rfSwapWord n d w k hk) (basisPad (rfSwapWidth n d w) (join x y)) =
    basisPad (rfSwapWidth n d w) (join (rfMasked n d k x) (join y (rfSelected n d k x))) := by
  rw [← basisPad_trailing _ (bits n),basisPad_assoc,basisPad_eq (rfSwap_fit n d w),
    basisPad_eq (rfSwap_fit n d w)]
  exact wireBridge_run _ _ _ _ _ (rfSwap_forward hk x y) (rfSwap_reverse hk x y)

theorem rfSwapWord_dagger (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    run (dagger (rfSwapWord n d w k hk))
      (basisPad (rfSwapWidth n d w) (join (rfMasked n d k x) (join y (rfSelected n d k x)))) =
    basisPad (rfSwapWidth n d w) (join x y) :=
  undo_action (rfSwapWord_run hk x y)

theorem rfSwapWord_fee (n d w k : ℕ) (hk : k<n) :
    (rfSwapWord n d w k hk).length ≤ 24*2+rfSwapSpan n d w+2*rfSwapSpan n d w :=
  (wireBridge_fee (tapRule (rfSwap_safe n d w k hk)) (tapRule (rfSwap_safe n d w k hk))
    (rfSwap_pos (Nat.zero_lt_of_lt hk) _ _) (rfSwap_pos (Nat.zero_lt_of_lt hk) _ _)
    (rfSwap_room _ _ _)).2

theorem rfSwapWord_bound (n d w k : ℕ) (hk : k<n) :
    rfSwapWidth n d w + (rfSwapWord n d w k hk).length ≤ 64*n*(bits d+bits n+w+1) := by
  have hx (j : ℕ) : n*SmallValid.bits j ≤ n*bits j :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Nat.le_succ j))
  have hx₁ := hx n
  have hx₂ := hx d
  have hb := Nat.mul_le_mul_right (bits n) (show 1≤n by omega)
  have he := rfSwapWord_fee n d w k hk
  simp only [rfSwapWidth,rfSwapSpan,rfPrefixSpan,compactCellsSize,gridRecordWidth,Nat.mul_add,
    Nat.mul_assoc,Nat.mul_one,Nat.one_mul] at *
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Keys
section

/-! # Matching row-major cell coordinates against the completed index history -/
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

theorem rtBound (i : Fin n) : i.val < 2^SmallValid.bits n :=
  i.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)

def rtPoint (x : Fin n × Fin n) : Word (rawStride n) :=
  ⟨field (SmallValid.bits n) x.2.val x.1.val,field_bound (rtBound _) (rtBound _)⟩

theorem rtPoint_numbered (x : Fin n × Fin n) : Numbered x (rtPoint x).val :=
  pair_numbered (fin_numbered x.1) (fin_numbered x.2) (rtBound x.1)

theorem rtPoint_inj : Function.Injective (rtPoint (n:=n)) := by
  intro x y h
  have he : x.1.val + 2^SmallValid.bits n * x.2.val =
      y.1.val + 2^SmallValid.bits n * y.2.val := congrArg Fin.val h
  have hp := congrArg (fun z => z % (2^SmallValid.bits n)) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (rtBound x.1),
    Nat.mod_eq_of_lt (rtBound y.1)] at hp
  rw [hp] at he
  exact Prod.ext (Fin.ext hp)
    (Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel he)))

def rtIndex (i : Fin n) : Word (bits n) :=
  ⟨i.val,i.isLt.trans_le ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n+1)))⟩

theorem rtIndex_inj : Function.Injective (rtIndex (n:=n)) :=
  fun _ _ h => Fin.ext (congrArg (fun u : Word (bits n) => u.val) h)

variable {μ : Shape n} {T : SYT μ} {J : Tableau n d}

def rtTab (T : SYT μ) : Queries (rawStride n) n := fun i => rtPoint (RefineCode.tab T i)

def rtRank (T : SYT μ) : Queries (bits n) n :=
  fun i => rtIndex ((rowMajor μ).symm (T.val.symm i))

def rtCells (μ : Shape n) : Queries (rawStride n) n :=
  fun i => rtPoint (rowMajor μ i).val

theorem rtCells_inj : Function.Injective (rtCells μ) :=
  fun _ _ h => (rowMajor μ).injective (Subtype.ext (rtPoint_inj h))

theorem rtHits (T : SYT μ) (i : Fin n) :
    ∃ j, rtIndex j = rtRank T i ∧ rtCells μ j = rtTab T i := by
  refine ⟨(rowMajor μ).symm (T.val.symm i),rfl,?_⟩
  simp only [rtCells,rtTab,RefineCode.tab,Equiv.apply_symm_apply]

theorem rtIndex_read (h : FixedPair v z) :
    WordBank v (fixedWord z) (rtIndex (n:=n)) :=
  fun i => fixedWord_run h i.val (bits n)

theorem rtCells_read (h : AtBits v 0 (decodeData J)) :
    WordBank v (cellPorts n d) (rtCells J.1) := by
  intro i
  have hh := packed_at (P:=Packed.mk (RefineCode.data J)) h i
  exact (reads_word (rtPoint_numbered _)).mp (read_parts hh).1

theorem rtTab_read (h : AtBits v c (decodeTab T)) :
    WordBank v (wordAt c (rawStride n)) (rtTab T) :=
  fun i => (reads_word (rtPoint_numbered (RefineCode.tab T i))).mp
    (packed_at (P:=Packed.mk (RefineCode.tab T)) h i)

theorem rtTab_write (h : WordBank v X (rtTab T)) :
    Reads v (interleave (rawStride n) X) (decodeTab T) :=
  reads_packed (x:=Packed.mk (RefineCode.tab T)) (Z:=X)
    (fun i => (reads_word (rtPoint_numbered (RefineCode.tab T i))).mpr (h i))

theorem rtRank_num (T : SYT μ) (i : Fin n) :
    (BitVec.ofNat (bits n) (rfHistory n T i.val)).toNat = (rtRank T i).val := by
  rw [BitVec.toNat_ofNat,rfHistory,dif_pos ⟨i.isLt,i.isLt⟩]
  exact Nat.mod_eq_of_lt (rtRank T i).isLt

theorem rtRank_read (h : AtBits v c (rfWord n (bits n) (rfHistory n T))) :
    WordBank v (wordAt c (bits n)) (rtRank T) := by
  intro i
  rw [← rtRank_num]
  exact stores_nat.mp (stores_code.mpr (packed_at
    (P:=Packed.mk (fun j : Fin n => BitVec.ofNat (bits n) (rfHistory n T j.val))) h i))

theorem rtRank_write (h : WordBank v X (rtRank T)) :
    Reads v (interleave (bits n) X) (rfWord n (bits n) (rfHistory n T)) := by
  apply reads_packed (x:=Packed.mk (fun i : Fin n => BitVec.ofNat (bits n) (rfHistory n T i.val)))
    (Z:=X)
  intro i
  apply stores_code.mp
  apply stores_nat.mpr
  dsimp only
  rw [rtRank_num]
  exact h i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Map Run
section

/-! # Computing the actual phase bit from each complete sampler word -/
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
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

theorem rfWord_store (h : AtBits v z (rfWord n w V)) (hr : r<n) :
    Stores v (wordAt z w r) (BitVec.ofNat w (V r)) :=
  stores_code.mpr (packed_at (P:=Packed.mk (fun i : Fin n => BitVec.ofNat w (V i.val)))
    h ⟨r,hr⟩)

theorem rfCoin_store {l : ℕ} (hz : FixedPair v z) (hw : 0<w)
    (hx : AtBits v l (fun _ : Fin 1 => coin)) :
    Stores v (rfBus z 1 l) (BitVec.ofNat w (if coin then 1 else 0)) := by
  let x := BitVec.ofNat 1 (if coin then 1 else 0)
  have h : (fun _ : Fin 1 => coin)=code x := by
    funext i
    have : i=0 := Subsingleton.elim _ _
    subst i
    change coin=x.getLsbD 0
    dsimp only [x]
    cases coin <;> simp
  rw [h] at hx
  have e : x.toNat=(if coin then 1 else 0) := by
    dsimp only [x]
    cases coin <;> simp
  rw [←e]
  exact rfBus_read hz hx hw

theorem rfMap_run (hw : 0<rfWidth a b p) (hv : StripColumn n a V) :
    ComputesBits (rfMap n a p b hw) (sampleBits (rfWord n (rfWidth a b p) V) j₁ i₁ s₁ coin)
      (fun _ => rfBit V n b p i₁.val j₁.val s₁.val coin) := by
  rw [sampleBits_eq]
  intro v hx hr i
  obtain ⟨h₁,h₂⟩ := concat_run hr
  have hz := firstPair_run h₁
  obtain ⟨hb,hj⟩ := at_join.mp hx
  obtain ⟨hj,hi⟩ := at_join.mp hj
  obtain ⟨hi,hp⟩ := at_join.mp hi
  obtain ⟨hp,hf⟩ := at_join.mp hp
  rw [Nat.zero_add] at hj hi hp hf
  obtain ⟨_,ha,ht,_⟩ := rfWidth_large a b p
  exact rfTest_run hv hz i₁.isLt j₁.isLt s₁.isLt coin (fun r h => rfWord_store hb h)
    (rfBus_read hz hi ha) (rfBus_read hz hj ha) (rfBus_read hz hp ht)
    (rfCoin_store hz hw hf) h₂
end FourierSchur.SmallUniform

end
end

-- Main Bundle Words
section

/-! # Printed sliced-word arithmetic and Fin registers -/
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

def mbOp (op : WordOp) (hw : 0<w) : BinaryMap (w+w) w where
  count := 2+wordOpFee op w
  rows := concatAt 2 firstPair (wordOpRows op (w+w+2) (w+w) w id (fun i => w+i))
  out := wordOpPort op (w+w+2) (w+w) w
  pos := hw
  safe := concat_safe (firstPair_safe _) (wordOp_safe op hw le_rfl
    (fun _ hi => hi.trans_le ((Nat.le_add_right w w).trans (Nat.le_add_right ..)))
    ((seq_at w w).weaken (Nat.le_add_right ..)))
  ready := by rw [←Nat.add_assoc]; exact wordOp_before op w le_rfl

theorem mbOp_run (op : WordOp) (hw : 0<w) (i j : BitVec w) :
    ComputesBits (mbOp op hw) (join (code i) (code j)) (code (wordOpEval op i j)) := by
  intro v hx h
  obtain ⟨hx,hy⟩ := at_join.mp hx
  rw [Nat.zero_add] at hy
  obtain ⟨hz,ht⟩ := concat_run (show Runs _ (2+wordOpFee op w) _ v from h)
  exact stores_code.mp (wordOp_run op hw (firstPair_run hz)
    (stores_code.mpr (reads_seq hx)) (stores_code.mpr hy) ht)

theorem mbOp_print (op : WordOp) (hf : Fast f) (hw : ∀ q, 0<f q) :
    BinaryPrinted (fun q => mbOp op (hw q)) := by
  have hu := hf.comp TMPair.unpair.fst
  have hz := nplus hu hu
  have hk := nplus hz (fast_const 2)
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  exact ⟨nplus (fast_const 2) (wordOpFee_fast op hf),concat_fast (fast_const 2) firstPair_fast
    (wordOpRows_fast op hk hz hu hx (fun {_} hi => nplus hu hi)),wordOpPort_fast op hk hz hu⟩

def mbTap (n : ℕ) (hw : 0<w) (p : ℕ) : BinaryMap n w :=
  ⟨2,firstPair,positiveShift n n id p,hw,firstPair_safe n,
    positiveShift_safe (by omega) (fun _ hi => hi.trans_le (Nat.le_add_right ..)) _ _⟩

theorem mbTap_run (x : BitVec n) (hw : 0<w) (p : ℕ) :
    ComputesBits (mbTap n hw p) (code x) (code (BitVec.ofNat w (x.toNat / 2^p))) :=
  fun _ hx h => stores_code.mp (positiveShift_read (firstPair_run h)
    (stores_code.mpr (reads_seq hx)) p w)

theorem mbTap_print (hf : Fast f) (hw : ∀ q, 0<g q) (hp : Fast h) :
    BinaryPrinted (fun q => mbTap (f q) (hw q) (h q)) := by
  have hu := hf.comp TMPair.unpair.fst
  exact ⟨fast_const 2,firstPair_fast,beyond_fast (hp.comp TMPair.unpair.fst)
    (zeroHigh_fast hu hu (fun {_} hi => hi))⟩

theorem mbFin_code (x : Fin a) :
    code x = code (BitVec.ofNat (bits a) x.val) := by
  funext i
  rw [LabelConversion.code_fin]
  change x.val.testBit i.val = (BitVec.ofNat (bits a) x.val).getLsbD i.val
  rw [BitVec.getLsbD_ofNat,decide_eq_true (show i.val<bits a from i.isLt),Bool.true_and]

theorem mbLoad (x : Fin a) (hw : 0<w) :
    ComputesBits (mbTap (bits a) hw 0) (code x) (code (BitVec.ofNat w x.val)) := by
  rw [mbFin_code]
  have hx := x.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) a)
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,pow_zero,Nat.div_one] using
    mbTap_run (BitVec.ofNat (bits a) x.val) hw 0

theorem mbCrop (x : Fin a) (hw : x.val<2^w) (ha : 0<bits a) :
    ComputesBits (mbTap w ha 0) (code (BitVec.ofNat w x.val)) (code x) := by
  rw [mbFin_code]
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw,pow_zero,Nat.div_one] using
    mbTap_run (BitVec.ofNat w x.val) ha 0

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Connect
section

/-! # Uniformity for fixed-length joins without an auxiliary-width hypothesis -/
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

open NandCompiler (zeros)
open SchurCode (pack)

open SchurSlice (W)
open Control GridFlagAux ShuffleLift
variable {n d m N w b a j k t u z q p : ℕ} {f g h l e : ℕ → ℕ}
variable {n' d' q' a' N' : ℕ → ℕ}

open PositiveConnect

/-- The middle oracle and the back end supply their own widths. The common width
is assembled from their headers in time charged to the full output listing. -/
theorem psJoiner_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => joiner (n' i) (d' i) (q' i) (F i) (C i)) := by
  have ha := cosetFront_print hn hd hq hn' hd'
  have hb := cosetMiddle_print (w':=a') hn hd hF
  have hc := TMAdjoint.uniform_dagger hC
  have hv := pvTie_print (empty_print (packetInWires_fast hn hd))
    (pvTie_print (pvTie_print ha hb) hc)
  apply PositiveConnect.transfer hv
  · intro i
    rw [pvTie_length,pvTie_length,pvTie_length,List.length_nil,zero_add,joiner_length,
      cosetMiddle_length,dagger_cost]
  · intro i p rows hr
    obtain ⟨_,r,rfl,he,h⟩ := untie hr
    cases he
    obtain ⟨ab,c,rfl,h₁,h₂⟩ := untie h
    obtain ⟨a,b,rfl,h₃,h₄⟩ := untie h₁
    exact List.rel_append
      (List.rel_append (pvWidenDescriptions (joinerFront _ _ _ _ _) h₃)
        (pvWidenDescriptions (joinerMiddle _ _ _ _ _) h₄))
      (pvWidenDescriptions (joinerBack _ _ _ _ _) h₂)

theorem psJoiner_reverse_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => dagger (joiner (n' i) (d' i) (q' i) (F i) (C i))) :=
  TMAdjoint.uniform_dagger (psJoiner_print hn hd hq hn' hd' hF hC)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Run
section

/-! # Amplification and complete column error for the coherent positive coin -/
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

theorem pcWalk (x : BitVec w) (p : ℕ) :
    let N := pcRoom w p
    PointWalk (run (pcWave w p)) (SmallReflection.phase (vacancy (w+1) N) true)
      (SmallReflection.phase (vacancy w N) false)
      (basisPad N (code x)) (pcTarget N x) 1 (2*((2:ℝ)^p)⁻¹) := by
  apply fisherWalk
  · exact pcProject_fixed _
  · simp only [pcTarget,map_smul,map_sum,pcProject_fixed]
  · exact pcForward_error x p
  · exact pcReverse_error x p

theorem pcTarget_grow (h : w+1 ≤ N) (x : BitVec w) (k : ℕ) :
    pcTarget (N+k) x = clean N k (pcTarget N x) := by
  simp only [pcTarget,map_smul,map_sum,basisPad_grow h]

theorem pcScale_run (x : BitVec w) (p : ℕ) :
    ‖run (pcScale w p) (basisPad (pcWidth w p) (code x)) -
      pcTarget (pcWidth w p) x‖ ≤ 8 * (2 * ((2:ℝ)^p)⁻¹) := by
  unfold pcScale pcWidth
  rw [basisPad_grow (pcSrcFit w p).le,pcTarget_grow (pcDataFit w p).le,
    boost_run (fisherMirror_sets _) (fisherMirror_sets _),← map_sub,LinearIsometry.norm_map]
  simpa only [Nat.cast_one,mul_one] using (pcWalk x p).amplify le_rfl

theorem positiveCoin_error (x : BitVec w) (p : ℕ) :
    ‖run (positiveCoin w p) (basisPad (positiveCoinWidth w p) (code x)) -
      pcTarget (positiveCoinWidth w p) x‖ ≤ ((2:ℝ)^p)⁻¹ := by
  have hp : 8 * (2 * ((2:ℝ)^(p+4))⁻¹) = ((2:ℝ)^p)⁻¹ := by
    rw [pow_add]
    field_simp
    <;> ring
  unfold positiveCoin positiveCoinWidth
  exact (pcScale_run x (p+4)).trans_eq hp

theorem positiveCoin_run (x : BitVec w) (p : ℕ) :
    let u := min (1:ℝ) (x.toNat/(2:ℝ)^(w-1))
    ‖run (positiveCoin w p) (basisPad (positiveCoinWidth w p) (code x)) -
      ∑ f : Bool, (Real.sqrt (if f then u else 1-u):ℂ) •
        basisPad (positiveCoinWidth w p) (join (code x) (fun _ : Fin 1 => f))‖ ≤
      ((2:ℝ)^p)⁻¹ :=
  positiveCoin_error x p

theorem positiveCoin_dagger (x : BitVec w) (p : ℕ) :
    ‖run (dagger (positiveCoin w p)) (pcTarget (positiveCoinWidth w p) x) -
      basisPad (positiveCoinWidth w p) (code x)‖ ≤ ((2:ℝ)^p)⁻¹ := by
  rw [run_dagger,← (run (positiveCoin w p)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  exact positiveCoin_error x p

end FourierSchur.SmallUniform

end
end

-- Main Dag Eval
section

/-! Uniform evaluator for the sampled occupation wave. The same padded row count works for every label width up to κ+1. -/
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
open MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

def mgEvalFee (κ : ℕ) := fee (precision κ) (depth κ) (κ+1)

def mgEval (κ b : ℕ) : BinaryMap (width (Input (2*κ) b (precision κ))) (width (C (precision κ))) :=
  (MainDag.program (2*κ) b (precision κ) (depth κ)).pad
    (fee (precision κ) (depth κ) (max b (κ+1)))
    ((program_count _ _ _ _).trans_le (fee_mono _ _ (le_max_left ..)))

theorem mgEval_run (κ b : ℕ) (x : Input (2*κ) b (precision κ)) :
    ComputesBits (mgEval κ b) (code x) (code (evaluator κ b x)) :=
  (program_run (depth κ) x).pad _

theorem mgEval_print_fast (hκ : Small K) (hb : Fast B) :
    BinaryPrinted (fun q => mgEval (K q) (B q)) := by
  have hk := (Small.const 2).mul hκ
  have hp := precision_small hκ
  have hl := depth_small hκ
  have ha := fee_fast hp hl (max_fast hb (nplus hκ.binary (fast_const 1)))
  exact ((program_print hk hb hp hl).pad ha (fun _ =>
    (program_count _ _ _ _).trans_le (fee_mono _ _ (le_max_left ..)))).printed

theorem mgEval_print (hκ : Small K) (hb : Small B) :
    BinaryPrinted (fun q => mgEval (K q) (B q)) :=
  mgEval_print_fast hκ hb.binary

theorem mgEval_count (κ b : ℕ) (hb : b ≤ κ+1) : (mgEval κ b).count = mgEvalFee κ := by
  change fee (precision κ) (depth κ) (max b (κ+1)) = mgEvalFee κ
  rw [max_eq_right hb]
  rfl

theorem mgEvalFee_fast (hk : Small K) : Fast (fun q => mgEvalFee (K q)) :=
  fee_fast (precision_small hk) (depth_small hk) (nplus hk.binary (fast_const 1))

theorem mgEvalFee_cost : IsPolynomial mgEvalFee :=
  fee_cost precision_cost depth_cost (index.add (const 1))

theorem mgEval_bound : ∃ P, IsPolynomial P ∧ ∀ κ b, b ≤ κ+1 → (mgEval κ b).count ≤ P κ :=
  ⟨mgEvalFee,mgEvalFee_cost,fun κ b hb => (mgEval_count κ b hb).le⟩

end FourierSchur.SmallUniform

end
end

-- Main Shear End Address
section

/-! # Explicit address arithmetic for the shear on the four packed matrix planes -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux GridTensor GridTensorCore
open ShearGatesFactors
open MainShear (span)
open ShearEndLayout
open scoped Classical

variable {n p q κ t a r w s m : ℕ}

/-- An offset within one real matrix becomes a bit of an interleaved complex coordinate. -/
def scalarAddress (q j : ℕ) := j%q + (q+q)*(j/q)

theorem scalarAddress_eq (i : Coordinate n) (j : Fin q) :
    scalarAddress q (words n q ⟨i,j⟩).val =
      j.val + (q+q)*(i.1.val+n*i.2.val) := by
  have h : 0 < q := Nat.zero_lt_of_lt j.isLt
  have h₁ : (words n q ⟨i,j⟩).val = j.val+q*(i.1.val+n*i.2.val) := by
    change j.val+q*i.1.val+(n*q)*i.2.val = _
    ring
  rw [scalarAddress,h₁,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,
    Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt j.isLt,zero_add]

def blockAddress (n q j : ℕ) :=
  if j < span n q then scalarAddress q j else q + scalarAddress q (j - span n q)

theorem blockAddress_eq (i : Coordinate n) (j : Fin (q+q)) :
    blockAddress n q (blocks n q ⟨i,j⟩).val =
      j.val + (q+q)*(i.1.val+n*i.2.val) := by
  obtain ⟨j,rfl⟩ := (flat q q).surjective j
  rw [blocks,blockAddress]
  cases j with
  | inl j =>
    rw [merge_left]
    change (if (words n q ⟨i,j⟩).val < span n q then _ else _) =
      j.val + (q+q)*(i.1.val+n*i.2.val)
    rw [if_pos (words n q ⟨i,j⟩).isLt]
    exact scalarAddress_eq i j
  | inr j =>
    rw [merge_right]
    change (if span n q + (words n q ⟨i,j⟩).val < span n q then _ else
      q + scalarAddress q (span n q + (words n q ⟨i,j⟩).val - span n q)) =
      q+j.val + (q+q)*(i.1.val+n*i.2.val)
    rw [if_neg (by omega),Nat.add_sub_cancel_left,scalarAddress_eq,add_assoc]

def planeAddress (n q j : ℕ) :=
  if j < controlWidth n q then blockAddress n q j
  else (q+q)*(n*n) + blockAddress n q (j - controlWidth n q)

theorem planeAddress_eq (i : FiniteShears.Signals (Fin n)) (j : Fin (q+q)) :
    planeAddress n q (planes n q ⟨i,j⟩).val =
      j.val + (q+q)*((order n).symm i).val := by
  unfold planeAddress
  cases i with
  | inl i =>
    change (if (blocks n q ⟨i,j⟩).val < controlWidth n q then
      blockAddress n q (blocks n q ⟨i,j⟩).val else _) = _
    rw [if_pos (blocks n q ⟨i,j⟩).isLt,blockAddress_eq,order_left]
  | inr i =>
    change (if controlWidth n q+(blocks n q ⟨i,j⟩).val < controlWidth n q then _
      else (q+q)*(n*n) + blockAddress n q
        (controlWidth n q+(blocks n q ⟨i,j⟩).val-controlWidth n q)) = _
    rw [if_neg (by omega),Nat.add_sub_cancel_left,blockAddress_eq,order_right]
    ring

theorem route_address (j : Fin (planeSize n q)) :
    ((route n q).symm j).val = planeAddress n q j.val := by
  obtain ⟨⟨i,k⟩,rfl⟩ := (planes n q).surjective j
  obtain ⟨a,rfl⟩ := (order n).surjective i
  rw [planeAddress_eq,Equiv.symm_apply_apply]
  have hh : (route n q).symm (planes n q ⟨order n a,k⟩) =
      MainCount.array (modes n) (q+q) ⟨a,k⟩ := by
    rw [Equiv.symm_apply_eq,route,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [hh]
  rfl

end FourierSchur.MainShearEnd

end
end

-- Main Shear End Joint
section

/-! # Packed-array action on an arbitrary entangled input and finite reference -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Finset Matrix Control
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift sandwich)
open ShearEndAction ShearEndUnitary
open ShearEndCircuit (output transfer)
open ShearEndJoint (State operator weights normalized restore conditional_norm weight_norm weight_ne)
open ShearEndEncoder (threshold)
open ShearGatesBudget (work)
open ShearGatesHorner (control)
open ShearGatesAccuracy (control_error)
open MainShear (Family)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {R : Type} [Fintype R] {n p l κ t a : ℕ} {A c L τ : ℝ}

omit [Fintype R] in
theorem assemble {v : State R n p l} {μ : R → Block n p → ℂ}
    {x : R → Block n p → Coeff n}
    (h : ∀ r z, μ r z • collect l (x r z) = v r z) :
    registered κ t a (cutoff n l) μ x = encode κ t a v := by
  apply PiLp.ext
  intro r
  change clean _ a (register κ t (cutoff n l) (μ r) (x r)) =
    clean _ a (register κ t (cutoff n l) (fun _ => 1) (fun z => coefs n l (v r z)))
  apply congrArg (clean _ _)
  unfold register
  apply congrArg (split (flat _ _)).symm
  apply PiLp.ext
  intro i
  let z := (controls n p).symm i
  change μ r z • start κ t (cutoff n l) (x r z) =
    (1:ℂ) • start κ t (cutoff n l) (coefs n l (v r z))
  rw [one_smul,start,start,Finset.smul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [smul_smul]
  have ht : μ r z * x r z u = coefs n l (v r z) u :=
    (congrArg (fun f : Occupation n l => f ⟨u,hu⟩) (h r z)).trans
      (coefs_on (v r z) ⟨u,hu⟩).symm
  rw [ht]

theorem assembled_output (v : State R n p l) (U : Block n p → Mat n) :
    registered κ t a (cutoff n l) (weights v) (output l U (normalized v)) =
      encode κ t a (operator U v) := by
  apply assemble
  intro r h
  change weights v r h • collect l (transfer l (U h) (normalized v r h)) =
    extended l (U h) (v r h)
  rw [← apply_extended, ← map_smul, restore]

theorem encode_norm (hn : 1 ≤ n) (hl : l ≤ n^2) (v : State R n p l) :
    ‖encode κ t a v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun r _ => ?_
  let x := fun z => coefs n l (v r z)
  change ‖clean _ a (register κ t (cutoff n l) (fun _ => 1) x)‖^2 = ‖v r‖^2
  rw [LinearIsometry.norm_map,← (split (flat (SumWidth n κ t) (controlWidth n p))).norm_map,
    PiLp.norm_sq_eq_of_L2, ← (controls n p).sum_comp, PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun h _ => ?_
  change ‖split (flat (SumWidth n κ t) (controlWidth n p)) (register κ t (cutoff n l) (fun _ => 1) x) (MainHorner.block h)‖^2 = _
  rw [read_register,one_smul,start_norm hn _ (fun u hu => (degree u hu).trans hl)]
  exact coefs_norm _

def sweep (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  sandwich (prepareGate n p κ t _ J) (gate F hn hp hk d t)

theorem sweep_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    (sweep F hn hp hk d J).length =
      2*J.length+(MainHorner.program F hn hp hk d).length := by
  rw [sweep,ShearGatesDecode.length,prepare_cost,gate_length]

theorem promised (hn : 0<n) (d κ : ℕ) (h : Block n p) (V : Mat n)
    (hv : ShearGates.Hamiltonian d h V) :
    V ∈ unitaryGroup (Fin n) ℂ ∧
    ‖control κ d (work p κ d) h - V‖ ≤ Grid.spacing (2^(2*κ)) ^ 2 := by
  obtain ⟨hh,hm,rfl⟩ := hv
  have : NeZero n := ⟨by omega⟩
  have hw : ShearGatesHorner.precision κ d + 3 ≤ work p κ d := by unfold work; omega
  obtain ⟨hu,hf⟩ := control_error hw h hh hm
  exact ⟨hu,hf.trans (ShearGatesTaylor.halfwidth κ)⟩

theorem sweep_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (J : Circuit (SumWidth n κ t))
    (hJ : Tested (κ:=κ) (t:=t) (cutoff n l) (Real.exp (-A*L)/5) J)
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (sweep F hn hp hk d J) (encode κ t (extra F hn hp hk d) v) -
      encode κ t (extra F hn hp hk d) (operator U v)‖ ≤ Real.exp (-A*L) := by
  have hu := fun r h hz => promised hn d κ h (U h) (hU r h ((weight_ne v r h).mp hz))
  have he := simulate (U:=U) hn hl hL ha hκ J hJ (gate F hn hp hk d t)
    (gate_applied F hn hp hk d t) (weights v) (weight_norm v hv)
    (normalized v) (conditional_norm v)
    (fun r h hz => (hu r h hz).1) (fun r h hz => (hu r h hz).2)
  rw [assemble (restore v),assembled_output] at he
  exact he

end FourierSchur.MainShearEnd

end
end

-- Main Shear Route TM
section

/-! # Uniform forward and adjoint routing with the Hamiltonian control, labels and tableau -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
open MainShearEnd (modes widthAll)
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
open SchurControl (carry)
open TensorShear (embed)
open SchurFront (VariableInput)
open TensorCall (controlled state Sample)
variable [NeZero L]

theorem extra_fast (ha : Fast f) (hk : Fast h) (ht : Fast z) :
    Fast (fun q => extra (f q) (h q) (z q)) := by
  have hx := nprod (fast_const 2) hk
  exact nplus (nprod (modes_fast ha) (nplus hx hx)) ht

theorem visible_fast (hL : Fast l) (ha : Fast f) (hp : Fast g) :
    Fast (fun q => visible (l q) (f q) (g q)) :=
  shell_fast ha hp (header_fast hL)

theorem innerSpan_fast (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) :
    Fast (fun q => innerSpan (l q) (f q) (g q) (h q) (z q) (u q)) :=
  core_fast ha hp (header_fast hL) (extra_fast ha hk ht) hb

theorem layoutSpan_fast (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) :
    Fast (fun q => layoutSpan (l q) (f q) (g q) (h q) (z q) (u q)) :=
  nplus (nplus (nplus (nplus (visible_fast hL ha hp) (innerSpan_fast hL ha hp hk ht hb))
    (fast_const 2)) (fast_const 2)) (fast_const 3)

theorem layout_print (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) (ha₂ : ∀ q, 2≤f q) :
    Uniform parameters (fun q => layoutSpan (l q) (f q) (g q) (h q) (z q) (u q))
      (fun q => layout (ha₂ q) (l q) (g q) (h q) (z q) (u q)) :=
  codec_print (visible_fast hL ha hp) (innerSpan_fast hL ha hp hk ht hb)
    (incoming_print (u:=u) ha hp (header_fast hL) (extra_fast ha hk ht) ha₂)
    (outgoing_print ha hp (header_fast hL) (extra_fast ha hk ht) hb ha₂)

theorem layout_inverse_print (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) (ha₂ : ∀ q, 2≤f q) :
    Uniform parameters (fun q => layoutSpan (l q) (f q) (g q) (h q) (z q) (u q))
      (fun q => dagger (layout (ha₂ q) (l q) (g q) (h q) (z q) (u q))) :=
  TMAdjoint.uniform_dagger (layout_print hL ha hp hk ht hb ha₂)

end FourierSchur.MainShear

end
end

-- Main Shear Output
section

/-! # Physical multiplier and output slice for exact normalization -/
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

theorem work_pos (d k : ℕ) (hp : 0<p) : 0<work d k p :=
  Nat.add_pos_left hp _

theorem work_small (d : ℕ) (hl : Small l) (he : Small e) :
    Small (fun q => work d (l q) (e q)) := he.add ((Small.const d).mul hl)

def restore (D : Divisor d) (k : ℕ) (hp : 0<p) : BinaryMap (work d k p) p :=
  let hw := work_pos d k hp
  let x := positiveConst (work d k p) hw (unit D.base (work d k p)^k)
  let y := (atom .times hw).comp (x.pair (positiveId hw))
  (BinaryMap.slice hp (D.s*k) (room D k p)).comp y

theorem restore_run (D : Divisor d) (k : ℕ) (hp : 0<p) (z : ℤ) :
    ComputesBits (restore D k hp)
      (code (BitVec.ofInt (work d k p) ((d:ℤ)^k * z))) (code (BitVec.ofInt p z)) := by
  let X := BitVec.ofInt (work d k p) ((d:ℤ)^k * z)
  let Y := BitVec.ofNat (work d k p) (unit D.base (work d k p)^k)
  have hw := work_pos d k hp
  have hx := (positiveConst_run (code X) hw (unit D.base (work d k p)^k)).pair
    (positiveId_run hw (code X))
  have hy := (atom_run .times hw Y X).comp hx
  have ht : ComputesBits (BinaryMap.slice hp (D.s*k) (room D k p))
      (code (Y*X)) (code ((Y*X).extractLsb' (D.s*k) p)) := by
    apply ComputesBits.wiring
    intro i
    change (Y*X).getLsbD (D.s*k+i.val) = ((Y*X).extractLsb' (D.s*k) p).getLsbD i.val
    simp [BitVec.getLsbD_extractLsb',i.isLt]
  rw [← recover D k p z]
  exact ht.comp hy

theorem restore_print (D : Divisor d) (hl : Small l) (he : Small e) (hp : ∀ q, 0<e q) :
    BinaryPrinted (fun q => restore D (l q) (hp q)) := by
  have ha := work_small d hl he
  have hw := fun q => work_pos d (l q) (hp q)
  have hn := ha.binary
  have hx := (positiveConst_print hn hw (power_fast (unit_fast D.base ha) hl)).pair
    (positiveId_print hw) hn hn
  have hy := (atom_print .times hn hw).comp hx hn (nplus hn hn)
  exact (BinaryPrinted.slice hp (fun q => room D (l q) (e q)) (nprod (fast_const D.s) hl.binary)).comp
    hy hn hn

def outCell (D : Divisor d) (k N : ℕ) (hp : 0<p) (hM : 0<M) (i j : ℕ) :
    BinaryMap (M*work d k p) p :=
  (restore D k hp).comp (BinaryMap.entry (work_pos d k hp) (clip hM (addr N 0 i j)))

theorem outCell_print (D : Divisor d) (hl : Small l) (he : Small e) (hp : ∀ q, 0<e q)
    (hf : Fast f) (hg : Fast g) (hM : ∀ q, 0<g q) (hi : Fast h) (hj : Fast u) :
    BinaryPrinted (fun q => outCell D (l q) (f q) (hp q) (hM q) (h q) (u q)) := by
  have hx := (work_small d hl he).binary
  have hu := BinaryPrinted.entry (i:=fun q => clip (hM q) (addr (f q) 0 (h q) (u q)))
    (fun q => work_pos d (l q) (hp q)) hx (clip_fast hg (addr_fast hf (fast_const 0) hi hj) hM)
  exact (restore_print D hl he hp).comp hu (nprod hg hx) hx

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Advance
section

/-! # Preparing a complete half-record and resetting at flagged boundaries -/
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

def advanceBits (z : SiteInfo L) (b : Bool) (q : SlotState L) := join (positiveBool b) (inputBits z q)

def fullRecord (L : ℕ) :=
  ((current L).pair (state L true)).pair (routeAll L)

def resetRecord (L : ℕ) :=
  ((current L).pair (state L false)).pair (positiveZeros (frame L) (route_pos L))

theorem zeroPack {Z : Fin n → Bits w} (hz : ∀ i j, Z i j=false) :
    ∀ i, pack Z i=false := by
  intro i
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin _).surjective i
  exact (SchurCode.pack_bit Z a b).trans (hz a b)

theorem zeroJoin {x : Bits n} {y : Bits w} (hx : ∀ i, x i=false) (hy : ∀ i, y i=false) :
    ∀ i, join x y i=false := by
  intro i
  cases i using Fin.addCases with
  | left i => exact (NandCompiler.join_left x y i).trans (hx i)
  | right i => exact (NandCompiler.join_right x y i).trans (hy i)

theorem zeroSite (L : ℕ) :
    ∀ i, positiveSiteBits (L:=L) (0,fun _ => 0) i=false := by
  apply zeroJoin
  · intro i
    change (0 : Tick L).getLsbD i = false
    simp
  apply zeroPack
  intro i j
  change (0 : Power L).getLsbD j = false
  simp

theorem zeroHalf (L : ℕ) :
    ∀ i, positiveHalfBits (positiveZero L) i=false :=
  zeroJoin (zeroJoin (zeroSite L)
    (zeroPack (fun _ => zeroJoin (fun _ => rfl) (zeroSite L)))) (zeroPack (fun _ _ => rfl))

theorem fullRecord_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (fullRecord L) (inputBits z q) (positiveHalfBits (positiveAdvance z true q)) :=
  ((current_run z q).pair (state_run z q true)).pair (routeAll_run z q)

theorem resetRecord_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (resetRecord L) (inputBits z q) (positiveHalfBits (positiveAdvance z false q)) :=
  ((current_run z q).pair (state_run z q false)).pair (positiveZeros_run _ _
    (zeroPack (fun _ _ => rfl)))

def advance (L : ℕ) :=
  let U := BinaryMap.snd 1 (frame_pos L)
  positiveChoose (BinaryMap.fst (Nat.succ_pos 0) (frame L))
    ((fullRecord L).comp U) ((resetRecord L).comp U)

theorem advance_run (z : SiteInfo L) (b : Bool) (q : SlotState L) :
    ComputesBits (advance L) (advanceBits z b q) (positiveHalfBits (positiveAdvance z b q)) := by
  have hx := ComputesBits.fst (Nat.succ_pos 0) (positiveBool b) (inputBits z q)
  have hy := ComputesBits.snd (frame_pos L) (positiveBool b) (inputBits z q)
  have he := positiveChoose_run hx ((fullRecord_run z q).comp hy) ((resetRecord_run z q).comp hy)
  cases b <;> exact he

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Right
section

/-! # Single-pass sharing of all right-hand Schur complement corrections -/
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

open NandCompiler (zeros)
open CTwoBase (pos)
def psBackwardReverse (m i : ℕ) := m-(i+1)
def psBackFee (m r w : ℕ) := pmCFee r w*(m-1)
def psBackAt (m r w i : ℕ) := psDeckWidth m r w+2+pmCFee r w*i
def psHistory (m r w i : ℕ) :=
  if i=0 then (fun _ _ _ : ℕ => psDeckWidth m r w) else pmCBank (psBackAt m r w (i-1)) r w

def psBackRows (m r w : ℕ) :=
  tile (pmCFee r w) (fun i =>
    pmCombine (psBackAt m r w i) (psDeckWidth m r w) r w
      (psPort r w (psBackwardReverse m i) 0) (psHistory m r w i)
      (psPort r w (psBackwardReverse m (i+1)) 4) (psPort r w (psBackwardReverse m i) 3))

theorem psBackwardReverse_lt (hi : i<m) : psBackwardReverse m i < m := by unfold psBackwardReverse;omega
theorem psHistory_next (m r w i : ℕ) :
    psHistory m r w (i+1) = pmCBank (psBackAt m r w i) r w := by
  rw [psHistory,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]

theorem psHistory_before (m r w i : ℕ) :
    PMReady (psBackAt m r w i) r (2*w+4) (psHistory m r w i) := by
  cases i with
  | zero =>
    rw [psHistory,if_pos rfl]
    exact fun _ _ _ _ _ _ => show psDeckWidth m r w < psBackAt m r w 0 by
      unfold psBackAt;omega
  | succ i =>
    rw [psHistory_next,psBackAt,Nat.mul_succ,← Nat.add_assoc]
    exact pmCombine_before _ _ _

theorem psBackRows_safe (m r w : ℕ) :
    Live (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) := by
  apply tile_safe
  intro i hi
  have hi' : i<m := by omega
  have hj : i+1<m := by omega
  have ha : psDeckWidth m r w + 2 ≤ psBackAt m r w i := Nat.le_add_right ..
  have hb := (Nat.le_add_right _ _).trans ha
  exact pmCombine_safe ha
    (psPort_safe (psBackwardReverse_lt hi') (by decide) hb)
    (psHistory_before _ _ _ _)
    (psPort_safe (psBackwardReverse_lt hj) (by decide) hb)
    (psPort_safe (psBackwardReverse_lt hi') (by decide) hb)

theorem psBackRows_run (hr : 0<r) (hv : AtBits v 0 (psDeck Q))
    (hz : FixedPair v (psDeckWidth m r w))
    (hh : Runs (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) v)
    (i : ℕ) (hi : i<m) :
    PMRead v (psHistory m r w i)
      (CTwoBase.run (CTwoRound.kernel (Fin r) w) Q (zeros m) true i) := by
  induction i with
  | zero =>
    rw [psHistory,if_pos rfl,CTwoBase.run]
    exact fun _ _ => zero_stores hz _
  | succ i ih =>
    have hj : i<m := by omega
    let a := pos true (⟨i,hj⟩ : Fin m)
    let b := pos true (⟨i+1,hi⟩ : Fin m)
    let U := CTwoBase.run (CTwoRound.kernel (Fin r) w) Q (zeros m) true i
    have ha := psPort_read hv a
    have hb := psPort_read hv b
    rw [psHistory_next,CTwoBase.run,dif_pos hi]
    exact pmCombine_run ((Q a).1,U,side Q true b,side Q false a)
      hr hz ha.main (ih hj) hb.hi ha.lo (tile_run hh i (by omega))

theorem psRight_run (hr : 0<r) (hv : AtBits v 0 (psDeck Q))
    (hz : FixedPair v (psDeckWidth m r w))
    (hh : Runs (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) v)
    (i : Fin m) :
    PMRead v (psHistory m r w (psBackwardReverse m i.val)) (psRight Q i) :=
  psBackRows_run hr hv hz hh _ (psBackwardReverse_lt i.isLt)

end FourierSchur.SmallUniform

end
end
