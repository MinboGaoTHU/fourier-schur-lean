import FourierSchur.MatrixMultiplication.Restore
import FourierSchur.Uniformity.BranchSignTM
import FourierSchur.Uniformity.RefineSlotCircuit

-- Small Uniform Chronology Positive Match Norm
section

/-! # Unit norms for padded key, sorted and consecutive reference states -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model RefineCode RefineMatch RefineKeys
open LabelConversion (Packed Tableau)
open NandCompiler (join)
open SmallCycleControl (bits)
open Tableaux (SYT Refines)
open scoped Classical
variable {n d h N : ℕ}

open Finset

theorem psKeys_sum_sq (A : Sites n d) (h : ℕ) :
    ∑ K : Keys n h, Real.sqrt (weight A K) ^ 2 = 1 := by
  simp only [Real.sq_sqrt (weight_nonneg _ _),weight_sum]

theorem psReference_sum_sq (J : Tableau n d) (h : ℕ) :
    ∑ p : SYT J.1 × Keys n h,
      ((Canonical.vectors J.1 J.2).coeff p.1 * Real.sqrt (weight (consecutive J) p.2)) ^ 2 = 1 := by
  simpa only [filter_true,weight_sum] using reference_mass J h (fun _ => True)

theorem psReference_injective (J : Tableau n d) (h : ℕ) :
    Function.Injective (fun p : SYT J.1 × Keys n h =>
      join (join (decodeData J) (psKeys p.2)) (rfWord n (bits n) (rfHistory n p.1))) := by
  rintro ⟨T,K⟩ ⟨U,K'⟩ e
  obtain ⟨e₁,e₂⟩ := COneCoherent.join_inj e
  exact Prod.ext (psHistory_injective J e₂) (psKeys_injective (COneCoherent.join_inj e₁).2)

theorem psVec_norm {α : Type} [Fintype α] {m : ℕ} (x : α → Bits m) (a : α → ℝ)
    (hx : Function.Injective x) (ha : ∑ i, a i^2 = 1) (hN : m ≤ N) :
    ‖∑ i, (a i : ℂ) • basisPad N (x i)‖ = 1 := by
  have hs := (vec_norm (Reach.zeroFill N ∘ x) a ((fill_inj hN).comp hx)).trans ha
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hs.trans (one_pow 2).symm)

theorem psKeys_norm (J : Tableau n d) (A : Sites n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h ≤ N) :
    ‖∑ K : Keys n h, (Real.sqrt (weight A K):ℂ) •
      basisPad N (join (decodeData J) (psKeys K))‖ = 1 :=
  psVec_norm (fun K => join (decodeData J) (psKeys K)) (fun K => Real.sqrt (weight A K))
    (fun _ _ e => psKeys_injective (COneCoherent.join_inj e).2) (psKeys_sum_sq A h) hN

theorem psSorted_norm (J : Tableau n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h + n * bits n ≤ N) :
    ‖∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) •
      basisPad N (psSorted J K)‖ = 1 :=
  psVec_norm (psSorted J) (fun K => Real.sqrt (weight (sites J) K))
    (psSorted_injective J h) (psKeys_sum_sq (sites J) h) hN

theorem psReference_norm (J : Tableau n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h + n * bits n ≤ N) :
    ‖∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
      ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
        basisPad N (join (join (decodeData J) (psKeys K))
          (rfWord n (bits n) (rfHistory n T)))‖ = 1 := by
  let y := fun p : SYT J.1 × Keys n h =>
    join (join (decodeData J) (psKeys p.2)) (rfWord n (bits n) (rfHistory n p.1))
  let b := fun K : Keys n h => Real.sqrt (weight (consecutive J) K)
  let c := (Canonical.vectors J.1 J.2).coeff
  suffices he : ‖vec (Reach.zeroFill N ∘ y) (fun p => c p.1 * b p.2)‖ = 1 by
    rw [vec_prod] at he
    exact he
  exact psVec_norm y _ (psReference_injective J h) (psReference_sum_sq J h) hN

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Expr
section

/-! # Arithmetic expressions for marked sites, smaller letters and retained contents -/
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

def stripHit : WordExpr RfArg := eEq (.var .value) (.var .probe)
def stripEarlier : WordExpr RfArg :=
  eAnd (eEq (.var .value) 0) (eLess (.var .probe) (.var .prior))

theorem stripHit_val (hw : 0<w) (hi : i<2^(w-1)) (hj : j<2^(w-1)) :
    ExprFlag (rfInputs i j j w) stripHit (i=j) := by
  let U := rfInputs i j j w
  have hx : ExprVal U (.var .value) (i:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hy : ExprVal U (.var .probe) (j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  exact eNat_eq hw hx hy hi hj

theorem stripEarlier_val (hw : 0<w) (hu : u<2^(w-1)) (hi : i<2^(w-1)) (hj : j<2^(w-1)) :
    ExprFlag (rfInputs u i j w) stripEarlier (u=0 ∧ i<j) := by
  let U := rfInputs u i j w
  have hx : ExprVal U (.var .value) (u:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hy : ExprVal U (.var .probe) (i:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hz : ExprVal U (.var .prior) (j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  exact eAnd_val (eNat_eq (J:=0) hw hx (eZero U) hu (by positivity)) (eNat_lt hw hy hz hi hj)

inductive StripField where
  | used | lower | row | col | size

def stripFields {α : Type} (A C R S D : α) : StripField → α
  | .used => A
  | .lower => C
  | .row => R
  | .col => S
  | .size => D

def stripWrite : WordExpr StripField :=
  ePick (eAnd (eEq (.var .used) 0) (eEq (.var .lower) 0))
    (.var .col - .var .row + .var .size) 0

def stripInputs (n w : ℕ) (A C R S : ℕ → ℕ) (j : ℕ) :=
  stripFields (BitVec.ofNat w (A j)) (BitVec.ofNat w (C j))
    (BitVec.ofNat w (R j)) (BitVec.ofNat w (S j)) (BitVec.ofNat w n)

theorem stripWrite_val {A C R S : ℕ → ℕ} (hw : 0<w)
    (ha : A j<2^(w-1)) (hc : C j<2^(w-1)) (n : ℕ) :
    ExprVal (stripInputs n w A C R S j) stripWrite (stripValue n A C R S j) := by
  let U := stripInputs n w A C R S j
  have hx : ExprVal U (.var .used) (A j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hy : ExprVal U (.var .lower) (C j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hr : ExprVal U (.var .row) (R j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hs : ExprVal U (.var .col) (S j:ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hn : ExprVal U (.var .size) (n:ℤ) := (BitVec.ofInt_natCast _ _).symm
  exact eChoose (eAnd_val (eNat_eq (J:=0) hw hx (eZero U) ha (by positivity))
    (eNat_eq (J:=0) hw hy (eZero U) hc (by positivity)))
    (eAdd (eSub hs hr) hn) (eZero U)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Slot TM
section

/-! # Uniform binary generation of the refinement transposition -/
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

theorem rfSwapSpan_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') :
    Fast (fun q => rfSwapSpan (n' q) (d' q) (w' q)) :=
  nplus (rfPrefixSpan_fast hn hd) (nplus (nprod hn hw) (bits_small.binary.comp hn))

theorem rfSwapWidth_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') :
    Fast (fun q => rfSwapWidth (n' q) (d' q) (w' q)) :=
  nplus (nplus (rfSwapSpan_fast hn hd hw) (rfSwapSpan_fast hn hd hw)) (fast_const 3)

theorem rfSlotBase_fast (hn : Fast n') (hd : Fast d') (hk : Fast k') :
    Fast (fun q => rfSlotBase (n' q) (d' q) (k' q)) :=
  nplus (compactCellsSize_fast hn hd) (nprod hk (bits_small.binary.comp hn))

theorem rfSwapPickup_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') (hk : Fast k') :
    TableBits (fun q => rfSwapPickup (n' q) (d' q) (w' q) (k' q)) := by
  intro i hi
  have hb := rfSlotBase_fast hn hd hk
  have hh := rfPrefixSpan_fast hn hd
  have hs := nplus (nplus hh (nprod hn hw)) (nat_sub.comp (hi.pair hb))
  have he := A2TM.choose (p:=fun q => i q < rfSlotBase (n' q) (d' q) (k' q))
    (nat_lt.comp (hi.pair hb)) hi
    (A2TM.choose (p:=fun q => i q < rfSlotBase (n' q) (d' q) (k' q)+bits (n' q))
      (nat_lt.comp (hi.pair (nplus hb (bits_small.binary.comp hn)))) hs hi)
  convert he using 1
  funext q
  dsimp only [rfSwapPickup]
  split_ifs <;> first | rfl | omega

theorem rfSwapTaps_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') (hk : Fast k') :
    TableBits (fun q => rfSwapTaps (n' q) (d' q) (w' q) (k' q)) := by
  have hh {g : ℕ → ℕ} (hg : Fast g) : TableBits (fun q i => g q+i) :=
    fun {_} hi => nplus hg hi
  intro i hi
  exact joinAt_fast (rfPrefixSpan_fast hn hd) (rfSwapPickup_fast hn hd hw hk)
    (joinAt_fast (nprod hn hw) (hh (rfPrefixSpan_fast hn hd)) (hh (rfSlotBase_fast hn hd hk))) hi

theorem rfSwapWord_print (hn : Fast n') (hd : Fast d') (hw : Fast w') (hk : Fast k')
    (h : ∀ q, k' q < n' q) :
    Uniform parameters (fun q => rfSwapWidth (n' q) (d' q) (w' q))
      (fun q => rfSwapWord (n' q) (d' q) (w' q) (k' q) (h q)) := by
  have hs := rfSwapSpan_fast hn hd hw
  have ht : TableBits (fun q : ℕ => rfSwapTaps (n' q.unpair.1) (d' q.unpair.1)
      (w' q.unpair.1) (k' q.unpair.1)) := rfSwapTaps_fast (hn.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
    (hw.comp TMPair.unpair.fst) (hk.comp TMPair.unpair.fst)
  have hr := tapRule_print (fun q => rfSwap_safe (n' q) (d' q) (w' q) (k' q) (h q)) ht
  exact wireBridge_print hs hs (fast_const 2) (rfSwapWidth_fast hn hd hw) hr hr
    (fun q => rfSwap_pos (Nat.zero_lt_of_lt (h q)) _ _)
    (fun q => rfSwap_pos (Nat.zero_lt_of_lt (h q)) _ _) (fun _ => rfSwap_room _ _ _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Maps
section

/-! # Two binary maps between retained refinement histories and standard tableaux -/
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

def rtFinishSpan (n d : ℕ) := compactCellsSize n d + pathSpan n
def rtFirst (n d : ℕ) := rtLen (compactCellsSize n d) n (bits n)
def rtLast (n d : ℕ) := rtLen (compactCellsSize n d) n (rawStride n)

theorem rtSource (n d a : ℕ) :
    Available (rtLen (compactCellsSize n d) n a+2) n (rawStride n) (cellPorts n d) := by
  intro i hi
  exact (split_safe (cellPorts_available n d i hi)).1.weaken (by unfold rtLen;omega)

theorem rtForward_layout (n d : ℕ) :
    ReadyRows (rtFirst n d+2) (bits n) (rawStride n) n
      (fixedWord (rtFirst n d)) (cellPorts n d) :=
  ⟨fun _ _ => fixedWord_safe _ _ _,rtSource n d _⟩

theorem rtInverse_layout (n d : ℕ) :
    ReadyRows (rtLast n d+2) (rawStride n) (bits n) n
      (cellPorts n d) (fixedWord (rtLast n d)) :=
  ⟨rtSource n d _,fun _ _ => fixedWord_safe _ _ _⟩

def rtForward (n d : ℕ) : BinaryMap (rtFirst n d) (rtLast n d) :=
  rtMap (c:=compactCellsSize n d) (rtForward_layout n d)

def rtInverse (n d : ℕ) : BinaryMap (rtLast n d) (rtFirst n d) :=
  rtMap (c:=compactCellsSize n d) (rtInverse_layout n d)

theorem rtForward_run (J : Tableau n d) (T : SYT J.1) :
    ComputesBits (rtForward n d)
      (join (rfPrefixBits J n T) (zeros 1)) (join (join (decodeData J) (decodeTab T)) (zeros 1)) := by
  apply rtMap_action (rtForward_layout n d)
    (p:=fun i => (rtIndex i,rtCells J.1 i)) (q:=rtRank T) (y:=rtTab T)
  · intro v hv hz i
    exact ⟨rtIndex_read hz i,rtCells_read hv i⟩
  · exact fun h => rtRank_read h
  · exact rtIndex_inj
  · intro i
    obtain ⟨j,hj,hk⟩ := rtHits T i
    exact ⟨j,Prod.ext hj hk⟩
  · exact fun h => rtTab_write h

theorem rtInverse_run (J : Tableau n d) (T : SYT J.1) :
    ComputesBits (rtInverse n d)
      (join (join (decodeData J) (decodeTab T)) (zeros 1)) (join (rfPrefixBits J n T) (zeros 1)) := by
  apply rtMap_action (rtInverse_layout n d)
    (p:=fun i => (rtCells J.1 i,rtIndex i)) (q:=rtTab T) (y:=rtRank T)
  · intro v hv hz i
    exact ⟨rtCells_read hv i,rtIndex_read hz i⟩
  · exact fun h => rtTab_read h
  · exact rtCells_inj
  · intro i
    obtain ⟨j,hj,hk⟩ := rtHits T i
    exact ⟨j,Prod.ext hk hj⟩
  · exact fun h => rtRank_write h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Map TM
section

/-! # One algorithm for all phase decisions across size and precision -/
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

variable {l g f : ℕ → ℕ}

theorem rfBus_fast (hz : Fast l) (ha : Fast a') (hf : Fast f) :
    TableBits (fun q => rfBus (l q) (a' q) (f q)) :=
  zeroHigh_fast hz ha (S:=fun q i => f q + i) (fun {_} hi => nplus hf hi)

theorem rfWidth_fast (ha : Fast a') (hg : Fast g) (hp : Fast p') :
    Fast (fun q => rfWidth (a' q) (g q) (p' q)) :=
  nplus (nplus (nplus (nprod (nplus hg (nprod (fast_const 2)
    (nplus ha (fast_const 1)))) (fast_const 1)) (nprod (fast_const 2) hp))
    (fast_const 1)) (fast_const 1)

theorem rfMapRows_fast (hn : Fast n') (he : Fast e) (ha : Fast a') (hp : Fast p') (hg : Fast g) :
    TableRows (fun q => rfMapRows (n' q) (e q) (a' q) (p' q) (g q)) := by
  have hl := nprod hn he
  have hz := sampleWidth_fast hl ha hp
  have ht := nplus (nplus hl ha) ha
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (rfTestRows_fast (nplus hz (fast_const 2)) hz he hn hg hp
      (fun {_} hj => wordAt_fast (fast_const 0) he hj)
      (rfBus_fast hz ha (nplus hl ha)) (rfBus_fast hz ha hl)
      (rfBus_fast hz hp ht) (rfBus_fast hz (fast_const 1) (nplus ht hp))) hi

theorem rfMapOut_fast (hn : Fast n') (he : Fast e) (ha : Fast a') (hp : Fast p') (hg : Fast g) :
    Fast (fun q => rfMapOut (n' q) (e q) (a' q) (p' q) (g q)) := by
  have hl := nprod hn he
  have hz := sampleWidth_fast hl ha hp
  have ht := nplus (nplus hl ha) ha
  have hN := nplus hz (fast_const 2)
  unfold rfMapOut rfTestOutput
  dsimp only
  exact exprPort_fast rfFlag (rfFinal_fast hN he hn) hz he
    (rfExamFields_fast hN hz he hn hg hp (rfBus_fast hz ha hl)
      (rfBus_fast hz hp ht) (rfBus_fast hz (fast_const 1) (nplus ht hp))) (fast_const 0)

theorem rfMap_print (hn : Fast n') (he : Fast e) (ha : Fast a') (hp : Fast p') (hg : Fast g)
    (hw : ∀ q, 0<e q) :
    BinaryPrinted (fun q => rfMap (n' q) (a' q) (p' q) (g q) (hw q)) := by
  refine ⟨nplus (fast_const 2) (nplus (rfMeterFee_fast hn he) (exprFee_fast rfFlag he)),?_,?_⟩
  · exact rfMapRows_fast (hn.comp TMPair.unpair.fst) (he.comp TMPair.unpair.fst)
      (ha.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
  · intro i _
    exact (rfMapOut_fast hn he ha hp hg).comp TMPair.unpair.fst
end FourierSchur.SmallUniform

end
end

-- Main Bundle Unzip
section

/-! # Quotient and remainder on the paired alphabet -/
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

theorem mbLetter_pos (ha : 2≤a) : 0<bits a := Nat.clog_pos (by decide) ha
theorem mbTag_pos (ha : 2≤a) : 0<bits (a+1) := mbLetter_pos (by omega)
theorem mbSymbol_pos (ha : 2≤a) : 0<bits ((a+1)*a) := mbLetter_pos (by nlinarith)

theorem mbRadix_width (a : ℕ) : mbRadix a ≤ 2^mbWidth a :=
  Nat.pow_le_pow_right (by decide) (by unfold mbWidth; omega)

theorem mbWide (x : Fin ((a+1)*a)) : x.val < 2^mbWidth a :=
  x.isLt.trans_le ((mbPair_bound a).trans (mbRadix_width a))

theorem mbWide_left (ha : 2≤a) (x : Fin (a+1)) : x.val < 2^mbWidth a :=
  x.isLt.trans_le ((Nat.le_mul_of_pos_right _ (by omega : 0<a)).trans
    ((mbPair_bound a).trans (mbRadix_width a)))

theorem mbWide_right (x : Fin a) : x.val < 2^mbWidth a :=
  x.isLt.trans_le ((Nat.le_mul_of_pos_left _ (Nat.succ_pos a)).trans
    ((mbPair_bound a).trans (mbRadix_width a)))

def mbHigh (a : ℕ) : BinaryMap (bits ((a+1)*a)) (mbWidth a) :=
  let hw := mbWidth_pos a
  let d := bits ((a+1)*a)
  (mbTap (mbWidth a) hw (mbShift a)).comp ((mbOp .times hw).comp
    ((mbTap d hw 0).pair (positiveConst d hw (mbScale a))))

theorem mbHigh_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbHigh a) (code (finProdFinEquiv (i,j))) (code (BitVec.ofNat (mbWidth a) i.val)) := by
  let z := finProdFinEquiv (i,j)
  have hw := mbWidth_pos a
  have ht := (mbOp_run .times hw (BitVec.ofNat _ z.val) (BitVec.ofNat _ (mbScale a))).comp
    ((mbLoad z hw).pair (positiveConst_run (code z) hw (mbScale a)))
  rw [wordOpEval,←BitVec.ofNat_mul] at ht
  have hb := (mbTap_run (BitVec.ofNat (mbWidth a) (z.val*mbScale a)) hw (mbShift a)).comp ht
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (mbProduct_bound z.isLt),mbQuotient ha i j] at hb
  exact hb

def mbTag (ha : 2≤a) : BinaryMap (bits ((a+1)*a)) (bits (a+1)) :=
  (mbTap (mbWidth a) (mbTag_pos ha) 0).comp (mbHigh a)

theorem mbTag_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbTag ha) (code (finProdFinEquiv (i,j))) (code i) :=
  (mbCrop i (mbWide_left ha i) (mbTag_pos ha)).comp (mbHigh_run ha i j)

def mbLetter (ha : 2≤a) : BinaryMap (bits ((a+1)*a)) (bits a) :=
  let d := bits ((a+1)*a)
  let hw := mbWidth_pos a
  let row := (mbOp .times hw).comp ((positiveConst d hw a).pair (mbHigh a))
  (mbTap (mbWidth a) (mbLetter_pos ha) 0).comp ((mbOp .diff hw).comp ((mbTap d hw 0).pair row))

theorem mbLetter_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbLetter ha) (code (finProdFinEquiv (i,j))) (code j) := by
  let z := finProdFinEquiv (i,j)
  have hw := mbWidth_pos a
  have ht := (mbOp_run .times hw (BitVec.ofNat _ a) (BitVec.ofNat _ i.val)).comp
    ((positiveConst_run (code z) hw a).pair (mbHigh_run ha i j))
  rw [wordOpEval,←BitVec.ofNat_mul] at ht
  have hb := (mbOp_run .diff hw (BitVec.ofNat _ z.val) (BitVec.ofNat _ (a*i.val))).comp
    ((mbLoad z hw).pair ht)
  rw [wordOpEval,show z.val = j.val + a*i.val from finProdFinEquiv_apply_val _,
    BitVec.ofNat_add,BitVec.add_sub_cancel] at hb
  exact (mbCrop j (mbWide_right j) (mbLetter_pos ha)).comp hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin
section

/-! # Quadratic width and gate bounds for the positive-amplitude controlled coin -/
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

theorem pcDraw_fee (w p : ℕ) :
    (pcDraw w p).length ≤ (p+1)^2+(p+1) := by
  rw [pcDraw,widen_length,carry,place_length]
  exact BinaryQFT.transform_cost _

theorem pcWave_fee (w p : ℕ) :
    (pcWave w p).length ≤ 2+2*((p+1)^2+(p+1)) + 24*(pcMap w p).count+5 := by
  rw [pcWave,List.length_append,List.length_append,List.length_append,widen_length,
    carry,place_length,dagger_cost]
  have hk := kick_cost (pcMap w p)
  have hd := pcDraw_fee w p
  have hi := BinaryQFT.transform_cost 1
  omega

theorem pcScale_fee (w p : ℕ) :
    (pcScale w p).length ≤
      3*(2+2*((p+1)^2+(p+1)) + 24*(pcMap w p).count+5) +
      4*(28*pcRoom w p+39)+2 := by
  apply (boost_cost (pcWave_fee w p) (fisherMirror_fee (pcDataFit w p))
    (fisherMirror_fee (pcSrcFit w p)) 1).trans
  omega

theorem pcMap_bound (w p : ℕ) :
    (pcMap w (p+4)).count ≤ 2+169*exprCap pcExpr*(w+p+1)^2 := by
  change 2+exprFee (fisherBits w (p+4)) pcExpr ≤ _
  have he : fisherBits w (p+4)+1 ≤ 13*(w+p+1) := by
    unfold fisherBits judgeWidth
    omega
  apply Nat.add_le_add_left
  apply (expr_bound pcExpr _).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans
  rw [mul_pow]
  exact le_of_eq (by rw [← Nat.mul_assoc,Nat.mul_comm (exprCap pcExpr)];rfl)

theorem positiveCoin_bound (w p : ℕ) :
    positiveCoinWidth w p + (positiveCoin w p).length ≤
      (4000+33000*exprCap pcExpr)*(w+p+1)^2 := by
  have hs := pcScale_fee w (p+4)
  have hm := pcMap_bound w p
  have h₁ : w+p+1 ≤ (w+p+1)^2 := by
    simpa using Nat.pow_le_pow_right (n:=w+p+1) (by omega) (by decide : 1≤2)
  have h₂ : (p+4+1)^2 ≤ 25*(w+p+1)^2 := by
    have h : p+4+1 ≤ 5*(w+p+1) := by omega
    exact (Nat.pow_le_pow_left h 2).trans (by rw [mul_pow];exact le_rfl)
  rw [positiveCoin,Nat.add_mul,Nat.mul_assoc 33000]
  rw [Nat.mul_assoc 169] at hm
  unfold positiveCoinWidth pcWidth fisherWork pcRoom kickRoom pcPortWidth
  unfold pcRoom kickRoom pcPortWidth at hs
  omega

end FourierSchur.SmallUniform

end
end

-- Main Shear End Placement
section

/-! # Active wires of the actual placed shear program -/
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

theorem promote_left (L : Layout m w s) (P : Layout s a t) (i : Fin w) :
    promote L P (.inl (flat w a (.inl i))) = L (.inl i) := by
  simp [promote,flat]

theorem promote_right (L : Layout m w s) (P : Layout s a t) (i : Fin a) :
    promote L P (.inl (flat w a (.inr i))) = L (.inr (P (.inl i))) := by
  simp [promote,flat]

theorem combined_left (d : ℕ) (i : Fin d) :
    (combined d t a w (.inl (flat d w (.inl i)))).val = i.val := by
  rw [combined,promote_left]
  rfl

theorem combined_right (d : ℕ) (i : Fin w) :
    (combined d t a w (.inl (flat d w (.inr i)))).val = d+t+a+i.val := by
  rw [combined,promote_right]
  simp [turn,nest,flat]

def regAddress (n p q b j : ℕ) :=
  if j < controlWidth n p then b+j else planeAddress n q (j-controlWidth n p)

theorem active_address (j : Fin (regSize n p (2*κ))) :
    (activeLayout n p κ t a (.inl j)).val =
      regAddress n p (2*κ) (SumWidth n κ t) j.val := by
  change (combined (N (modes n) κ) t (B (modes n)) (controlWidth n p)
    (.inl (arrange n p (2*κ) j))).val = _
  obtain ⟨j,rfl⟩ := (flat (controlWidth n p) (planeSize n (2*κ))).surjective j
  rw [arrange,Equiv.trans_apply,Equiv.symm_apply_apply,regAddress]
  cases j with
  | inl j =>
    change (combined _ _ _ _ (.inl (flat _ _ (.inr j)))).val =
      if j.val < controlWidth n p then SumWidth n κ t + j.val else _
    rw [combined_right,if_pos j.isLt]
  | inr j =>
    change (combined _ _ _ _ (.inl (flat _ _ (.inl ((route n (2*κ)).symm j))))).val =
      if controlWidth n p + j.val < controlWidth n p then _
      else planeAddress n (2*κ) (controlWidth n p + j.val - controlWidth n p)
    rw [combined_left,if_neg (by omega),Nat.add_sub_cancel_left,route_address]

def address (n p q b j : ℕ) :=
  if j < regSize n p q then regAddress n p q b j
  else b+controlWidth n p+(j-regSize n p q)

theorem wire (e : regSize n p (2*κ)+a=r) (j : Fin r) :
    (programLayout n p κ t a e (.inl j)).val =
      address n p (2*κ) (SumWidth n κ t) j.val := by
  subst r
  change (promote (activeLayout n p κ t a) (turn (flat (t+B (modes n)) a)) (.inl j)).val = _
  obtain ⟨j,rfl⟩ := (flat (regSize n p (2*κ)) a).surjective j
  rw [address]
  cases j with
  | inl j =>
    rw [promote_left,active_address]
    simp [flat]
  | inr j =>
    rw [promote_right]
    change _ = if regSize n p (2*κ)+j.val < regSize n p (2*κ) then _
      else SumWidth n κ t + controlWidth n p + (regSize n p (2*κ)+j.val-regSize n p (2*κ))
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
    simp [activeLayout,logical,nest,turn,flat,widthAll]

end FourierSchur.MainShearEnd

end
end

-- Main Shear Outlet
section

/-! # Cropping normalized entries to the requested matrix shape -/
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

theorem outCell_bound (D : Divisor d) (k N : ℕ) (hp : 0<p) (hM : 0<M) (i j : ℕ) :
    (outCell D k N hp hM i j).count ≤ (restore D k hp).count := by
  change 0+(restore D k hp).count ≤ _
  rw [Nat.zero_add]

def outRow (D : Divisor d) (k N : ℕ) (hn : 0<n) (hp : 0<p) (hM : 0<M) (i : ℕ) :
    BinaryMap (M*work d k p) (n*p) :=
  BinaryMap.tab (outCell D k N hp hM i) (restore D k hp).count
    (outCell_bound D k N hp hM i) hn

def outlet (D : Divisor d) (k N : ℕ) (hn : 0<n) (hp : 0<p) (hM : 0<M) :
    BinaryMap (M*work d k p) (span n p) :=
  BinaryMap.tab (outRow D k N hn hp hM) ((restore D k hp).count*n) (fun _ => le_rfl) hn

theorem outlet_run (D : Divisor d) (k N : ℕ) (hn : 0<n) (hp : 0<p) (hM : 0<M)
    (X : Bank M (work d k p)) (Z : ZMat n)
    (h : ∀ i j : Fin n, X (clip hM (addr N 0 i.val j.val)) =
      BitVec.ofInt (work d k p) ((d:ℤ)^k * Z i j)) :
    ComputesBits (outlet D k N hn hp hM) (frame X) (table (ModularProduct.bits p Z)) := by
  unfold outlet table
  refine ComputesBits.tab _ hn (fun i => ?_)
  unfold outRow
  refine ComputesBits.tab _ hn (fun j => ?_)
  have hr := ComputesBits.entry (work_pos d k hp) (clip hM (addr N 0 i.val j.val)) (fun t => code (X t))
  rw [h i j] at hr
  exact (restore_run D k hp (Z i j)).comp hr

theorem outlet_print (D : Divisor d) (hl : Small l) (he : Small e) (hp : ∀ q, 0<e q)
    (hf : Fast f) (hg : Fast g) (hM : ∀ q, 0<g q) (hu : Fast u) (hn : ∀ q, 0<u q) :
    BinaryPrinted (fun q => outlet D (l q) (f q) (hn q) (hp q) (hM q)) := by
  have hw := (work_small d hl he).binary
  have hc := (restore_print D hl he hp).count
  have hx := nprod hg hw
  have ha := TMPair.unpair.fst
  have hb := TMPair.unpair.snd
  have hz := ha.comp ha
  refine BinaryPrinted.tab (D:=fun q => outRow D (l q) (f q) (hn q) (hp q) (hM q))
    hx (nprod hu he.binary) (nprod hc hu) hu (fun _ _ => le_rfl) hn ?_
  refine BinaryPrinted.tab (D:=fun q : ℕ =>
      outCell D (l q.unpair.1) (f q.unpair.1) (hp q.unpair.1) (hM q.unpair.1) q.unpair.2)
    (hx.comp ha) (he.binary.comp ha) (hc.comp ha) (hu.comp ha)
    (fun q => outCell_bound D (l q.unpair.1) (f q.unpair.1) (hp q.unpair.1) (hM q.unpair.1) q.unpair.2)
    (fun q => hn q.unpair.1) ?_
  exact outCell_print D (hl.comp hz) (he.comp hz) (fun q => hp q.unpair.1.unpair.1)
    (hf.comp hz) (hg.comp hz) (fun q => hM q.unpair.1.unpair.1)
    (hb.comp ha) hb

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Local
section

/-! # Reading either tick and reset lane in a single raw record -/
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

theorem advance_print (hf : Fast f) : BinaryPrinted (fun q => advance (f q)) := by
  have hm := frame_fast hf
  have hu := nplus (fast_const 1) hm
  have hy := BinaryPrinted.snd (fast_const 1) (fun q => frame_pos (f q))
  have hs (b : Bool) := (current_print f).pair (state_print hf b) hm (site_fast hf)
  have ha := (hs true).pair (routeAll_print hf) hm hm
  have hb := (hs false).pair (positiveZeros_print hm (fun q => route_pos (f q))) hm hm
  exact positiveChoose_print hu (half_fast hf) (BinaryPrinted.fst (fun _ => Nat.succ_pos 0) _)
    (ha.comp hy hu hm) (hb.comp hy hu hm)

abbrev Local (L : ℕ) := (Bool → Tick L) × (Bool → Bool)
def lane (b : Bool) (hn : 0<n) :=
  if b then BinaryMap.snd n hn else BinaryMap.fst hn n

theorem lane_run (b : Bool) (hn : 0<n) (x : Bool → Bits n) :
    ComputesBits (lane b hn) (join (x false) (x true)) (x b) := by
  cases b
  · exact ComputesBits.fst _ _ _
  exact ComputesBits.snd _ _ _

theorem lane_print (b : Bool) (hf : Fast f) (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => lane b (hn q)) := by
  cases b
  · exact BinaryPrinted.fst hn f
  exact BinaryPrinted.snd hf hn

def localSite (L : ℕ) (b : Bool) :=
  (site L).comp ((lane b (tick_pos L)).comp
    (BinaryMap.fst (Nat.add_pos_left (tick_pos L) (tick L)) 2))

def localFlag (L : ℕ) (b : Bool) :=
  (lane b (Nat.succ_pos 0)).comp (BinaryMap.snd (positiveTimeWidth L) (show 0<1+1 by decide))

theorem localSite_run (x : Local L) (b : Bool) :
    ComputesBits (localSite L b) (positiveRawBits x) (positiveSiteBits (CBuildPower.site L (x.1 b))) :=
  (site_run (x.1 b)).comp ((lane_run b (tick_pos L) (fun b => code (x.1 b))).comp
    (ComputesBits.fst _ _ _))

theorem localFlag_run (x : Local L) (b : Bool) :
    ComputesBits (localFlag L b) (positiveRawBits x) (positiveBool (x.2 b)) :=
  (lane_run b (Nat.succ_pos 0) (fun b => positiveBool (x.2 b))).comp (ComputesBits.snd _ _ _)

theorem localSite_print (hf : Fast f) (b : Bool) :
    BinaryPrinted (fun q => localSite (f q) b) :=
  (site_print hf).comp ((lane_print b (tick_fast hf) (fun _ => tick_pos _)).comp
    (BinaryPrinted.fst (fun _ => Nat.add_pos_left (tick_pos _) _) _) (raw_fast hf)
    (positiveTimeWidth_fast hf)) (raw_fast hf) (tick_fast hf)

theorem localFlag_print (hf : Fast f) (b : Bool) :
    BinaryPrinted (fun q => localFlag (f q) b) :=
  (lane_print b (fast_const 1) (fun _ => Nat.succ_pos 0)).comp
    (BinaryPrinted.snd (positiveTimeWidth_fast hf) (fun _ => by decide)) (raw_fast hf) (fast_const 2)

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Store
section

/-! # Assemble all site records, including the padded last cell -/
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

def psBackEnd (m r w : ℕ) := psDeckWidth m r w + 2 + psBackFee m r w
def psNextLo (m r w i : ℕ) :=
  if i+1<m then psPort r w (i+1) 3 else (fun _ _ _ : ℕ => psDeckWidth m r w)
def psBackOut (m r w i : ℕ) :=
  let p := pmWidth r w
  let write := pmWrite r w
  joinAt p (write (psPort r w i 0))
    (joinAt p (write (psHistory m r w (psBackwardReverse m i)))
      (joinAt p (write (psPort r w i 1))
        (joinAt p (write (psPort r w i 2))
          (joinAt p (write (psNextLo m r w i)) (write (psPort r w i 4))))))

theorem psDeck_lt (m r w : ℕ) : psDeckWidth m r w < psBackEnd m r w := by
  unfold psBackEnd;omega

theorem psNextLo_safe (m r w i : ℕ) :
    PMReady (psBackEnd m r w) r (2*w+4) (psNextLo m r w i) := by
  unfold psNextLo
  split
  · exact psPort_safe ‹_› (by decide) (psDeck_lt ..).le
  · exact fun _ _ _ _ _ _ => psDeck_lt ..

theorem psNextLo_read (hv : AtBits v 0 (psDeck Q)) (hz : FixedPair v (psDeckWidth m r w))
    (i : Fin m) :
    PMRead v (psNextLo m r w i.val) (psAhead Q i) := by
  unfold psNextLo psAhead
  by_cases h : i.val+1<m
  · rw [if_pos h,dif_pos h]
    exact (psPort_read hv ⟨_,h⟩).lo
  · rw [if_neg h,dif_neg h]
    exact fun _ _ => zero_stores hz _

theorem psRight_safe (hi : i<m) (r w : ℕ) :
    PMReady (psBackEnd m r w) r (2*w+4) (psHistory m r w (psBackwardReverse m i)) := by
  have hu : psBackwardReverse m i ≤ m-1 := by unfold psBackwardReverse; omega
  exact (psHistory_before m r w _).lift (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)

theorem psBackOut_safe (m r w : ℕ) :
    Available (psBackEnd m r w) m (psSiteWidth r w) (psBackOut m r w) := by
  intro i hi
  have hn := (psDeck_lt m r w).le
  exact join_safe (pmWrite_safe (psPort_safe hi (by decide) hn))
    (join_safe (pmWrite_safe (psRight_safe hi _ _))
      (join_safe (pmWrite_safe (psPort_safe hi (by decide) hn))
        (join_safe (pmWrite_safe (psPort_safe hi (by decide) hn))
          (join_safe (pmWrite_safe (psNextLo_safe m r w i))
            (pmWrite_safe (psPort_safe hi (by decide) hn))))))

theorem psBackOut_read (hr : 0<r) (hv : AtBits v 0 (psDeck Q))
    (hz : FixedPair v (psDeckWidth m r w))
    (hh : Runs (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) v)
    (i : Fin m) :
    Reads v (psBackOut m r w i.val) (psSite Q i) := by
  have hu := psPort_read hv i
  exact (pmWrite_read hu.main).joined
    ((pmWrite_read (psRight_run hr hv hz hh i)).joined
      ((pmWrite_read hu.off).joined ((pmWrite_read hu.on).joined
        ((pmWrite_read (psNextLo_read hv hz i)).joined (pmWrite_read hu.hi)))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match
section

/-! # Algorithm 4.2. Overlap and distance after sorting on padded physical registers

The route recorded by the sorter is exactly the complete history of the refinement.
The strictly ordered records account for all but the collision bound. The remaining
amplitudes are nonnegative and therefore cannot decrease the real overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model RefineCode RefineMatch RefineKeys
open LabelConversion (Packed Tableau)
open NandCompiler (join)
open SmallCycleControl (bits)
open Tableaux (SYT Refines)
open scoped Classical
variable {n d h N : ℕ}

open Finset
open scoped InnerProductSpace

theorem psMatch_overlap (J : Tableau n d) (h N : ℕ) :
    1 - (n:ℝ)^2 / (2 * (2:ℝ)^h) ≤
      (⟪∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) • basisPad N (psSorted J K),
        ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
          ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
            basisPad N (join (join (decodeData J) (psKeys K))
              (rfWord n (bits n) (rfHistory n T)))⟫_ℂ).re := by
  let x := fun K : Keys n h => Reach.zeroFill N (psSorted J K)
  let y := fun p : SYT J.1 × Keys n h => Reach.zeroFill N
    (join (join (decodeData J) (psKeys p.2)) (rfWord n (bits n) (rfHistory n p.1)))
  let a := fun K : Keys n h => Real.sqrt (weight (sites J) K)
  let b := fun K : Keys n h => Real.sqrt (weight (consecutive J) K)
  let c := (Canonical.vectors J.1 J.2).coeff
  suffices hi : 1 - (n:ℝ)^2 / (2 * (2:ℝ)^h) ≤
      (⟪vec x a,vec y (fun p => c p.1 * b p.2)⟫_ℂ).re by
    rw [vec_prod] at hi
    exact hi
  refine le_trans ?_ (matched_inner x a y (fun p => c p.1 * b p.2)
    (fun _ => Real.sqrt_nonneg _) ?_ (fun p => good J p.2) ?_)
  · dsimp only [b,c]
    rw [reference_mass]
    apply (RefineDenominator.mass J h).trans_eq
    exact sum_congr rfl fun K hK => (consecutive_weight J K (mem_filter.mp hK).2).symm
  · rintro ⟨T,K⟩
    refine mul_nonneg ?_ (Real.sqrt_nonneg _)
    by_cases ht : Refines J.2 T
    · exact ((Canonical.vectors J.1 J.2).positive T ht).le
    · exact ((Canonical.vectors J.1 J.2).support T ht).ge
  · rintro ⟨T,K⟩ hk hn
    have ht : Refines J.2 T := by
      by_contra ht
      exact hn (by simp only [c,(Canonical.vectors J.1 J.2).support T ht,zero_mul])
    refine ⟨unsort J T K,?_,unsort_amplitude J T ht K hk⟩
    exact congrArg (Reach.zeroFill N) (psSorted_unsort J T ht K hk)

theorem psMatch_distance_sq (J : Tableau n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h + n * bits n ≤ N) :
    ‖(∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) • basisPad N (psSorted J K)) -
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
          basisPad N (join (join (decodeData J) (psKeys K))
            (rfWord n (bits n) (rfHistory n T))))‖ ^ 2 ≤ (n:ℝ)^2 / (2:ℝ)^h := by
  rw [norm_sub_sq (𝕜 := ℂ),psSorted_norm J h hN,psReference_norm J h hN,RCLike.re_to_complex]
  have he := psMatch_overlap J h N
  rw [mul_comm (2:ℝ) ((2:ℝ)^h),← div_div] at he
  linarith

theorem psMatch_distance (J : Tableau n d) (L : ℕ)
    (hN : compactCellsSize n d + n*(4*L) + n * bits n ≤ N) :
    ‖(∑ K : Keys n (4*L), (Real.sqrt (weight (sites J) K):ℂ) • basisPad N (psSorted J K)) -
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        ∑ K : Keys n (4*L), (Real.sqrt (weight (consecutive J) K):ℂ) •
          basisPad N (join (join (decodeData J) (psKeys K))
            (rfWord n (bits n) (rfHistory n T))))‖ ≤ (n:ℝ) / ((2:ℝ)^L)^2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (psMatch_distance_sq J (4*L) hN).trans_eq ?_
  rw [mul_comm 4 L,pow_mul]
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Matrix
section

/-! # Independent count scans for all candidate cells -/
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

abbrev StripMatrix := ℕ → ℕ → RfArg → ℕ → ℕ

def stripRate (n w : ℕ) (p : WordExpr RfArg) := eUnit w p*n
def stripMatrixFee (n w : ℕ) (p : WordExpr RfArg) := stripRate n w p*n
def stripMatrixRows (N z n w : ℕ) (p : WordExpr RfArg) (D : StripMatrix) :=
  tile (stripRate n w p) (fun j => eRows (N+stripRate n w p*j) z w p (D j))
def stripMatrixPort (N z n w : ℕ) (p : WordExpr RfArg) (j : ℕ) :=
  ePort (N+stripRate n w p*j) z w p n

def stripStores (v : ℕ → Bool) (n w : ℕ) (B : DataBank) (X : ℕ → ℕ) :=
  ∀ j<n, Stores v (B j) (BitVec.ofNat w (X j))

variable {D : StripMatrix} {p : WordExpr RfArg}

theorem stripMatrix_safe (hz : z+2≤N) (hw : 0<w)
    (hb : ∀ j<n, ∀ i<n, ∀ x, Accepts N w (D j i x)) (p : WordExpr RfArg) :
    Live N (stripMatrixFee n w p) (stripMatrixRows N z n w p D) := by
  apply tile_safe
  intro j hj
  have hl : N≤N+stripRate n w p*j := Nat.le_add_right _ _
  exact eRows_safe p (hz.trans hl) hw (fun i hi x => (hb j hj i hi x).weaken hl)

theorem stripMatrix_before (hz : z+2≤N) (n w : ℕ) (p : WordExpr RfArg) :
    Available (N+stripMatrixFee n w p) n w (stripMatrixPort N z n w p) := by
  intro j hj
  have hl : N≤N+stripRate n w p*j := Nat.le_add_right _ _
  refine (ePort_before (hz.trans hl) w p n).weaken ?_
  change N+stripRate n w p*j+stripRate n w p ≤ _
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) N

theorem stripMatrix_run {H : ℕ → ℕ → RfArg → BitVec w} {P : ℕ → ℕ → Prop}
    [∀ j, DecidablePred (P j)] (hz : FixedPair v z) (hw : 0<w)
    (hb : ∀ j<n, ∀ i<n, ∀ x, Stores v (D j i x) (H j i x))
    (hp : ∀ j<n, ∀ i<n, ExprFlag (H j i) p (P j i))
    (hr : Runs N (stripMatrixFee n w p) (stripMatrixRows N z n w p D) v) :
    stripStores v n w (stripMatrixPort N z n w p) (fun j => stripCount n (P j)) := by
  intro j hj
  have he := (eRows_run (Z:=fun i => if P j i then (1:ℤ) else 0) p hz hw
    (hb j hj) (hp j hj) (tile_run hr j hj)).2
  rw [stripCount_sum,BitVec.ofInt_natCast] at he
  exact he

theorem stripRate_fast (hn : Fast f) (hw : Fast g) (p : WordExpr RfArg) :
    Fast (fun q => stripRate (f q) (g q) p) :=
  nprod (eUnit_fast p hw) hn

theorem stripMatrixFee_fast (hn : Fast f) (hw : Fast g) (p : WordExpr RfArg) :
    Fast (fun q => stripMatrixFee (f q) (g q) p) :=
  nprod (stripRate_fast hn hw p) hn

theorem stripMatrixPort_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast g)
    (p : WordExpr RfArg) :
    BinaryBank (fun q => stripMatrixPort (a q) (b q) (f q) (g q) p) :=
  fun {_} hj => ePort_fast p (nplus hN (nprod (stripRate_fast hn hw p) hj)) hz hw hn

theorem stripMatrixRows_fast {Q : ℕ → StripMatrix} (hN : Fast a) (hz : Fast b)
    (hn : Fast f) (hw : Fast g) (p : WordExpr RfArg)
    (hq : ∀ {j i}, Fast j → Fast i → ∀ x, TableBits (fun q => Q q (j q) (i q) x)) :
    TableRows (fun q => stripMatrixRows (a q) (b q) (f q) (g q) p (Q q)) := by
  intro i hi
  apply tile_fast (stripRate_fast hn hw p) hi
  intro j r hj hr
  exact eRows_fast p (nplus hN (nprod (stripRate_fast hn hw p) hj)) hz hw (hq hj) hr

end FourierSchur.SmallUniform

end
end
