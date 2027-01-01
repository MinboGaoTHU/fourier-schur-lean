import FourierSchur.Uniformity.BranchLevelProduct

-- Small Uniform Chronology Branch Sign TM
section

/-! # Uniform printability of the complete signed threshold comparator -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

variable {a₀ : ℕ → ℕ}

theorem entryCount_fast (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => entryCount (e q) (g q) (h q)) :=
  nplus (modeScanFee_fast he hg)
    (nplus (judgeFee_fast (nplus hg (fast_const 2)) he hh) (fast_const 4))

theorem entryFlag_fast (hl : Fast l) (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => entryFlag (l q) (e q) (g q) (h q)) :=
  nplus (nplus (nplus hl (modeScanFee_fast he hg))
    (judgeFee_fast (nplus hg (fast_const 2)) he hh)) (fast_const 3)

theorem coherentRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hh : Fast h) (ha : Fast a₀) (hd : SpanTable D) (ht : TableBits T) :
    TableRows (fun q => coherentRows (l q) (f q) (e q) (g q) (h q) (a₀ q) (D q) (T q)) := by
  have hs := modeScanFee_fast he hg
  have hm := nplus hg (fast_const 2)
  have hj := judgeFee_fast hm he hh
  have hn := nplus hl hs
  have hp := nplus hn hj
  intro i hi
  refine concat_fast hs (modeScanRows_fast hl hf he hg hd) ?_ hi
  intro j hu
  exact concat_fast hj
    (judgeRows_fast hn hf hm he hh (fun {_} hi => bindArgs_fast hl hf he hg hd hi) ht)
    (fun {_} hk => select_fast hp (modeScanPort_fast hl hf he hg hd (fast_const 3))
      ha (judgeAddr_fast hn hf hm he hh ht) hk) hu

def scanConstant :=
  (exprCap eCut+10) + ((exprCap ePickTop+10) + ((exprCap ePickMid+10) +
    ((exprCap eBad+10) + exprCap modeExpr)))

theorem eUnit_cost {α : Type} (p : WordExpr α) (w : ℕ) (h : m≤d+2) :
    eUnit w p*m ≤ (exprCap p+10)*((w+1)^2*(d+2)) := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (eUnit_bound p w) h

theorem cost_join {a b i j n : ℕ} (ha : a≤ i*n) (hb : b≤j*n) : a+b≤(i+j)*n := by
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hb

theorem modeScan_cost (w d : ℕ) :
    modeScanFee w d ≤ scanConstant*((w+1)^2*(d+2)) := by
  have he : exprFee w modeExpr ≤ exprCap modeExpr*((w+1)^2*(d+2)) :=
    (expr_bound _ _).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))
  exact cost_join (eUnit_cost eCut w (le_refl (d+2))) (cost_join
    (eUnit_cost ePickTop w (show d+1≤d+2 by omega))
    (triple_cost (eUnit_cost ePickMid w (show d+1≤d+2 by omega))
      (eUnit_cost eBad w (show d+1≤d+2 by omega)) he))

def entryConstant := scanConstant + (4*judgeConst+4)

theorem entry_cost (hw : 0<w) (d p : ℕ) :
    entryCount w d p ≤ entryConstant*((d+2)*(w+2*p+3))^2 := by
  let M := (d+2)*(w+2*p+3)
  have hm : judgeWidth (d+2) w p+1 ≤ M := by
    unfold judgeWidth M
    nlinarith
  have h₁ : modeScanFee w d ≤ scanConstant*M^2 := by
    apply (modeScan_cost w d).trans
    apply Nat.mul_le_mul_left
    unfold M
    rw [Nat.mul_pow,Nat.mul_comm]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
  have h₂ : judgeFee (d+2) w p ≤ 4*judgeConst*M^2 := by
    apply (judge_cost (by omega) hw p).trans
    rw [Nat.mul_pow,show 2^2=4 by decide,← Nat.mul_assoc,Nat.mul_comm judgeConst]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
  have h₃ : 4≤4*M^2 := by
    have : 0<M := by omega
    nlinarith
  exact triple_cost h₁ h₂ h₃

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Deck
section

/-! # Concrete layout of the two GT controls and the row, threshold and sign registers -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

def upperWidth (d w : ℕ) := (d+3)*w
def controlWidth (d w : ℕ) := upperWidth d w + upperWidth d w
def deckWidth (d w a p : ℕ) := controlWidth d w + (a + (a + (p+1)))
def deckTop (d w : ℕ) (B : ℕ → ℕ) : Bits (upperWidth d w) :=
  code (Packed.mk (fun r : Fin (d+3) => BitVec.ofNat w (B r.val)))
def deckKey (d w : ℕ) (B C : ℕ → ℕ) := join (deckTop d w B) (deckTop d w C)
def deckWord (d w : ℕ) (B C : ℕ → ℕ) (j i : BitVec a) (t : BitVec p) (c : Bool) :
    Bits (deckWidth d w a p) :=
  join (deckKey d w B C) (join (code j) (join (code i) (join (code t) (fun _ : Fin 1 => c))))

def deckField (d w a p r : ℕ) : SpanArg → ℕ → ℕ
  | .dim => fixedWord (deckWidth d w a p) d
  | .index => fixedWord (deckWidth d w a p) r
  | .row => zeroHigh (deckWidth d w a p) a (fun i => controlWidth d w + a + i)
  | .col => zeroHigh (deckWidth d w a p) a (fun i => controlWidth d w + i)
  | .top => wordAt 0 w r
  | .next => wordAt 0 w (r+1)
  | .mid => wordAt (upperWidth d w) w r
def deckT (d w a : ℕ) (i : ℕ) := controlWidth d w + a + a + i
def deckF (d w a p : ℕ) := deckT d w a p

theorem deck_ready (d w a p : ℕ) :
    SpanReady (deckWidth d w a p+2) w d (deckField d w a p) := by
  have hl : 0+upperWidth d w ≤ deckWidth d w a p + 2 := by unfold deckWidth controlWidth;omega
  have hr : upperWidth d w + upperWidth d w ≤ deckWidth d w a p + 2 := by
    unfold deckWidth controlWidth;omega
  have hz : deckWidth d w a p < deckWidth d w a p + 2 := by omega
  intro r h i
  cases i with
  | dim | index => exact fixedWord_safe _ _ _
  | row => exact zeroHigh_safe hz ((seq_at (controlWidth d w+a) a).weaken
      (by unfold deckWidth;omega)) _
  | col => exact zeroHigh_safe hz ((seq_at (controlWidth d w) a).weaken
      (by unfold deckWidth;omega)) _
  | top => exact (wordAt_before 0 (d+3) w r (by omega)).weaken hl
  | next => exact (wordAt_before 0 (d+3) w (r+1) (by omega)).weaken hl
  | mid => exact (wordAt_before (upperWidth d w) (d+3) w r (by omega)).weaken hr

theorem deckT_ready (d w a p : ℕ) : Accepts (deckWidth d w a p+2) p (deckT d w a) :=
  (seq_at (controlWidth d w + a + a) p).weaken (by unfold deckWidth;omega)
theorem deckF_ready (d w a p : ℕ) : deckF d w a p < deckWidth d w a p+2 := by
  unfold deckF deckT deckWidth
  omega

theorem deckTop_store (h : AtBits v z (deckTop d w B)) (hr : r<d+3) :
    Stores v (wordAt z w r) (BitVec.ofNat w (B r)) :=
  stores_code.mpr (packed_at (P:=Packed.mk (fun r : Fin (d+3) => BitVec.ofNat w (B r.val)))
    h ⟨r,hr⟩)

theorem deckWord_store (h : AtBits v 0 (deckWord d w B C j₀ i₀ t₁ coin))
    (hz : FixedPair v (deckWidth d w a p)) (ha : a≤w) :
    SpanRead v w d (deckField d w a p) B C i₀.toNat j₀.toNat ∧
      Stores v (deckT d w a) (BitVec.ofNat p t₁.toNat) ∧ v (deckF d w a p)=coin := by
  have ht := at_join.mp h
  obtain ⟨hb,hc⟩ := at_join.mp ht.1
  obtain ⟨hj,hi⟩ := at_join.mp ht.2
  obtain ⟨hi,hp⟩ := at_join.mp hi
  obtain ⟨hp,hf⟩ := at_join.mp hp
  rw [Nat.zero_add] at hc hj hi hp hf
  have hz' {l : ℕ} {x : BitVec a} (hx : AtBits v l (code x)) :
      Stores v (zeroHigh (deckWidth d w a p) a (fun i => l+i)) (BitVec.ofNat w x.toNat) := by
    have hh := zeroHigh_stores hz (stores_code.mpr
      (show Reads v (fun i => l+i) (code x) from hx)) w
    have he : x.setWidth w=BitVec.ofNat w x.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth_of_le ha,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) ha))]
    rw [he] at hh
    exact hh
  refine ⟨?_,?_,hf 0⟩
  · intro r hr y
    cases y with
    | dim | index => exact const_stores hz _ w
    | row => exact hz' hi
    | col => exact hz' hj
    | top => exact deckTop_store hb (show r<d+3 by omega)
    | next => exact deckTop_store hb (show r+1<d+3 by omega)
    | mid => exact deckTop_store hc (show r<d+3 by omega)
  · rw [show BitVec.ofNat p t₁.toNat=t₁ by exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt t₁.isLt)]
    exact stores_code.mpr hp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Deck Map
section

/-! # Two clean output bits for phase kickback with explicit bit generation -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

def deckMap (d a p : ℕ) (hw : 3<w) : BinaryMap (deckWidth d w a p) 2 where
  count := 2 + entryCount w d p
  rows := concatAt 2 firstPair
    (coherentRows (deckWidth d w a p+2) (deckWidth d w a p) w d p (deckF d w a p)
      (deckField d w a p) (deckT d w a))
  out := fun _ => entryFlag (deckWidth d w a p+2) w d p
  pos := by decide
  safe := concat_safe (firstPair_safe _) (entry_safe le_rfl hw (deck_ready _ _ _ _)
    (deckT_ready _ _ _ _) (deckF_ready _ _ _ _))
  ready := fun _ _ => by rw [← Nat.add_assoc];exact entry_before _ _ _ _

theorem deckMap_run (hw : 3<6*b) (ha : a≤6*b) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C i₀.toNat j₀.toNat) :
    ComputesBits (deckMap d a p hw) (deckWord d (6*b) B C j₀ i₀ t₁ coin)
      (fun _ => slotBit d B C i₀.toNat j₀.toNat (2^p) t₁.toNat coin) := by
  intro v hv hr i
  obtain ⟨h₁,h₂⟩ := concat_run hr
  have hz := firstPair_run h₁
  obtain ⟨he,ht,hc⟩ := deckWord_store hv hz ha
  have hh := entry_run hz hb hf he ht t₁.isLt h₂
  rw [hc] at hh
  exact hh

variable {a' b'₀ d' p' : ℕ → ℕ}

theorem upperWidth_fast (hd : Fast d') (he : Fast e) :
    Fast (fun q => upperWidth (d' q) (e q)) := nprod (nplus hd (fast_const 3)) he

theorem controlWidth_fast (hd : Fast d') (he : Fast e) :
    Fast (fun q => controlWidth (d' q) (e q)) :=
  nplus (upperWidth_fast hd he) (upperWidth_fast hd he)

theorem deckWidth_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => deckWidth (d' q) (e q) (a' q) (p' q)) :=
  nplus (controlWidth_fast hd he) (nplus ha (nplus ha (nplus hp (fast_const 1))))

theorem deckField_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    SpanTable (fun q => deckField (d' q) (e q) (a' q) (p' q)) := by
  have hz := deckWidth_fast hd he ha hp
  have hc := controlWidth_fast hd he
  intro i hi r j hj
  cases r with
  | dim => exact fixedWord_fast hz hd hj
  | index => exact fixedWord_fast hz hi hj
  | row =>
    exact zeroHigh_fast (S:=fun q j => controlWidth (d' q) (e q) + a' q + j)
      hz ha (fun {_} hk => nplus (nplus hc ha) hk) hj
  | col =>
    exact zeroHigh_fast (S:=fun q j => controlWidth (d' q) (e q) + j)
      hz ha (fun {_} hk => nplus hc hk) hj
  | top => exact wordAt_fast (fast_const 0) he hi hj
  | next => exact wordAt_fast (fast_const 0) he (nplus hi (fast_const 1)) hj
  | mid => exact wordAt_fast (upperWidth_fast hd he) he hi hj

theorem deckRows_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p')
    (hw : ∀ q, 3<e q) :
    TableRows (fun q => (deckMap (d' q) (a' q) (p' q) (hw q)).rows) := by
  have hz := deckWidth_fast hd he ha hp
  have hs := nplus (nplus (controlWidth_fast hd he) ha) ha
  have ht : TableBits (fun q => deckT (d' q) (e q) (a' q)) := fun {_} hi => nplus hs hi
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (coherentRows_fast (nplus hz (fast_const 2)) hz he hd hp (nplus hs hp)
      (deckField_fast hd he ha hp) ht) hi

theorem deckMap_print (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p')
    (hw : ∀ q, 3<e q) :
    BinaryPrinted (fun q => deckMap (d' q) (a' q) (p' q) (hw q)) := by
  refine ⟨nplus (fast_const 2) (entryCount_fast he hd hp),?_,?_⟩
  · exact deckRows_fast (hd.comp TMPair.unpair.fst) (he.comp TMPair.unpair.fst)
      (ha.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst) (fun q => hw q.unpair.1)
  · intro i _
    exact (entryFlag_fast (nplus (deckWidth_fast hd he ha hp) (fast_const 2)) he hd hp).comp
      TMPair.unpair.fst

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Kick
section

/-! # Clean, uniformly generated binary phase kickback -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

variable {L : ℕ → ℕ} {G : ∀ q, BinaryMap (L q) 2}

abbrev kickRoom (F : BinaryMap n 2) := n+(2+(F.count+3))

theorem kick_fit (F : BinaryMap n 2) : n+2+F.count+3 ≤ kickRoom F := by
  unfold kickRoom
  omega

def kickLeft (F : BinaryMap n 2) : Fin (kickRoom F) :=
  right n _ (left 2 (F.count+3) 0)

def kickRight (F : BinaryMap n 2) : Fin (kickRoom F) :=
  right n _ (left 2 (F.count+3) 1)

theorem kick_ne (F : BinaryMap n 2) : kickLeft F ≠ kickRight F := by
  intro h
  have he := congrArg Fin.val h
  change n+0=n+1 at he
  omega

def kick (F : BinaryMap n 2) : Circuit (kickRoom F) :=
  let c := mapEmit F (kick_fit F)
  c ++ [pairedSign (kickLeft F) (kickRight F) (kick_ne F)] ++ dagger c

theorem kick_cost (F : BinaryMap n 2) : (kick F).length ≤ 24*F.count+5 := by
  have hm : (mapEmit F (kick_fit F)).length ≤ 12*F.count+2 :=
    (window_cost (bridgeSlot F (kick_fit F)) F.safe F.ready).2
  simp only [kick,List.length_append,List.length_singleton,dagger_cost]
  omega

theorem kick_run {F : BinaryMap n 2} {x : Bits n} {b : Bool}
    (hf : ComputesBits F x (fun _ => b)) :
    run (kick F) (ket (join x (zeros (2+(F.count+3))))) =
      (boolPhase b:ℂ) • ket (join x (zeros (2+(F.count+3)))) := by
  let s := join x (zeros (2+(F.count+3)))
  let C := mapEmit F (kick_fit F)
  obtain ⟨hx,hy,hz⟩ := all_input (m:=2) (t:=F.count+3) x
  obtain ⟨z,hr,hs⟩ := window_transfer (bridgeSlot F (kick_fit F)) F.safe F.ready hf
    s hx (blank_weaken hz (Nat.le_add_right _ _))
  have ht : run C (ket s) = ket (join x (join (fun _ : Fin 2 => b) (zeros (F.count+3)))) :=
    hr.trans (congrArg ket (all_output hs.2 (xor_load hs hy)))
  change run (C ++ [_] ++ dagger C) (ket s) = (boolPhase b:ℂ) • ket s
  rw [run_append,run_append,ht,pairedSign_run,kickLeft,kickRight,join_right,join_right,
    join_left,join_left,Bool.and_self,map_smul,← ht,run_dagger,LinearIsometryEquiv.symm_apply_apply]
  cases b <;> simp [boolPhase]

theorem kickRoom_fast (hl : Fast L) (hg : BinaryPrinted G) :
    Fast (fun q => kickRoom (G q)) := nplus hl (nplus (fast_const 2) (nplus hg.count (fast_const 3)))

theorem kick_print (hl : Fast L) (hg : BinaryPrinted G) :
    Uniform parameters (fun q => kickRoom (G q)) (fun q => kick (G q)) := by
  have hw := kickRoom_fast hl hg
  have hc := mapEmit_print hl (fast_const 2) hw hg (fun q => kick_fit (G q))
  have hs := pairedSign_print (fun q => kick_ne (G q)) hw
    (show Fast (fun q => (kickLeft (G q)).val) from nplus hl (fast_const 0))
    (show Fast (fun q => (kickRight (G q)).val) from nplus hl (fast_const 1))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hc hs) (TMAdjoint.uniform_dagger hc)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Draw
section

/-! # A coherent uniform sample of both an address and its signed dyadic ordinate -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

def drawScale (m : ℕ) := ((Real.sqrt 2:ℂ)^m)⁻¹

theorem drawScale_sq (m : ℕ) : star (drawScale m) * drawScale m = ((2:ℂ)^m)⁻¹ := by
  have he : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [drawScale,star_inv₀,star_pow,Complex.star_def,Complex.conj_ofReal,
    ← mul_inv,← mul_pow,he]

abbrev DrawPoint (a p : ℕ) := Fin (2^a) × Fin (2^p) × Bool
abbrev drawWidth (a p : ℕ) := a+(p+1)

def drawCode (a p : ℕ) : DrawPoint a p ≃ Bits (drawWidth a p) :=
  Equiv.ofBijective (fun z => code (BitVec.ofFin z.1,BitVec.ofFin z.2.1,z.2.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨i,t,c⟩ ⟨j,u,d⟩ h
      have he := BitCircuit.Encoding.inj h
      exact congrArg (fun z : BitVec a × BitVec p × Bool => (z.1.toFin,z.2.1.toFin,z.2.2)) he,
      by simp [DrawPoint,Bits,drawWidth,Nat.pow_add]⟩)

theorem drawCode_value (i : BitVec a) (t : BitVec p) (coin : Bool) :
    drawCode a p (i.toFin,t.toFin,coin) =
      join (code i) (join (code t) (fun _ : Fin 1 => coin)) := by
  change code (i,t,coin) = _
  rw [code_pair,code_pair]
  rfl

def draw (n a p : ℕ) := carry n (carry a (BinaryQFT.transform (drawWidth a p)))

theorem draw_cost (n a p : ℕ) :
    (draw n a p).length ≤ (drawWidth a p)^2+drawWidth a p := by
  rw [draw,carry,place_length,carry,place_length]
  exact BinaryQFT.transform_cost _

theorem drawWidth_fast (ha : Fast a') (hp : Fast p') :
    Fast (fun q => drawWidth (a' q) (p' q)) := nplus ha (nplus hp (fast_const 1))

theorem draw_print (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Uniform parameters (fun q => n' q + (a' q + drawWidth (a' q) (p' q)))
      (fun q => draw (n' q) (a' q) (p' q)) :=
  carry_uniform (carry_uniform (uniform_reindex uniform_binary (drawWidth_fast ha hp)) ha) hn

theorem draw_slot (x : Bits n) (y : Bits m) :
    slot (turn (flat n m)) x (ket y) = ket (join x y) := by
  rw [slot_ket,pack_turn]
  rfl

theorem draw_run (x : Bits n) (j : BitVec a) (p : ℕ) :
    run (draw n a p) (ket (join x (join (code j) (zeros (drawWidth a p))))) =
      drawScale (drawWidth a p) • ∑ z : DrawPoint a p,
        ket (join x (join (code j) (drawCode a p z))) := by
  let m := drawWidth a p
  have hk (y : Bits m) : run (BinaryQFT.transform m) (ket (zeros m)) y = drawScale m := by
    have h := BinaryQFT.transform_entry (zeros m) y
    rw [SmallErase.number_empty,Errors.kernel,Errors.phase] at h
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,Complex.exp_zero,one_div] at h
    exact h
  rw [Equiv.sum_comp (drawCode a p) (fun y => ket (join x (join (code j) y))),
    ← draw_slot,← draw_slot,draw,carry,slot_run,carry,slot_run,← NandCompiler.expand
      (run (BinaryQFT.transform m) (ket (zeros m)))]
  simp only [map_sum,map_smul,hk,Finset.smul_sum,draw_slot]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Mirror
section

/-! # Uniform physical exchange of the two channel registers with arbitrary threshold bits -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

abbrev sampleWidth (n a p : ℕ) := n+(a+drawWidth a p)

def mirrorTaps (n a : ℕ) := joinAt n id
  (joinAt a (fun i => n+a+i) (joinAt a (fun i => n+i) (fun i => n+a+a+i)))

theorem mirror_safe (n a p : ℕ) :
    Accepts (sampleWidth n a p+2) (sampleWidth n a p) (mirrorTaps n a) :=
  join_safe ((seq_safe n).weaken (by unfold sampleWidth drawWidth;omega))
    (join_safe ((seq_at (n+a) a).weaken (by unfold sampleWidth drawWidth;omega))
      (join_safe ((seq_at n a).weaken (by unfold sampleWidth drawWidth;omega))
        ((seq_at (n+a+a) (p+1)).weaken (by unfold sampleWidth drawWidth;omega))))

theorem mirror_rule (v : Bits n) (x y : Bits a) (z : Bits (p+1)) :
    (tapRule (mirror_safe n a p)).Maps (join v (join x (join y z)))
      (join v (join y (join x z))) := by
  intro r hr _
  simp only [at_join,Nat.zero_add] at hr
  exact (reads_seq hr.1).joined
    ((reads_at hr.2.2.1).joined ((reads_at hr.2.1).joined (reads_at hr.2.2.2)))

theorem mirror_fast (hn : Fast n') (ha : Fast a') :
    TableBits (fun q => mirrorTaps (n' q) (a' q)) := by
  have hh {g : ℕ → ℕ} (hg : Fast g) : TableBits (fun q i => g q + i) :=
    fun {_} hi => nplus hg hi
  intro j hj
  exact joinAt_fast hn literalTable (joinAt_fast ha (hh (nplus hn ha))
    (joinAt_fast ha (hh hn) (hh (nplus (nplus hn ha) ha)))) hj

theorem sampleWidth_pos (n a p : ℕ) : 0 < sampleWidth n a p := by
  unfold sampleWidth drawWidth
  omega

theorem sampleWidth_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => sampleWidth (n' q) (a' q) (p' q)) :=
  nplus hn (nplus ha (drawWidth_fast ha hp))

abbrev mirrorBound (n a p N : ℕ) := sampleWidth n a p + sampleWidth n a p + 2 < N

def mirrorPair (h : mirrorBound n a p N) : Circuit N :=
  wireBridge (tapRule (mirror_safe n a p)) (tapRule (mirror_safe n a p))
    (sampleWidth_pos n a p) (sampleWidth_pos n a p) h

theorem mirrorPair_run (h : mirrorBound n a p N)
    (v : Bits n) (x y : Bits a) (z : Bits (p+1)) :
    run (mirrorPair h) (basisPad N (join v (join x (join y z)))) =
      basisPad N (join v (join y (join x z))) := by
  have ht : sampleWidth n a p ≤ N := by unfold mirrorBound at h;omega
  rw [basisPad_eq ht,basisPad_eq ht]
  exact wireBridge_run _ _ _ _ _ (mirror_rule v x y z) (mirror_rule v y x z)

theorem mirrorPair_fee (h : mirrorBound n a p N) :
    (mirrorPair h).length ≤ 24*2 + sampleWidth n a p + 2*sampleWidth n a p :=
  (wireBridge_fee (tapRule (mirror_safe n a p)) (tapRule (mirror_safe n a p))
    (sampleWidth_pos n a p) (sampleWidth_pos n a p) h).2

theorem mirrorPair_print (hn : Fast n') (ha : Fast a') (hp : Fast p') (hN : Fast N')
    (h : ∀ q, mirrorBound (n' q) (a' q) (p' q) (N' q)) :
    Uniform parameters N' (fun q => mirrorPair (h q)) := by
  have hs := sampleWidth_fast hn ha hp
  have hd : TableBits (fun q : ℕ => mirrorTaps (n' q.unpair.1) (a' q.unpair.1)) := mirror_fast (hn.comp TMPair.unpair.fst) (ha.comp TMPair.unpair.fst)
  have hr := tapRule_print (fun q => mirror_safe (n' q) (a' q) (p' q)) hd
  exact wireBridge_print hs hs (fast_const 2) hN hr hr
    (fun _ => sampleWidth_pos _ _ _) (fun _ => sampleWidth_pos _ _ _) h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Phase Word
section

/-! # Phase response on arbitrary control words and its exact reduction on bounded GT rows -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

theorem rowAgreement {v w : ℕ → Bool} {r : Step} (hr : permitted n r)
    (hv : ∀ i<n, v i = w i) : valueAt v r = valueAt w r := by
  unfold valueAt
  split
  · rfl
  · rename_i h
    obtain ⟨ha,hb⟩ := hr (Bool.eq_false_iff.mpr h)
    rw [hv _ ha,hv _ hb]

noncomputable def sampleTape (x : Bits n) (r : ℕ → Step) : ℕ → ℕ → Bool
  | 0 => observe x
  | k+1 => fun i => if i = n+k then valueAt (sampleTape x r k) (r k)
      else sampleTape x r k i

theorem sampleTape_run (x : Bits n) {r : ℕ → Step} (h : Live n m r) :
    AtBits (sampleTape x r m) 0 x ∧ Runs n m r (sampleTape x r m) := by
  induction m with
  | zero => exact ⟨read_all x,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨hx,hr⟩ := ih (fun i hi => h i (by omega))
    have hp : ∀ i<n+m, sampleTape x r (m+1) i = sampleTape x r m i := by
      intro i hi
      simp only [sampleTape,if_neg hi.ne]
    refine ⟨fun i => (hp _ (by omega)).trans (hx i),?_⟩
    intro i hi
    rw [rowAgreement (h i hi) (fun j hj => hp j (by omega))]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
    · exact (hp _ (by omega)).trans (hr _ he)
    · simp [sampleTape]

theorem sampleTape_eq (x : Bits n) {r : ℕ → Step} (h : Live n m r)
    (hx : AtBits v 0 x) (hr : Runs n m r v) :
    ∀ i<n+m, v i = sampleTape x r m i := by
  obtain ⟨hy,hs⟩ := sampleTape_run x h
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases he : i<n
    · simpa only [Nat.zero_add] using (hx ⟨i,he⟩).trans (hy ⟨i,he⟩).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt he)
    have hj : j<m := by omega
    rw [hr _ hj,hs _ hj]
    exact rowAgreement (h _ hj) (fun l hl => ih l hl (by omega))

def phaseWord (hw : 3<w) (x : Bits (deckWidth d w a p)) : Bool :=
  let F := deckMap d a p hw
  sampleTape x F.rows F.count (F.out 0)

theorem phaseWord_result (hw : 3<w) (x : Bits (deckWidth d w a p)) :
    ComputesBits (deckMap d a p hw) x (fun _ => phaseWord hw x) := by
  intro v hx hr j
  let F := deckMap d a p hw
  exact sampleTape_eq x F.safe hx hr _ (F.ready 0 (by decide))

theorem phaseWord_exact (hw : 3<6*b) (ha : a≤6*b) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C i₀.toNat j₀.toNat) :
    phaseWord hw (deckWord d (6*b) B C j₀ i₀ t₁ coin) =
      slotBit d B C i₀.toNat j₀.toNat (2^p) t₁.toNat coin := by
  obtain ⟨hx,hr⟩ := sampleTape_run (deckWord d (6*b) B C j₀ i₀ t₁ coin) (deckMap d a p hw).safe
  exact deckMap_run hw ha hb hf _ hx hr 0

theorem phaseWord_run (hw : 3<w) (x : Bits (deckWidth d w a p))
    (h : kickRoom (deckMap d a p hw) ≤ N) :
    run (widen h (kick (deckMap d a p hw))) (basisPad N x) =
      (boolPhase (phaseWord hw x):ℂ) • basisPad N x := by
  let F := deckMap d a p hw
  have hs : deckWidth d w a p ≤ kickRoom F := Nat.le_add_right _ _
  have hr : run (kick F) (ReachPad hs (ket x)) =
      ReachPad hs ((boolPhase (phaseWord hw x):ℂ) • ket x) := by
    rw [map_smul,ReachPad_add,NandCompiler.clean_ket]
    exact kick_run (phaseWord_result hw x)
  rw [basisPad_eq (hs.trans h),← map_smul]
  exact widen_action h hs hs _ _ hr

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sample
section

/-! # Physical transition from a channel to the phase-weighted sum of all tested channels -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

def sampleTag (N : ℕ) (v : Bits n) (j : Fin (2^a)) := basisPad N (join v (code (BitVec.ofFin j)))

def sampleBits (v : Bits n) (j i : Fin (2^a)) (t : Fin (2^p)) (coin : Bool) :
    Bits (sampleWidth n a p) :=
  join v (join (code (BitVec.ofFin j)) (drawCode a p (i,t,coin)))

theorem sampleBits_eq (v : Bits n) (j i : Fin (2^a)) (t : Fin (2^p)) (coin : Bool) :
    sampleBits v j i t coin = join v (join (code (BitVec.ofFin j))
      (join (code (BitVec.ofFin i)) (join (code (BitVec.ofFin t)) (fun _ : Fin 1 => coin)))) := by
  exact congrArg (fun z => join v (join (code (BitVec.ofFin j)) z))
    (drawCode_value (BitVec.ofFin i) (BitVec.ofFin t) coin)

theorem draw_pad_run (h : sampleWidth n a p ≤ N) (v : Bits n) (j : Fin (2^a)) :
    run (widen h (draw n a p)) (sampleTag N v j) =
      drawScale (drawWidth a p) • ∑ i : Fin (2^a), ∑ t : Fin (2^p), ∑ coin : Bool,
        basisPad N (sampleBits v j i t coin) := by
  rw [sampleTag,← basisPad_trailing _ (drawWidth a p),basisPad_assoc,basisPad_eq h,widen_run,
    draw_run,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,map_smul,map_sum,sampleBits,basisPad_eq h]

def sampleWeight (hw : 3<w) (v : Bits (controlWidth d w)) (j i : Fin (2^a))
    (t : Fin (2^p)) (coin : Bool) : ℂ :=
  boolPhase (phaseWord (d:=d) (a:=a) (p:=p) hw (sampleBits v j i t coin))

variable {hw : 3<w}

def signedMirror (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :=
  widen hu (kick (deckMap d a p hw)) ++ mirrorPair hm

theorem signedMirror_run (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    run (signedMirror hu hm) (basisPad N (sampleBits v₀ j₁ i₁ s₁ coin)) =
      sampleWeight hw v₀ j₁ i₁ s₁ coin • basisPad N (sampleBits v₀ i₁ j₁ s₁ coin) := by
  rw [signedMirror,run_append]
  erw [phaseWord_run hw (sampleBits v₀ j₁ i₁ s₁ coin) hu,map_smul,sampleWeight]
  congr 1
  rw [sampleBits_eq,sampleBits_eq]
  exact mirrorPair_run hm v₀ _ _ _

theorem draw_room (hm : mirrorBound n a p N) : sampleWidth n a p ≤ N := by
  unfold mirrorBound at hm
  omega

def sampled (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :=
  let c := widen (draw_room hm) (draw (controlWidth d w) a p)
  c ++ signedMirror hu hm ++ dagger c

theorem sampled_state (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    run (widen (draw_room hm) (draw (controlWidth d w) a p))
        (run (sampled hu hm) (sampleTag N v₀ j₁)) =
      drawScale (drawWidth a p) • ∑ i : Fin (2^a), ∑ t : Fin (2^p), ∑ coin : Bool,
        sampleWeight hw v₀ j₁ i t coin • basisPad N (sampleBits v₀ i j₁ t coin) := by
  rw [sampled,run_append,run_dagger,LinearIsometryEquiv.apply_symm_apply,run_append,draw_pad_run]
  simp only [map_smul,map_sum,signedMirror_run]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sampling Row
section

/-! # Orthogonality between all control sectors and exact zero-work entries of the physical sampler -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

theorem basisPad_delta (h : n≤N) (x y : Bits n) :
    ⟪basisPad N x,basisPad N y⟫_ℂ = if x=y then 1 else 0 := by
  rw [basisPad_eq h,basisPad_eq h,LinearIsometry.inner_map_map]
  change ⟪ExactThree.ket x,ket y⟫_ℂ = _
  rw [ExactThree.ket_inner,ket,EuclideanSpace.single,PiLp.single_apply]

theorem codeFin_inj (a : ℕ) : Function.Injective (fun i : Fin (2^a) => code (BitVec.ofFin i)) :=
  fun i j h => congrArg BitVec.toFin (BitCircuit.Encoding.inj h)

theorem sampleBits_inj (v u : Bits n) (j i l r : Fin (2^a)) (t s : Fin (2^p)) (x y : Bool) :
    sampleBits v j i t x = sampleBits u l r s y ↔
      v=u ∧ j=l ∧ i=r ∧ t=s ∧ x=y := by
  rw [sampleBits,sampleBits,UniformDigitCoin.join_eq,UniformDigitCoin.join_eq,
    (codeFin_inj a).eq_iff,(drawCode a p).injective.eq_iff,Prod.mk.injEq,Prod.mk.injEq]

theorem draw_pad_inner (h : sampleWidth n a p ≤ N) (v u : Bits n) (j i l : Fin (2^a))
    (s : Fin (2^p)) (coin : Bool) :
    ⟪run (widen h (draw n a p)) (sampleTag N v j),basisPad N (sampleBits u l i s coin)⟫_ℂ =
      if v=u ∧ j=l then star (drawScale (drawWidth a p)) else 0 := by
  rw [draw_pad_run,inner_smul_left]
  simp only [sum_inner,basisPad_delta h,sampleBits_inj]
  by_cases h' : v=u ∧ j=l
  · obtain ⟨rfl,rfl⟩ := h'
    simp [ite_and,Complex.star_def]
  · simp [← and_assoc,h']

variable {hw : 3<w}

theorem sampled_entry (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    ⟪sampleTag N v₁ i₁,run (sampled hu hm) (sampleTag N v₀ j₁)⟫_ℂ =
      if v₁=v₀ then ((2:ℂ)^drawWidth a p)⁻¹ *
        ∑ t : Fin (2^p), ∑ coin : Bool, sampleWeight hw v₀ j₁ i₁ t coin else 0 := by
  let c := widen (draw_room hm) (draw (controlWidth d w) a p)
  rw [← (run c).inner_map_map,sampled_state hu hm,inner_smul_right]
  simp only [c,inner_sum,inner_smul_right,draw_pad_inner]
  by_cases hv : v₁=v₀
  · rw [if_pos hv,← drawScale_sq]
    simp only [hv,true_and,mul_ite,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [hv]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Attenuate
section

/-! # Calibrating the exact amplification angle for a power-of-two pair of channels -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

theorem drawPower_fast (ha : Small a') : Fast (fun q => 2^a' q) := by
  simpa only [List.length_replicate] using TMMultiplyShift.power_nat.comp ha.digits

theorem drawDigits (a : ℕ) : SmallCycleControl.bits (2^a - 1) = a := by
  change Nat.clog 2 (2^a-1+1) = a
  rw [Nat.sub_add_cancel (Nat.one_le_pow a 2 (by decide)),Nat.clog_pow _ _ (by decide)]

theorem attenuate_print (ha : Small a') :
    Uniform parameters (fun q => a' q + 1) (fun q => [tilt (a' q)]) := by
  have h := uniform_reindex uniform_tilt (nat_sub.comp ((drawPower_fast ha).pair (fast_const 1)))
  have he : (fun q => SmallCycleControl.bits (2^a' q - 1)) = a' := funext fun q => drawDigits _
  change Uniform parameters (fun q => SmallCycleControl.bits (2^a' q-1)+1)
    (fun q => [tilt (SmallCycleControl.bits (2^a' q-1))]) at h
  exact (congrArg (fun f : ℕ → ℕ => Uniform parameters (fun q => f q+1) (fun q => [tilt (f q)])) he).mp h

theorem pairedRounds (a : ℕ) : rounds (2*a) = 2^a := by
  rw [rounds,Nat.mul_comm,pow_mul,Nat.cast_pow,Real.sqrt_sq (by positivity),Nat.ceil_natCast]

theorem pairedAmplitude (a : ℕ) :
    amplitude (2*a) = sin (angle (2^a)) * 2^a := by
  rw [amplitude,pairedRounds,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem attenuate_entry (m : ℕ) :
    run [tilt m] (ket (zeros (m+1))) (zeros (m+1)) = (amplitude m:ℂ) := by
  have hz : join (zeros m) (zeros 1) = zeros (m+1) := pack_zero (flat m 1)
  rw [← hz]
  change split (flat m 1) ((tilt m).act (ket (join (zeros m) (zeros 1)))) (zeros 1) (zeros m) = _
  rw [SmallErase.tilt_row,PiLp.smul_apply,smul_eq_mul,ket,EuclideanSpace.single,PiLp.single_apply,
    if_pos rfl,mul_one]

theorem carried_entry (c : Circuit m) (y : Bits n) (x : Space n) :
    ⟪clean n m (ket y),run (carry n c) (clean n m x)⟫_ℂ =
      run c (ket (zeros m)) (zeros m) * ⟪ket y,x⟫_ℂ := by
  have hb (z : Bits n) :
      ⟪clean n m (ket y),run (carry n c) (clean n m (ket z))⟫_ℂ =
        run c (ket (zeros m)) (zeros m) * ⟪ket y,ket z⟫_ℂ := by
    rw [NandCompiler.clean_ket,NandCompiler.clean_ket,← draw_slot z,carry,slot_run]
    change ⟪ExactThree.ket _,_⟫_ℂ = _ * ⟪ExactThree.ket y,_⟫_ℂ
    rw [ExactThree.ket_inner,ExactThree.ket_inner]
    simp only [ket,EuclideanSpace.single,PiLp.single_apply]
    have he : join y (zeros m) = pack (turn (flat n m)) y (zeros m) := (pack_turn _ _ _).symm
    rw [he,← split_pack,slot_block]
    split <;> simp
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,hb,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Calibrated
section

/-! # The calibrated reduced Clebsch–Gordan sampler, including every off-control entry -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

theorem basisPad_grow (h : n≤N) (x : Bits n) (t : ℕ) :
    basisPad (N+t) x = clean N t (basisPad N x) := by
  rw [basisPad_eq (h.trans (Nat.le_add_right _ _)),basisPad_eq h,← ReachPad_add,
    ReachPad_comp]

variable {hw : 3<w}

def calibrated (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) : Circuit (N+(2*a+1)) :=
  widen (Nat.le_add_right _ _) (sampled hu hm) ++ carry N [tilt (2*a)]

theorem calibrated_entry (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) :
    ⟪sampleTag (N+(2*a+1)) v₁ i₁,
      run (calibrated hu hm) (sampleTag (N+(2*a+1)) v₀ j₁)⟫_ℂ =
      if v₁=v₀ then (sin (angle (2^a)):ℂ) *
        (∑ t : Fin (2^p), ∑ coin : Bool, sampleWeight hw v₀ j₁ i₁ t coin) / ((2:ℂ)^p * 2)
        else 0 := by
  have h : controlWidth d w + a ≤ N := by
    have ht := draw_room hm
    unfold sampleWidth at ht
    omega
  have ht (v : Bits (controlWidth d w)) (j : Fin (2^a)) :
      sampleTag (N+(2*a+1)) v j = clean N (2*a+1) (sampleTag N v j) :=
    basisPad_grow h _ _
  rw [ht,ht,calibrated,run_append,← ReachPad_add,widen_run,ReachPad_add]
  have he (x : Space N) :
      ⟪clean N (2*a+1) (sampleTag N v₁ i₁),
        run (carry N [tilt (2*a)]) (clean N (2*a+1) x)⟫_ℂ =
        (amplitude (2*a):ℂ) * ⟪sampleTag N v₁ i₁,x⟫_ℂ := by
    unfold sampleTag basisPad
    rw [carried_entry,attenuate_entry]
  rw [he,sampled_entry hu hm,pairedAmplitude]
  split
  · rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,drawWidth,pow_add,pow_succ]
    field_simp
  · rw [mul_zero]

def slotMean (d : ℕ) (B C : ℕ → ℕ) (i j p : ℕ) : ℝ :=
  (∑ t : Fin (2^p), slotValue d B C i j (2^p) t.val) / 2^p

def calibratedKey (d w : ℕ) (B C : ℕ → ℕ) : Bits (controlWidth d w) := deckKey d w B C

theorem sampleWeight_eq (hw : 3<6*b) (ha : a≤6*b) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C i₁.val j₁.val) (t : Fin (2^p)) (coin : Bool) :
    sampleWeight hw (calibratedKey d (6*b) B C) j₁ i₁ t coin =
      (boolPhase (slotBit d B C i₁.val j₁.val (2^p) t.val coin):ℂ) := by
  rw [sampleWeight,sampleBits_eq]
  exact congrArg (fun f => (boolPhase f:ℂ)) (phaseWord_exact (t₁:=BitVec.ofFin t)
    (i₀:=BitVec.ofFin i₁) (j₀:=BitVec.ofFin j₁) hw ha hb hf)

theorem calibrated_diagonal {hw : 3<6*b} (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d (6*b)) a p N)
    (ha : a≤6*b) (hb : 4*K+2<2^b) (hf : SpanFit K d B C i₁.val j₁.val) :
    let v := calibratedKey d (6*b) B C
    ⟪sampleTag (N+(2*a+1)) v i₁,run (calibrated hu hm) (sampleTag (N+(2*a+1)) v j₁)⟫_ℂ =
      (sin (angle (2^a)):ℂ) * (slotMean d B C i₁.val j₁.val p:ℂ) := by
  intro v
  rw [calibrated_entry hu hm,if_pos rfl]
  have hs (t : Fin (2^p)) : ∑ coin : Bool, sampleWeight hw v j₁ i₁ t coin =
      (slotValue d B C i₁.val j₁.val (2^p) t.val : ℂ) * 2 := by
    unfold v
    rw [Fintype.sum_bool,sampleWeight_eq hw ha hb hf t true,sampleWeight_eq hw ha hb hf t false,← slotBit_mean]
    push_cast
    ring
  simp only [hs,← Finset.sum_mul,slotMean,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Vacuum
section

/-! # Exact clean-work reflections about the full, possibly invalid, channel domain -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

def vacancy (n N : ℕ) := clear (tail n N)
abbrev vacuumWork (n N : ℕ) := 3+(trailing n N+1)
def vacuumTest (h : n<N) : Circuit (N+(1+vacuumWork n N)) :=
  conjunction (trail_eq h).le (trail_eq h).le le_rfl le_rfl
    (blankTest (trailing n N)) (blankTest (trailing n N))

theorem vacuum_sets (h : n<N) : Sets (vacancy n N) (vacuumTest h) := by
  have ht := conjunction_sets (trail_eq h).le (trail_eq h).le le_rfl le_rfl
    (blank_flag (trailing n N)) (blank_flag (trailing n N))
  simpa only [trail_blank h,Bool.and_self,vacancy,vacuumTest] using ht

theorem vacuum_fee (h : n<N) : (vacuumTest h).length ≤ 28*N + 11 := by
  rw [vacuumTest,conjunction_length,test_length,trailing]
  omega

theorem vacuumWork_fast (hn : Fast n') (hN : Fast N') :
    Fast (fun q => vacuumWork (n' q) (N' q)) :=
  nplus (fast_const 3) (succ_fast.comp (nat_sub.comp
    ((nat_sub.comp (hN.pair hn)).pair (fast_const 1))))

theorem vacuum_print (hn : Fast n') (hN : Fast N') (h : ∀ q, n' q<N' q) :
    Uniform parameters (fun q => N' q+(1+vacuumWork (n' q) (N' q)))
      (fun q => vacuumTest (h q)) := by
  have ht : Fast (fun q => trailing (n' q) (N' q)) :=
    nat_sub.comp ((nat_sub.comp (hN.pair hn)).pair (fast_const 1))
  have hs := uniform_reindex uniform_blankTest ht
  exact uniform_conjunction (A:=fun q => trailing (n' q) (N' q)+1)
    (B:=fun q => trailing (n' q) (N' q)+1) hs hs hn hn (succ_fast.comp ht)
    (succ_fast.comp ht) hN (vacuumWork_fast hn hN)
    (fun q => (trail_eq (h q)).le) (fun q => (trail_eq (h q)).le)
    (fun _ => le_rfl) (fun _ => le_rfl)

theorem sampleLabel_bijective (n a : ℕ) : Function.Bijective
    (fun z : Bits n × Fin (2^a) => join z.1 (code (BitVec.ofFin z.2))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨rfl,he⟩ := (UniformDigitCoin.join_eq x y _ _).mp h
    exact Prod.ext rfl (codeFin_inj a he)
  · simp [Bits,BitCircuit.width_bitvec,Nat.pow_add]

theorem vacancy_sample (v : Bits n) (j : Fin (2^a)) :
    vacancy (n+a) N (Reach.zeroFill N (join v (code (BitVec.ofFin j)))) = true := by
  apply (clear_iff _ _).mpr
  intro i hi
  have hn : n+a ≤ i.val := (Finset.mem_filter.mp hi).2
  erw [Reach.zeroFill,dif_neg (Nat.not_lt_of_ge hn)]

theorem sample_vacancy (h : n+a≤N) (x : Bits N) (hx : vacancy (n+a) N x = true) :
    ∃ v : Bits n, ∃ j : Fin (2^a), x = Reach.zeroFill N (join v (code (BitVec.ofFin j))) := by
  obtain ⟨⟨v,j⟩,he⟩ := (sampleLabel_bijective n a).2 (x ∘ Fin.castLE h)
  refine ⟨v,j,?_⟩
  change join v (code (BitVec.ofFin j)) = _ at he
  rw [he]
  change x = @Reach.zeroFill (n+a) N (x ∘ Fin.castLE h)
  funext i
  by_cases hi : i.val<n+a
  · rw [Reach.zeroFill,dif_pos hi]
    rfl
  rw [Reach.zeroFill,dif_neg hi]
  exact (clear_iff _ _).mp hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_not_lt hi⟩)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Machine
section

/-! # A single Definition 2.1 generator for the complete calibrated amplitude-amplification circuit -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

def sampleRoom (d w a p : ℕ) :=
  deckWidth d w a p + (2+(2+entryCount w d p+3)) + deckWidth d w a p
def signalRoom (d w a p : ℕ) := sampleRoom d w a p + (2*a+1)
def tagWidth (d w a : ℕ) := controlWidth d w + a
def channelRoom (d w a p : ℕ) :=
  signalRoom d w a p + (1+vacuumWork (tagWidth d w a) (signalRoom d w a p))

theorem sampleKickBound (d a p : ℕ) (hw : 3<w) :
    kickRoom (deckMap d a p hw) ≤ sampleRoom d w a p := Nat.le_add_right _ _

theorem sampleMirrorBound (d w a p : ℕ) :
    mirrorBound (controlWidth d w) a p (sampleRoom d w a p) := by
  change deckWidth d w a p + deckWidth d w a p + 2 < sampleRoom d w a p
  unfold sampleRoom
  omega

theorem sampleTagBound (d w a p : ℕ) : tagWidth d w a < signalRoom d w a p := by
  have h : sampleWidth (controlWidth d w) a p ≤ sampleRoom d w a p :=
    draw_room (sampleMirrorBound _ _ _ _)
  unfold signalRoom tagWidth
  unfold sampleWidth at h
  omega

theorem channelTagBound (d w a p : ℕ) : tagWidth d w a ≤ channelRoom d w a p :=
  (sampleTagBound _ _ _ _).le.trans (Nat.le_add_right _ _)

def signalCircuit (d a p : ℕ) (hw : 3<w) : Circuit (signalRoom d w a p) :=
  calibrated (sampleKickBound d a p hw) (sampleMirrorBound _ _ _ _)

def channelCircuit (d a p : ℕ) (hw : 3<w) : Circuit (channelRoom d w a p) :=
  let t := vacuumTest (sampleTagBound d w a p)
  boost (signalCircuit d a p hw) t t (2^a)

theorem sampleRoom_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => sampleRoom (d' q) (e q) (a' q) (p' q)) := by
  have hs := deckWidth_fast hd he ha hp
  exact nplus (nplus hs (nplus (fast_const 2) (nplus
    (nplus (fast_const 2) (entryCount_fast he hd hp)) (fast_const 3)))) hs

theorem signalRoom_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => signalRoom (d' q) (e q) (a' q) (p' q)) :=
  nplus (sampleRoom_fast hd he ha hp) (nplus (nprod (fast_const 2) ha) (fast_const 1))

theorem tagWidth_fast (hd : Fast d') (he : Fast e) (ha : Fast a') :
    Fast (fun q => tagWidth (d' q) (e q) (a' q)) := nplus (controlWidth_fast hd he) ha

theorem channelRoom_fast (hd : Fast d') (he : Fast e) (ha : Fast a') (hp : Fast p') :
    Fast (fun q => channelRoom (d' q) (e q) (a' q) (p' q)) := by
  have hs := signalRoom_fast hd he ha hp
  exact nplus hs (nplus (fast_const 1) (vacuumWork_fast (tagWidth_fast hd he ha) hs))

theorem signalCircuit_print (hd : Fast d') (he : Fast e) (ha : Small a') (hp : Fast p')
    (hw' : ∀ q, 3<e q) :
    Uniform parameters (fun q => signalRoom (d' q) (e q) (a' q) (p' q))
      (fun q => signalCircuit (d' q) (a' q) (p' q) (hw' q)) := by
  have hs := sampleRoom_fast hd he ha.binary hp
  have hu := signalRoom_fast hd he ha.binary hp
  have hv := controlWidth_fast hd he
  have hk := kick_print (deckWidth_fast hd he ha.binary hp) (deckMap_print hd he ha.binary hp hw')
  have hc := widen_uniform hk hs (fun q => sampleKickBound _ _ _ (hw' q))
  have hm := mirrorPair_print hv ha.binary hp hs (fun _ => sampleMirrorBound _ _ _ _)
  have ht := widen_uniform (draw_print hv ha.binary hp) hs
    (fun _ => draw_room (sampleMirrorBound _ _ _ _))
  have hy := TMAdjoint.uniform_append (TMAdjoint.uniform_append ht (TMAdjoint.uniform_append hc hm))
    (TMAdjoint.uniform_dagger ht)
  exact TMAdjoint.uniform_append (widen_uniform hy hu (fun _ => Nat.le_add_right _ _))
    (carry_uniform (attenuate_print ((Small.const 2).mul ha)) hs)

theorem channelCircuit_print (hd : Fast d') (he : Fast e) (ha : Small a') (hp : Fast p')
    (hw' : ∀ q, 3<e q) :
    Uniform parameters (fun q => channelRoom (d' q) (e q) (a' q) (p' q))
      (fun q => channelCircuit (d' q) (a' q) (p' q) (hw' q)) := by
  have hs := signalRoom_fast hd he ha.binary hp
  have ht := tagWidth_fast hd he ha.binary
  have hv := vacuum_print ht hs (fun _ => sampleTagBound _ _ _ _)
  exact uniform_boost hs (vacuumWork_fast ht hs) (signalCircuit_print hd he ha hp hw') hv hv
    (drawPower_fast ha) (fun q => Nat.one_le_pow (a' q) 2 (by decide))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Machine Cost
section

/-! # Quadratic arithmetic cost per amplified call, with explicit gates and live qubits -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

def channelUnit (d w p : ℕ) := ((d+2)*(w+2*p+3))^2
def channelConstant := 300*(entryConstant+40)

theorem channelUnit_bounds (d p : ℕ) (ha : a≤w) :
    1 ≤ channelUnit d w p ∧ a ≤ channelUnit d w p ∧
      (drawWidth a p)^2 + drawWidth a p ≤ 2*channelUnit d w p ∧
      deckWidth d w a p ≤ 6*channelUnit d w p := by
  let M := (d+2)*(w+2*p+3)
  have h₁ : w+2*p+3 ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : d*w ≤ M := Nat.mul_le_mul (by omega) (by omega)
  have h₃ : M≤channelUnit d w p := Nat.le_self_pow (by decide : 2≠0) M
  have h₄ : drawWidth a p ≤ M := by unfold drawWidth;omega
  have h₅ : (drawWidth a p)^2 ≤ channelUnit d w p := Nat.pow_le_pow_left h₄ _
  have h₆ : upperWidth d w ≤ 2*M := by
    unfold upperWidth M
    rw [Nat.add_mul,show 2*((d+2)*(w+2*p+3)) = (2*d+4)*(w+2*p+3) by ring,
      Nat.add_mul (2*d) 4]
    have h₇ : d*w ≤ (2*d)*(w+2*p+3) := Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold deckWidth controlWidth
  omega

theorem signalRoom_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    signalRoom d w a p ≤ (entryConstant+40)*channelUnit d w p := by
  obtain ⟨h₁,h₂,_,h₄⟩ := channelUnit_bounds d p ha
  have he : entryCount w d p ≤ entryConstant*channelUnit d w p := entry_cost (by omega) d p
  unfold signalRoom sampleRoom
  rw [Nat.add_mul]
  omega

theorem signalCircuit_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    (signalCircuit d a p hw).length ≤ (24*entryConstant+180)*channelUnit d w p := by
  obtain ⟨h₁,_,h₃,h₄⟩ := channelUnit_bounds d p ha
  have he : entryCount w d p ≤ entryConstant*channelUnit d w p := entry_cost (by omega) d p
  have hd := (draw_cost (controlWidth d w) a p).trans h₃
  have hm : (mirrorPair (sampleMirrorBound d w a p)).length ≤
      24*2 + deckWidth d w a p + 2*deckWidth d w a p := mirrorPair_fee _
  have hk : (kick (deckMap d a p hw)).length ≤ 24*(2+entryCount w d p)+5 := kick_cost _
  unfold signalRoom
  simp only [signalCircuit,calibrated,sampled,signedMirror,List.length_append,widen_length,
    SchurControl.length,List.length_singleton,dagger_cost]
  rw [Nat.add_mul,Nat.mul_assoc 24]
  omega

theorem channelRoom_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    channelRoom d w a p ≤ channelConstant*channelUnit d w p := by
  obtain ⟨h₁,_,_,_⟩ := channelUnit_bounds d p ha
  have he := signalRoom_cost d a p hw ha
  unfold channelRoom vacuumWork trailing channelConstant
  rw [Nat.mul_assoc 300]
  have h₂ : channelUnit d w p ≤ (entryConstant+40)*channelUnit d w p :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem channelCircuit_cost (d a p : ℕ) (hw : 3<w) (ha : a≤w) :
    (channelCircuit d a p hw).length ≤ channelConstant*2^a*channelUnit d w p := by
  have hs := signalCircuit_cost d a p hw ha
  have ht := vacuum_fee (sampleTagBound d w a p)
  have hu := signalRoom_cost d a p hw ha
  have hb := boost_cost hs ht ht (2^a)
  apply hb.trans
  have h₁ := (channelUnit_bounds d p ha).1
  have h₂ : 1 ≤ 2^a := Nat.one_le_pow a 2 (by decide)
  have h₃ : 2^a ≤ 2^a * channelUnit d w p := Nat.le_mul_of_pos_right _ h₁
  have h₄ : 2*2^a+1 ≤ 3*2^a := by omega
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ h₄) (Nat.mul_le_mul_left (2^a)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hu) _)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hu) _)) _)))).trans
  unfold channelConstant
  linarith only [h₂,h₃,Nat.zero_le (entryConstant*2^a*channelUnit d w p)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Walk
section

/-! # Stability for a single column with a larger clean flag space than the valid image -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

structure PointWalk (U S D : UnitaryOn n) (z r : Space n) (p : ℕ) (δ : ℝ) : Prop where
  neg : S r = -r
  pos : D z = z
  mark : ‖S (U z) - (U z - (2*(sin (GridAmplification.angle p):ℂ)) • r)‖ ≤ 2*δ
  reflect : ‖D (U.symm r) - ((2*(sin (GridAmplification.angle p):ℂ)) • z - U.symm r)‖ ≤ 2*δ

variable {U S D : UnitaryOn n} {z r : Space n} {δ : ℝ}
theorem PointWalk.evolve (h : PointWalk U S D z r p δ) (a : ℝ) :
    let θ := GridAmplification.angle p
    ‖SmallAmplify.step U S D ((cos a:ℂ) • U z + (sin (a-θ):ℂ) • r) -
      ((cos (a+θ+θ):ℂ) • U z + (sin (a+θ):ℂ) • r)‖ ≤ 4*δ := by
  intro θ
  let t := (cos a:ℂ) • U z - (sin (a+θ):ℂ) • r
  let u := (cos a:ℂ) • U z + (sin (a-θ):ℂ) • r
  let v := (cos (a+θ+θ):ℂ) • U z + (sin (a+θ):ℂ) • r
  have he : S u - t =
      (cos a:ℂ) • (S (U z) - (U z - (2*(sin θ:ℂ)) • r)) := by
    unfold u t
    rw [map_add,map_smul,map_smul,h.neg,sin_next]
    push_cast
    module
  have hb : ‖S u - t‖ ≤ 2*δ := by
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans (h.mark)
  let V : UnitaryOn n := U.symm.trans (D.trans U)
  have hg : V t - v = -(sin (a+θ):ℂ) • U
      (D (U.symm r) - ((2*(sin θ:ℂ)) • z - U.symm r)) := by
    simp only [V, t, v, LinearIsometryEquiv.trans_apply,map_sub,map_smul,
      LinearIsometryEquiv.symm_apply_apply,h.pos,LinearIsometryEquiv.apply_symm_apply]
    rw [cos_next (a+θ),add_sub_cancel_right]
    push_cast
    module
  have hf : ‖V t - v‖ ≤ 2*δ := by
    rw [hg,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans (h.reflect)
  change ‖V (S u) - v‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V t) _).trans
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  linarith

theorem PointWalk.iterate (h : PointWalk U S D z r p δ) (k : ℕ) :
    let θ := GridAmplification.angle p
    ‖(cos θ:ℂ) • (SmallAmplify.step U S D)^[k] (U z) -
      ((cos ((2*k+1)*θ):ℂ) • U z + (sin ((2*k+1)*θ-θ):ℂ) • r)‖ ≤
      4*k*δ := by
  intro θ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',← map_smul]
    simp only [Nat.cast_succ]
    rw [show (2*((k:ℝ)+1)+1)*θ = (2*k+1)*θ+θ+θ by ring,add_sub_cancel_right]
    have hb := h.evolve ((2*k+1)*θ)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (SmallAmplify.step U S D
      ((cos ((2*k+1)*θ):ℂ) • U z + (sin ((2*k+1)*θ-θ):ℂ) • r)) _).trans
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact (add_le_add ih hb).trans_eq (by ring)

theorem PointWalk.amplify (h : PointWalk U S D z r p δ) (hp : 1 ≤ p) :
    ‖(SmallAmplify.step U S D)^[p] (U z) - r‖ ≤ 8*p*δ := by
  obtain ⟨ha,hb,hc⟩ := angle_bounds hp
  have hcos : 1/2 ≤ cos (GridAmplification.angle p) := by
    rw [← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi ha <;> linarith [pi_pos]
  have he := h.iterate p
  dsimp only at he
  rw [hc,cos_pi_div_two,sin_pi_div_two_sub,Complex.ofReal_zero,zero_smul,zero_add,
    ← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at he
  linarith only [he,mul_le_mul_of_nonneg_right hcos
    (norm_nonneg ((SmallAmplify.step U S D)^[p] (U z) - r))]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Compressed
section

/-! # Compression onto the clean work subspace and implementation of its two reflections -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

def tagProject (k N : ℕ) : Space N →ₗ[ℂ] Space N :=
  (2:ℂ)⁻¹ • (LinearMap.id - (SmallReflection.phase (vacancy k N) true).toLinearEquiv.toLinearMap)

theorem tagProject_apply (k : ℕ) (v : Space N) (x : Bits N) :
    tagProject k N v x = if vacancy k N x then v x else 0 := by
  change ((2:ℂ)⁻¹ • (v - SmallReflection.phase (vacancy k N) true v) : Space N) x = _
  rw [PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,SmallReflection.phase_apply]
  cases vacancy k N x <;> simp [weight] <;> ring

theorem tagProject_mark (k : ℕ) (v : Space N) :
    SmallReflection.phase (vacancy k N) true v = v - (2:ℂ) • tagProject k N v := by
  apply PiLp.ext
  intro x
  rw [SmallReflection.phase_apply,PiLp.sub_apply,PiLp.smul_apply,tagProject_apply]
  cases vacancy k N x <;> simp [weight] <;> ring

theorem tagProject_reflect (k : ℕ) (v : Space N) :
    SmallReflection.phase (vacancy k N) false v = (2:ℂ) • tagProject k N v - v := by
  apply PiLp.ext
  intro x
  rw [SmallReflection.phase_apply,PiLp.sub_apply,PiLp.smul_apply,tagProject_apply]
  cases vacancy k N x <;> simp [weight] <;> ring

theorem sampleTag_apply (v : Bits n) (j : Fin (2^a)) (x : Bits N) :
    sampleTag N v j x = if x=Reach.zeroFill N (join v (code (BitVec.ofFin j))) then 1 else 0 := by
  rw [sampleTag,basisPad,ket,EuclideanSpace.single,PiLp.single_apply]

theorem sampleTag_inner (v : Bits n) (j : Fin (2^a)) (z : Space N) :
    ⟪sampleTag N v j,z⟫_ℂ = z (Reach.zeroFill N (join v (code (BitVec.ofFin j)))) :=
  ExactThree.ket_inner _ z

theorem sampleTag_delta (h : n+a≤N) (v u : Bits n) (j i : Fin (2^a)) :
    ⟪sampleTag N v j,sampleTag N u i⟫_ℂ = if v=u ∧ j=i then 1 else 0 := by
  rw [sampleTag,sampleTag,basisPad_delta h]
  simp only [UniformDigitCoin.join_eq,(codeFin_inj a).eq_iff]

theorem sampleTag_norm (v : Bits n) (j : Fin (2^a)) : ‖sampleTag N v j‖ = 1 := by
  simp [sampleTag,basisPad,ket]

theorem tagProject_fixed (v : Bits n) (j : Fin (2^a)) :
    tagProject (n+a) N (sampleTag N v j) = sampleTag N v j := by
  apply PiLp.ext
  intro x
  rw [tagProject_apply,sampleTag_apply]
  split_ifs with h he
  · rfl
  · rfl
  · subst x
    exact (h (vacancy_sample v j)).elim
  · rfl

theorem tagProject_expansion (h : n+a≤N) (v : Bits n) (z : Space N)
    (f : Fin (2^a) → ℂ)
    (he : ∀ u : Bits n, ∀ i : Fin (2^a), ⟪sampleTag N u i,z⟫_ℂ = if u=v then f i else 0) :
    tagProject (n+a) N z = ∑ i, f i • sampleTag N v i := by
  apply PiLp.ext
  intro x
  rw [tagProject_apply]
  split
  · rename_i hx
    obtain ⟨u,i,rfl⟩ := sample_vacancy h x hx
    rw [← sampleTag_inner u i,← sampleTag_inner u i,he,inner_sum]
    by_cases hv : u=v <;> simp [inner_smul_right,sampleTag_delta h,hv]
  · rename_i hx
    rw [← show tagProject (n+a) N (∑ i, f i • sampleTag N v i) = ∑ i, f i • sampleTag N v i from
      by simp only [map_sum,map_smul,tagProject_fixed],tagProject_apply,if_neg hx]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Point Projection
section

/-! # Projection-error form of the two reflection estimates -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

theorem tagProject_walk {U : UnitaryOn N} {z y : Space N} {δ : ℝ}
    (hz : tagProject k N z=z) (hy : tagProject k N y=y)
    (he : ‖tagProject k N (U z) - (sin (GridAmplification.angle t):ℂ) • y‖ ≤ δ)
    (hf : ‖tagProject k N (U.symm y) - (sin (GridAmplification.angle t):ℂ) • z‖ ≤ δ) :
    PointWalk U (SmallReflection.phase (vacancy k N) true)
      (SmallReflection.phase (vacancy k N) false) z y t δ := by
  set r := (sin (GridAmplification.angle t):ℂ)
  constructor
  · rw [tagProject_mark,hy]
    module
  · rw [tagProject_reflect,hz]
    module
  · rw [tagProject_mark,show U z - (2:ℂ) • tagProject k N (U z) - (U z - (2*r) • y) =
      -(2:ℂ) • (tagProject k N (U z) - r • y) by module,
      norm_smul,norm_neg,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  · rw [tagProject_reflect,show (2:ℂ) • tagProject k N (U.symm y) - U.symm y -
      ((2*r) • z - U.symm y) = (2:ℂ) • (tagProject k N (U.symm y) - r • z) by module,
      norm_smul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)

theorem packedChoice_le (j : Option (Fin d)) : packedChoice j ≤ d := by
  cases j with
  | none => exact le_rfl
  | some j => exact j.isLt.le

theorem packedChoice_injective (d : ℕ) : Function.Injective (@packedChoice d) := by
  rintro (_|j) (_|k) h <;> simp only [packedChoice] at h
  · rfl
  · exact (k.isLt.ne h.symm).elim
  · exact (j.isLt.ne h).elim
  · exact congrArg some (Fin.ext h)

theorem packedChoice_exists (hj : J≤d) : ∃ j : Option (Fin d), packedChoice j = J := by
  rcases hj.eq_or_lt with rfl|hj
  · exact ⟨none,rfl⟩
  · exact ⟨some ⟨J,hj⟩,rfl⟩

def sourceIndex (hcap : d<2^a) (j : ValidIn d B C) : Fin (2^a) :=
  ⟨packedChoice j.val,(packedChoice_le _).trans_lt hcap⟩

def targetIndex (hcap : d<2^a) (i : ValidOut d B C) : Fin (2^a) :=
  ⟨i.val.val,(Nat.le_of_lt_succ i.val.isLt).trans_lt hcap⟩

theorem sourceIndex_inj (hcap : d<2^a) : Function.Injective (sourceIndex (B:=B) (C:=C) hcap) :=
  fun _ _ h => Subtype.ext (packedChoice_injective d (congrArg Fin.val h))

theorem targetIndex_inj (hcap : d<2^a) : Function.Injective (targetIndex (B:=B) (C:=C) hcap) :=
  fun _ _ h => Subtype.ext (Fin.ext (congrArg (@Fin.val (2^a)) h))

theorem sourceCard (hcap : d<2^a) (B C : ℕ → ℕ) :
    Fintype.card (ValidIn d B C) ≤ 2^a :=
  (Fintype.card_le_of_injective _ (sourceIndex_inj hcap)).trans_eq (Fintype.card_fin _)

theorem targetCard (hcap : d<2^a) (B C : ℕ → ℕ) :
    Fintype.card (ValidOut d B C) ≤ 2^a :=
  (Fintype.card_le_of_injective _ (targetIndex_inj hcap)).trans_eq (Fintype.card_fin _)

theorem slotMean_valid (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : ValidOut d B C) (j : ValidIn d B C) (p : ℕ) :
    |slotMean d B C i.val.val (packedChoice j.val) p - reduceBlock d B C i j| ≤
      ((2:ℝ)^p)⁻¹ := by
  have he := threshold_error hb hc i.val j.val (q:=2^p) (by positivity)
  rw [paddedBlock,dif_pos ⟨i.property,j.property⟩,Nat.cast_pow,Nat.cast_ofNat] at he
  simp only [slotMean,slotValue_exact hb hc]
  rw [Fin.sum_univ_eq_sum_range (signedThreshold B C i.val j.val (2^p))]
  exact he

theorem slotMean_support (hb : rowShape B (d+1)) (hc : rowShape C d)
    (hcap : d<2^a) (p : ℕ) (i j : Fin (2^a))
    (h : slotMean d B C i.val j.val p ≠ 0) :
    i ∈ Set.range (targetIndex (B:=B) (C:=C) hcap) ∧
    j ∈ Set.range (sourceIndex (B:=B) (C:=C) hcap) := by
  have ht : slotsPass d B C i.val j.val := by
    by_contra hx
    exact h (by simp [slotMean,slotValue_absent _ _ _ _ _ _ _ hx])
  obtain ⟨r,hr⟩ := packedChoice_exists ht.2.1
  let s : Fin (d+1) := ⟨i.val,Nat.lt_succ_of_le ht.1⟩
  have hv := (slotsPass_iff hb hc s r).mp (by rw [hr]; exact ht)
  exact ⟨⟨⟨s,hv.1⟩,Fin.ext rfl⟩,⟨⟨r,hv.2⟩,Fin.ext hr⟩⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Signal
section

/-! # Exact compressed action of the forward and adjoint samplers on the promised control sector -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

structure ChannelContext (d a b K : ℕ) (B C : ℕ → ℕ) : Prop where
  width : 3<6*b
  address : a≤6*b
  digits : 4*K+2<2^b
  size : d<2^a
  slack : 2^a≤K
  top : ∀ r, B r≤K
  mid : ∀ r, C r≤K
  high : rowShape B (d+1)
  low : rowShape C d

abbrev channelSine (a : ℕ) : ℂ := sin (GridAmplification.angle (2^a))

namespace ChannelContext
variable (h : ChannelContext d a b K B C)

theorem fit (h : ChannelContext d a b K B C) (i j : Fin (2^a)) : SpanFit K d B C i.val j.val :=
  ⟨h.size.trans_le h.slack,i.isLt.le.trans h.slack,j.isLt.le.trans h.slack,h.top,h.mid⟩

def key (_h : ChannelContext d a b K B C) := calibratedKey d (6*b) B C
def column (N : ℕ) (j : ValidIn d B C) := sampleTag N h.key (sourceIndex h.size j)
def row (N : ℕ) (i : ValidOut d B C) := sampleTag N h.key (targetIndex h.size i)
def signal (p : ℕ) := run (signalCircuit d a p h.width)
def grade (p : ℕ) := tagProject (controlWidth d (6*b)+a) (signalRoom d (6*b) a p)

theorem entry (p : ℕ) (i j : Fin (2^a)) (v : Bits (controlWidth d (6*b))) :
    ⟪sampleTag (signalRoom d (6*b) a p) v i,h.signal p (sampleTag _ h.key j)⟫_ℂ =
      if v=h.key then channelSine a * (slotMean d B C i.val j.val p:ℂ) else 0 := by
  by_cases hv : v=h.key
  · subst v
    rw [if_pos rfl]
    exact calibrated_diagonal (sampleKickBound _ _ _ h.width) (sampleMirrorBound _ _ _ _)
      h.address h.digits (h.fit i j)
  rw [if_neg hv]
  exact (calibrated_entry (v₀:=h.key) (v₁:=v) (i₁:=i) (j₁:=j)
    (sampleKickBound d a p h.width) (sampleMirrorBound _ _ _ _)).trans (if_neg hv)

theorem adjointEntry (p : ℕ) (i j : Fin (2^a)) (v : Bits (controlWidth d (6*b))) :
    ⟪sampleTag (signalRoom d (6*b) a p) v j,(h.signal p).symm (sampleTag _ h.key i)⟫_ℂ =
      if v=h.key then channelSine a * (slotMean d B C i.val j.val p:ℂ) else 0 := by
  rw [← (h.signal p).inner_map_map,LinearIsometryEquiv.apply_symm_apply,← inner_conj_symm]
  by_cases hv : v=h.key
  · subst v
    rw [h.entry,if_pos rfl,map_mul]
    simp only [channelSine,Complex.conj_ofReal]
  rw [if_neg hv]
  have he := calibrated_entry (v₀:=v) (v₁:=h.key) (i₁:=i) (j₁:=j)
    (sampleKickBound d a p h.width) (sampleMirrorBound _ _ _ _)
  rw [if_neg (Ne.symm hv)] at he
  exact (congrArg (starRingEnd ℂ) he).trans (map_zero _)

theorem forward (p : ℕ) (j : ValidIn d B C) :
    grade (d:=d) (b:=b) (a:=a) p (h.signal p (h.column _ j)) =
      ∑ i : ValidOut d B C, (channelSine a *
        (slotMean d B C i.val.val (packedChoice j.val) p:ℂ)) • h.row _ i := by
  have he := tagProject_expansion (sampleTagBound d (6*b) a p).le h.key
    (h.signal p (h.column _ j))
    (fun i : Fin (2^a) => channelSine a *
      (slotMean d B C i.val (packedChoice j.val) p:ℂ))
    (fun v i => h.entry p i (sourceIndex h.size j) v)
  refine he.trans (Fintype.sum_of_injective _ (targetIndex_inj h.size) _ _ ?_ (fun _ => rfl)).symm
  intro i hi
  have hz : slotMean d B C i.val (packedChoice j.val) p = 0 :=
    Classical.byContradiction fun hx => hi (slotMean_support h.high h.low h.size p i (sourceIndex h.size j) hx).1
  simp [hz]

theorem reverseSignal (p : ℕ) (i : ValidOut d B C) :
    grade (d:=d) (b:=b) (a:=a) p ((h.signal p).symm (h.row _ i)) =
      ∑ j : ValidIn d B C, (channelSine a *
        (slotMean d B C i.val.val (packedChoice j.val) p:ℂ)) • h.column _ j := by
  have he := tagProject_expansion (sampleTagBound d (6*b) a p).le h.key
    ((h.signal p).symm (h.row _ i))
    (fun j : Fin (2^a) => channelSine a *
      (slotMean d B C i.val.val j.val p:ℂ))
    (fun v j => h.adjointEntry p (targetIndex h.size i) j v)
  refine he.trans (Fintype.sum_of_injective _ (sourceIndex_inj h.size) _ _ ?_ (fun _ => rfl)).symm
  intro j hj
  have hz : slotMean d B C i.val.val j.val p = 0 :=
    Classical.byContradiction fun hx => hj (slotMean_support h.high h.low h.size p (targetIndex h.size i) j hx).2
  simp [hz]

end ChannelContext

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Signal Error
section

/-! # Forward and adjoint operator errors on individual promised channels -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

theorem channelSine_bound (a : ℕ) : ‖channelSine a‖ ≤ 1 := by
  rw [channelSine,Complex.norm_real,Real.norm_eq_abs]
  exact abs_sin_le_one _

theorem finiteError {δ : ℝ} (hd : 0≤δ) (hα : Fintype.card α≤2^a)
    (z : α → Space N) (hz : ∀ i, ‖z i‖ ≤ δ) :
    ‖∑ i, z i‖ ≤ (2:ℝ)^a * δ := by
  have he : (Fintype.card α:ℝ) ≤ 2^a := by exact_mod_cast hα
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hz i)).trans
  simpa using mul_le_mul_of_nonneg_right he hd

theorem meanError (hα : Fintype.card α≤2^a) (x : α → Space N) (hx : ∀ i, ‖x i‖ = 1)
    (f g : α → ℝ) (he : ∀ i, |f i-g i| ≤ ((2:ℝ)^p)⁻¹) :
    ‖(∑ i, (channelSine a * (f i:ℂ)) • x i) -
      channelSine a • ∑ i, (g i:ℂ) • x i‖ ≤ (2:ℝ)^a * ((2:ℝ)^p)⁻¹ := by
  rw [Finset.smul_sum,← Finset.sum_sub_distrib]
  apply finiteError (by positivity) hα
  intro i
  rw [mul_smul,← smul_sub,← sub_smul,← Complex.ofReal_sub,norm_smul,norm_smul,
    hx,Complex.norm_real (f i - g i),Real.norm_eq_abs,mul_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (channelSine_bound a)).trans (he i)

namespace ChannelContext
variable (ctx : ChannelContext d a b K B C)

def goalVector (N : ℕ) (j : ValidIn d B C) :=
  ∑ i : ValidOut d B C, (reduceBlock d B C i j:ℂ) • ctx.row N i

def backVector (N : ℕ) (i : ValidOut d B C) :=
  ∑ j : ValidIn d B C, (reduceBlock d B C i j:ℂ) • ctx.column N j

theorem forwardError (p : ℕ) (j : ValidIn d B C) :
    ‖grade (d:=d) (b:=b) (a:=a) p (ctx.signal p (ctx.column _ j)) -
      channelSine a • ctx.goalVector _ j‖ ≤ (2:ℝ)^a * ((2:ℝ)^p)⁻¹ := by
  rw [ctx.forward]
  exact meanError (targetCard ctx.size B C) (ctx.row _) (fun _ => sampleTag_norm _ _)
    _ _ (fun i => slotMean_valid ctx.high ctx.low i j p)

theorem reverseError (p : ℕ) (i : ValidOut d B C) :
    ‖grade (d:=d) (b:=b) (a:=a) p ((ctx.signal p).symm (ctx.row _ i)) -
      channelSine a • ctx.backVector _ i‖ ≤ (2:ℝ)^a * ((2:ℝ)^p)⁻¹ := by
  rw [ctx.reverseSignal]
  exact meanError (sourceCard ctx.size B C) (ctx.column _) (fun _ => sampleTag_norm _ _)
    _ _ (fun j => slotMean_valid ctx.high ctx.low i j p)

theorem retrace (N : ℕ) (j : ValidIn d B C) :
    ∑ i : ValidOut d B C, (reduceBlock d B C i j:ℂ) • ctx.backVector N i = ctx.column N j := by
  simp only [backVector,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have ho (r : ValidIn d B C) :
      (∑ i : ValidOut d B C, (reduceBlock d B C i j:ℂ) * (reduceBlock d B C i r:ℂ)) =
        if j=r then 1 else 0 := by
    have hh := congrArg (fun A : Matrix (ValidIn d B C) (ValidIn d B C) ℝ => A j r)
      (reduceBlock_orthogonal ctx.high ctx.low).1
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at hh
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero] using congrArg Complex.ofReal hh
  simp only [← Finset.sum_smul,ho]
  simp

theorem returnError (p : ℕ) (j : ValidIn d B C) :
    ‖grade (d:=d) (b:=b) (a:=a) p ((ctx.signal p).symm (ctx.goalVector _ j)) -
      channelSine a • ctx.column _ j‖ ≤ (2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^p)⁻¹) := by
  rw [← ctx.retrace _ j,goalVector]
  simp only [map_sum,map_smul,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply finiteError (by positivity) (targetCard ctx.size B C)
  intro i
  rw [smul_comm (channelSine a),← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (reduced_bound ctx.high ctx.low i j)).trans
    (ctx.reverseError p i)

end ChannelContext

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Amplified
section

/-! # A fully amplified physical channel, including explicit workspace and dyadic error -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

theorem projection_boost {z y : Space N} (h : k<N) (U : Circuit N) (ht : 1≤t)
    (hz : tagProject k N z=z) (hy : tagProject k N y=y)
    (he : ‖tagProject k N (run U z) - (sin (GridAmplification.angle t):ℂ) • y‖ ≤ δ)
    (hf : ‖tagProject k N ((run U).symm y) - (sin (GridAmplification.angle t):ℂ) • z‖ ≤ δ) :
    ‖run (boost U (vacuumTest h) (vacuumTest h) t) (clean N (1+vacuumWork k N) z) -
      clean N (1+vacuumWork k N) y‖ ≤ 8*t*δ := by
  rw [boost_run (vacuum_sets h) (vacuum_sets h),← map_sub,LinearIsometry.norm_map]
  exact (tagProject_walk hz hy he hf).amplify ht

def channelError (a p : ℕ) : ℝ := 8*(2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^p)⁻¹))

theorem channelError_positive (a p : ℕ) : 0<channelError a p := by
  unfold channelError
  positivity

namespace ChannelContext
variable (ctx : ChannelContext d a b K B C)

theorem column_extend (hs : controlWidth d (6*b) + a ≤ N) (t : ℕ)
    (j : ValidIn d B C) : ctx.column (N+t) j = clean N t (ctx.column N j) :=
  basisPad_grow hs _ t

theorem goal_extend (hs : controlWidth d (6*b) + a ≤ N) (t : ℕ)
    (j : ValidIn d B C) : ctx.goalVector (N+t) j = clean N t (ctx.goalVector N j) := by
  rw [goalVector,goalVector,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (fun z => (reduceBlock d B C i j:ℂ) • z) (basisPad_grow hs _ t)

theorem amplified (p : ℕ) (j : ValidIn d B C) :
    ‖run (channelCircuit d a p ctx.width) (ctx.column _ j) - ctx.goalVector _ j‖ ≤
      channelError a p := by
  have hk := sampleTagBound d (6*b) a p
  have hz : tagProject (tagWidth d (6*b) a) (signalRoom d (6*b) a p) (ctx.column _ j) =
      ctx.column _ j := tagProject_fixed _ _
  have hy : tagProject (tagWidth d (6*b) a) (signalRoom d (6*b) a p) (ctx.goalVector _ j) =
      ctx.goalVector _ j := by
    unfold tagWidth goalVector row
    simp only [map_sum,map_smul,tagProject_fixed]
  have hp : 1 ≤ (2:ℝ)^a := one_le_pow₀ (by norm_num)
  have he := (ctx.forwardError p j).trans
    (le_mul_of_one_le_left (by positivity) hp)
  have hf := ctx.returnError p j
  unfold grade signal channelSine at he hf
  unfold tagWidth at hk hz hy
  have hr := projection_boost (t:=2^a) (δ:=(2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^p)⁻¹))
    (z:=ctx.column (signalRoom d (6*b) a p) j) (y:=ctx.goalVector (signalRoom d (6*b) a p) j)
    hk (signalCircuit d a p ctx.width) (Nat.one_le_pow a 2 (by decide))
    hz hy he hf
  have hcost : 8*((2^a:ℕ):ℝ) * ((2:ℝ)^a * ((2:ℝ)^a * ((2:ℝ)^p)⁻¹)) = channelError a p := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have heq := hr.trans_eq hcost
  unfold channelRoom tagWidth
  rw [ctx.column_extend hk.le,ctx.goal_extend hk.le]
  exact heq

theorem amplified_linear (p : ℕ) (f : ValidIn d B C → ℂ) (R : ℝ) (hR : 0≤R)
    (hf : ∀ j, ‖f j‖ ≤ R) :
    ‖run (channelCircuit d a p ctx.width) (∑ j, f j • ctx.column _ j) -
      ∑ j, f j • ctx.goalVector _ j‖ ≤ (2:ℝ)^a * (R * channelError a p) := by
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib]
  apply finiteError (mul_nonneg hR (channelError_positive _ _).le) (sourceCard ctx.size B C)
  intro j
  rw [← smul_sub,norm_smul]
  exact mul_le_mul (hf j) (ctx.amplified p j) (norm_nonneg _) hR

end ChannelContext

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Parameters
section

/-! # Choosing log-size arithmetic and precision for all levels of a bounded alphabet -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

def channelDigits (n D : ℕ) := bits n + bits D + 4
def channelPrecision (D t : ℕ) := t + 4*bits D + 3

theorem digitsFit (n D : ℕ) : 4*(n+2^bits D)+2 < 2^channelDigits n D := by
  have hx := prefix_digits n
  have hy := prefix_digits D
  have h₁ : 2^bits n ≤ 2^bits n * 2^bits D := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : 2^bits D ≤ 2^bits n * 2^bits D := Nat.le_mul_of_pos_left _ (by omega)
  rw [channelDigits,pow_add,pow_add]
  omega

theorem channelWidth_ok (n D : ℕ) : 3<6*channelDigits n D := by
  unfold channelDigits
  omega

theorem channelCap_ok (n D : ℕ) : bits D ≤ 6*channelDigits n D := by
  unfold channelDigits
  omega

theorem plannedContext (hd : d≤D₀) (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (ht : rowShape B (d+1)) (hm : rowShape C d) :
    ChannelContext d (bits D₀) (channelDigits n D₀) (n+2^bits D₀) B C :=
  ⟨channelWidth_ok _ _,channelCap_ok _ _,digitsFit _ _,hd.trans_lt (prefix_digits D₀),
    Nat.le_add_left _ _,fun r => (hb r).trans (Nat.le_add_right _ _),
    fun r => (hc r).trans (Nat.le_add_right _ _),ht,hm⟩

theorem plannedError (D t : ℕ) :
    (2:ℝ)^bits D * channelError (bits D) (channelPrecision D t) = ((2:ℝ)^t)⁻¹ := by
  rw [channelError,channelPrecision,pow_add,pow_add,Nat.mul_comm 4,pow_mul]
  field_simp
  ring

abbrev plannedWidth (n D d t : ℕ) :=
  channelRoom d (6*channelDigits n D) (bits D) (channelPrecision D t)
def plannedCircuit (n D d t : ℕ) : Circuit (plannedWidth n D d t) :=
  channelCircuit d (bits D) (channelPrecision D t) (channelWidth_ok n D)

theorem plannedWidth_fast (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Fast (fun q => plannedWidth (n' q) (e q) (d' q) (p' q)) :=
  channelRoom_fast hd (nprod (fast_const 6)
    (nplus (nplus (bits_small.binary.comp hn) (bits_small.binary.comp hD)) (fast_const 4)))
    (bits_small.binary.comp hD)
    (nplus (nplus ht (nprod (fast_const 4) (bits_small.binary.comp hD))) (fast_const 3))

theorem plannedCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => plannedWidth (n' q) (e q) (d' q) (p' q))
      (fun q => plannedCircuit (n' q) (e q) (d' q) (p' q)) :=
  channelCircuit_print hd (nprod (fast_const 6)
    (nplus (nplus (bits_small.binary.comp hn) (bits_small.binary.comp hD)) (fast_const 4)))
    (bits_small.comp hD)
    (nplus (nplus ht (nprod (fast_const 4) (bits_small.binary.comp hD))) (fast_const 3))
    (fun _ => channelWidth_ok _ _)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Planned
section

/-! # Uniform physical BCH rotation with the advertised cubic gate and quadratic space dependence -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

def plannedScale (n D t : ℕ) := bits n + bits D + t + 1
def plannedConstant := 29*2*channelConstant*40^2

theorem channelUnit_plan (n D d t : ℕ) :
    channelUnit d (6*channelDigits n D) (channelPrecision D t) ≤
      (d+2)^2 * (40*plannedScale n D t)^2 := by
  rw [channelUnit,mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold channelDigits channelPrecision plannedScale
  omega

theorem plannedWidth_bound (n D d t : ℕ) :
    plannedWidth n D d t ≤ plannedConstant*(d+2)^2*(plannedScale n D t)^2 := by
  have h := channelRoom_cost d (bits D) (channelPrecision D t)
    (channelWidth_ok n D) (channelCap_ok n D)
  apply (h.trans (Nat.mul_le_mul_left _ (channelUnit_plan _ _ _ _))).trans
  unfold plannedConstant
  rw [mul_pow]
  calc
    _ = 1*(channelConstant * ((d+2)^2 * (40^2*plannedScale n D t ^2))) := (one_mul _).symm
    _ ≤ 58*(channelConstant * ((d+2)^2 * (40^2*plannedScale n D t ^2))) :=
      Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem plannedCircuit_bound (n D d t : ℕ) :
    29*(plannedCircuit n D d t).length ≤
      plannedConstant*(D+1)*(d+2)^2*(plannedScale n D t)^2 := by
  have h := channelCircuit_cost d (bits D) (channelPrecision D t)
    (channelWidth_ok n D) (channelCap_ok n D)
  apply (Nat.mul_le_mul_left 29 (h.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (SmallDigits.binary_range D)) (channelUnit_plan _ _ _ _)))).trans
  unfold plannedConstant
  exact le_of_eq (by ring)

def plannedTag (n D d t : ℕ) (B C : ℕ → ℕ) (j : ℕ) :=
  sampleTag (plannedWidth n D d t) (calibratedKey d (6*channelDigits n D) B C)
    (BitVec.ofNat (bits D) j).toFin

theorem plannedTag_eq (n D d t : ℕ) (B C : ℕ → ℕ) (j : Fin (2^bits D)) :
    plannedTag n D d t B C j.val =
      sampleTag (plannedWidth n D d t) (calibratedKey d (6*channelDigits n D) B C) j := by
  have he : (BitVec.ofNat (bits D) j.val).toFin = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [plannedTag,he]

theorem planned_action (hd : d≤D₀) (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (ht : rowShape B (d+1)) (hm : rowShape C d) (t : ℕ)
    (f : ValidIn d B C → ℂ) (R : ℝ) (hR : 0≤R) (hf : ∀ j, ‖f j‖≤R) :
    ‖run (plannedCircuit n D₀ d t)
      (∑ j, f j • plannedTag n D₀ d t B C (packedChoice j.val)) -
      ∑ j, f j • ∑ i : ValidOut d B C,
        (reduceBlock d B C i j:ℂ) • plannedTag n D₀ d t B C i.val.val‖ ≤
      ((2:ℝ)^t)⁻¹ * R := by
  let ctx := plannedContext hd hb hc ht hm
  have hx (j : ValidIn d B C) :
      plannedTag n D₀ d t B C (packedChoice j.val) = ctx.column (plannedWidth n D₀ d t) j :=
    plannedTag_eq _ _ _ _ _ _ (sourceIndex ctx.size j)
  have hy (i : ValidOut d B C) :
      plannedTag n D₀ d t B C i.val.val = ctx.row (plannedWidth n D₀ d t) i :=
    plannedTag_eq _ _ _ _ _ _ (targetIndex ctx.size i)
  simp only [hx,hy]
  rw [← plannedError D₀ t,mul_right_comm,mul_assoc]
  exact ctx.amplified_linear (channelPrecision D₀ t) f R hR hf

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Parked
section

/-! # Exact coherent bypass for letters above the current BCH level -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

theorem quiet_kick (F : BinaryMap n 2) : quiet (kick F) := by
  have hq : quiet (mapEmit F (kick_fit F)) :=
    quiet_window (bridgeSlot F (kick_fit F)) F.safe F.ready
  exact quiet_cat (quiet_cat hq (quiet_sign _ _ _)) (quiet_dagger hq)

theorem quiet_draw (n a p : ℕ) : quiet (draw n a p) :=
  quiet_carry _ (quiet_carry _ (quiet_binary _ _))

theorem quiet_signedMirror (hu : kickRoom (deckMap d a p hw) ≤ N)
    (hm : mirrorBound (controlWidth d w) a p N) : quiet (signedMirror hu hm) :=
  quiet_cat (quiet_widen _ (quiet_kick _))
    (quiet_wireBridge (tapRule (mirror_safe _ _ _)) (tapRule (mirror_safe _ _ _))
      (sampleWidth_pos _ _ _) (sampleWidth_pos _ _ _) hm)

theorem quiet_signalCircuit (d a p : ℕ) (hw : 3<w) : quiet (signalCircuit d a p hw) := by
  have hd := quiet_widen (draw_room (sampleMirrorBound d w a p)) (quiet_draw _ _ _)
  have hs := quiet_signedMirror (sampleKickBound d a p hw) (sampleMirrorBound d w a p)
  have hg : quiet [tilt (2*a)] := quiet_one rfl
  exact quiet_cat (quiet_widen (Nat.le_add_right _ _) (quiet_cat (quiet_cat hd hs)
    (quiet_dagger hd))) (quiet_carry _ hg)

theorem quiet_vacuum (h : n<N) : quiet (vacuumTest h) :=
  quiet_conjunction (trail_eq h).le (trail_eq h).le le_rfl le_rfl
    (quiet_blank (trailing n N)) (quiet_blank (trailing n N))

theorem quiet_channelCircuit (d a p : ℕ) (hw : 3<w) : quiet (channelCircuit d a p hw) :=
  quiet_boost (quiet_signalCircuit _ _ _ _) (quiet_vacuum _) (quiet_vacuum _) _

def guardedCircuit (n D d t : ℕ) := parkCircuit (plannedCircuit n D d t)

theorem guardedCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => plannedWidth (n' q) (e q) (d' q) (p' q)+3)
      (fun q => guardedCircuit (n' q) (e q) (d' q) (p' q)) :=
  parkCircuit_print (plannedCircuit_print hn hD hd ht)

theorem guardedCircuit_bound (n D d t : ℕ) :
    (guardedCircuit n D d t).length ≤
      plannedConstant*(D+1)*(d+2)^2*(plannedScale n D t)^2 :=
  (parkCircuit_fee _).2.trans (plannedCircuit_bound _ _ _ _)

theorem guardedCircuit_run (n D d t : ℕ) (s : Bool) (v : Space (plannedWidth n D d t)) :
    run (guardedCircuit n D d t) (skipSlot _ s v) =
      skipSlot _ s (if s then v else run (plannedCircuit n D d t) v) :=
  parkCircuit_run (quiet_channelCircuit _ _ _ _) s v

theorem guarded_action (hd : d≤D₀) (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (ht : rowShape B (d+1)) (hm : rowShape C d) (t : ℕ)
    (f : ValidIn d B C → ℂ) (R : ℝ) (hR : 0≤R) (hf : ∀ j, ‖f j‖≤R) :
    ‖run (guardedCircuit n D₀ d t)
      (∑ j, f j • skipSlot _ false (plannedTag n D₀ d t B C (packedChoice j.val))) -
      ∑ j, f j • ∑ i : ValidOut d B C,
        (reduceBlock d B C i j:ℂ) • skipSlot _ false (plannedTag n D₀ d t B C i.val.val)‖ ≤
      ((2:ℝ)^t)⁻¹ * R := by
  have h := planned_action hd hb hc ht hm t f R hR hf
  rw [← LinearIsometry.norm_map (skipSlot _ false),map_sub,
    ← show run (guardedCircuit n D₀ d t) (skipSlot _ false _) =
      skipSlot _ false (run (plannedCircuit n D₀ d t) _) from guardedCircuit_run _ _ _ _ false _] at h
  simpa only [map_sum,map_smul] using h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Logical Tags
section

/-! # Connecting physical addresses to the actual intermediate and result GT labels -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

def midChoice (c : BranchMid μ d) : ValidIn d (lengths μ) (c.path d) :=
  Classical.choose (validIn_exists (chain_shape c.chain d) c.source)

theorem midChoice_spec (c : BranchMid μ d) :
    sourceOf (c.path d) (midChoice c).val = c.lower :=
  Classical.choose_spec (validIn_exists (chain_shape c.chain d) c.source)

theorem midChoice_path (μ : Shape k) (hc : RowChain X₀ d)
    (j : ValidIn d (lengths μ) (X₀ d)) : midChoice (midPath μ hc j) = j :=
  validIn_unique (midChoice_spec _)

theorem midShape (c : BranchMid μ d) : rowShape (lengths μ) (d+1) := by
  refine ⟨lengths_mono _,?_⟩
  intro r hr
  have he := (c.source.2.1 (r-1)).1
  rw [c.source.1.2 _ (by omega),Nat.sub_add_cancel (by omega)] at he
  exact Nat.eq_zero_of_le_zero he

theorem outRows (r : LetterResults μ (d+1)) :
    upperTarget d (lengths μ) (gtRows r.2 d) (lengths r.1.val) := by
  have h := chain_shape (gtRows_chain r.2) (d+1)
  rw [gtRows_full _ le_rfl] at h
  exact ⟨h,cut_horizontal _,cover_rows r.1.property⟩

def outChoice (r : LetterResults μ (d+1)) : ValidOut d (lengths μ) (gtRows r.2 d) :=
  Classical.choose (validOut_exists (outRows r))

theorem outChoice_spec (r : LetterResults μ (d+1)) :
    incRow (lengths μ) (outChoice r).val.val = lengths r.1.val :=
  Classical.choose_spec (validOut_exists (outRows r))

theorem outChoice_path (μ : Shape k) (hc : RowChain X₀ d)
    (i : ValidOut d (lengths μ) (X₀ d)) :
    (outChoice (outPath μ hc i)).val = i.val := by
  let j := outChoice (outPath μ hc i)
  have he : incRow (lengths μ) j.val.val = incRow (lengths μ) i.val.val :=
    (outChoice_spec _).trans (outPath_row _ _ _)
  have hh : moreAt (lengths μ) (incRow (lengths μ) j.val.val) j.val.val := fun _ => rfl
  rw [he] at hh
  exact Fin.ext (moreAt_unique hh (show moreAt (lengths μ) (incRow (lengths μ) i.val.val)
    i.val.val from fun _ => rfl))

def midTag (n D t : ℕ) (c : BranchMid μ d) :=
  plannedTag n D d t (lengths μ) (c.path d) (packedChoice (midChoice c).val)
def outTag (n D t : ℕ) (r : LetterResults μ (d+1)) :=
  plannedTag n D d t (lengths μ) (gtRows r.2 d) (outChoice r).val.val

theorem midTag_path (n D t : ℕ) (μ : Shape k) (hc : RowChain X₀ d)
    (j : ValidIn d (lengths μ) (X₀ d)) :
    midTag n D t (midPath μ hc j) =
      plannedTag n D d t (lengths μ) (X₀ d) (packedChoice j.val) := by
  rw [midTag,midChoice_path]
  rfl

theorem outTag_path (n D t : ℕ) (μ : Shape k) (hc : RowChain X₀ d)
    (i : ValidOut d (lengths μ) (X₀ d)) :
    outTag n D t (outPath μ hc i) = plannedTag n D d t (lengths μ) (X₀ d) i.val.val := by
  rw [outTag,outChoice_path,← cut_top (gtRows (outPath μ hc i).2),outPath_cut]

def afterVector (f : BranchMid μ d → ℂ) (r : LetterResults μ (d+1)) : ℂ :=
  ∑ c, (afterMatrix μ d r c:ℂ) * f c

theorem afterVector_path (μ : Shape k) (hc : RowChain X₀ d) (f : BranchMid μ d → ℂ)
    (i : ValidOut d (lengths μ) (X₀ d)) :
    afterVector f (outPath μ hc i) =
      ∑ j, (reduceBlock d (lengths μ) (X₀ d) i j:ℂ) * f (midPath μ hc j) := by
  unfold afterVector
  symm
  apply Fintype.sum_of_injective _ (midPath_injective μ hc)
  · intro c hn
    have he : X₀ ≠ c.path := Ne.symm (mt (midPath_mem hc c).mpr hn)
    simp only [afterMatrix,Matrix.of_apply,branchAfter,outPath_cut,if_neg he,
      Complex.ofReal_zero,zero_mul]
  · intro j
    rw [afterMatrix,Matrix.of_apply,branchAfter_path]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sectors
section

/-! # Combining arbitrarily many coherent control sectors without a dimension penalty -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

def sectorNorm (label : α → Bits m) (f : α → ℂ) (u : Bits m) :=
  Real.sqrt (∑ x, if u=label x then ‖f x‖^2 else 0)

theorem sectorNorm_nonneg (label : α → Bits m) (f : α → ℂ) (u : Bits m) :
    0 ≤ sectorNorm label f u := Real.sqrt_nonneg _

theorem sectorNorm_bound (f : α → ℂ) {x : α} {u : Bits m} (hx : u=label x) :
    ‖f x‖ ≤ sectorNorm label f u := by
  apply Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg (by intros;split <;> positivity)) |>.mpr
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun y => if u=label y then ‖f y‖^2 else 0)
    (by intros;split <;> positivity) (Finset.mem_univ x)
  rwa [if_pos hx] at h

theorem sectorNorm_sq (label : α → Bits m) (f : α → ℂ) (u : Bits m) :
    sectorNorm label f u ^ 2 = ∑ x, if u=label x then ‖f x‖^2 else 0 :=
  Real.sq_sqrt (Finset.sum_nonneg (by intros;split <;> positivity))

theorem sectorNorm_sum (label : α → Bits m) (f : α → ℂ) :
    ∑ u, sectorNorm label f u ^ 2 = ∑ x, ‖f x‖^2 := by
  simp only [sectorNorm_sq]
  rw [Finset.sum_comm]
  simp

def sectorData (label : α → Bits m) (x : α → Space N) (f : α → ℂ) (u : Bits m) :=
  ∑ i, if u=label i then f i • x i else 0

def combinedData (label : α → Bits m) (x : α → Space N) (f : α → ℂ) :=
  ∑ i, f i • slot (turn (flat m N)) (label i) (x i)

theorem combinedData_split (label : α → Bits m) (x : α → Space N) (f : α → ℂ) (u : Bits m) :
    split (turn (flat m N)) (combinedData label x f) u = sectorData label x f u := by
  simp only [combinedData,sectorData,map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.smul_apply,slot_block,smul_ite,smul_zero]

theorem sector_combine (c : Circuit N) (label : α → Bits m) (outLabel : β → Bits m)
    (x : α → Space N) (y : β → Space N) (f : α → ℂ) (g : β → ℂ)
    (hd : 0≤δ) (he : ∀ u, ‖run c (sectorData label x f u) - sectorData outLabel y g u‖ ≤
      δ * sectorNorm label f u) :
    ‖run (carry m c) (combinedData label x f) - combinedData outLabel y g‖ ≤
      δ * Real.sqrt (∑ i, ‖f i‖^2) := by
  let e := turn (flat m N)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← (split e).norm_map,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,
    Real.sq_sqrt (by positivity),← sectorNorm_sum label,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.sub_apply,carry,place_run]
  unfold e
  rw [combinedData_split,combinedData_split,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he i) _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch After Sector
section

/-! # Physical action of the BCH sampler on every path sector of the true branching matrix -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

structure SeparatesPaths (inMark : BranchMid μ d → Bits m)
    (outMark : LetterResults μ (d+1) → Bits m) : Prop where
  input : ∀ c z, inMark c=inMark z ↔ c.path=z.path
  output : ∀ c r, inMark c=outMark r ↔ c.path=cutRows (gtRows r.2) d

theorem mid_sector (h : SeparatesPaths inMark outMark) (c : BranchMid μ d)
    (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    sectorData inMark (midTag n D t) f (inMark c) =
      ∑ j : ValidIn d (lengths μ) (c.path d),
        f (midPath μ c.chain j) • plannedTag n D d t (lengths μ) (c.path d) (packedChoice j.val) := by
  unfold sectorData
  symm
  apply Fintype.sum_of_injective _ (midPath_injective μ c.chain)
  · intro z hz
    exact if_neg (fun he => hz ((midPath_mem c.chain z).mpr ((h.input c z).mp he).symm))
  · intro j
    rw [if_pos ((h.input c (midPath μ c.chain j)).mpr rfl),midTag_path]

theorem out_sector (h : SeparatesPaths inMark outMark) (c : BranchMid μ d)
    (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    sectorData outMark (outTag n D t) (afterVector f) (inMark c) =
      ∑ j : ValidIn d (lengths μ) (c.path d), f (midPath μ c.chain j) •
        ∑ i : ValidOut d (lengths μ) (c.path d), (reduceBlock d (lengths μ) (c.path d) i j:ℂ) •
          plannedTag n D d t (lengths μ) (c.path d) i.val.val := by
  unfold sectorData
  symm
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_of_injective _ (outPath_injective μ c.chain)
  · intro r hr
    exact if_neg (fun he => hr ((outPath_mem c.chain r).mpr ((h.output c r).mp he).symm))
  · intro i
    rw [if_pos ((h.output _ _).mpr (outPath_cut _ _ _).symm),outTag_path,afterVector_path,
      Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul,mul_comm]

theorem empty_sector (h : SeparatesPaths inMark outMark) (f : BranchMid μ d → ℂ)
    {v : Bits m} (hv : v ∉ Set.range inMark)
    (x : BranchMid μ d → Space N) (y : LetterResults μ (d+1) → Space N) :
    sectorData inMark x f v = 0 ∧ sectorData outMark y (afterVector f) v = 0 := by
  constructor
  · exact Finset.sum_eq_zero (fun z _ => if_neg (fun he => hv ⟨z,he.symm⟩))
  apply Finset.sum_eq_zero
  intro r _
  split
  · rename_i he
    have hz : afterVector f r=0 := by
      apply Finset.sum_eq_zero
      intro c _
      have hn : cutRows (gtRows r.2) d ≠ c.path :=
        fun hx => hv ⟨c,((h.output c r).mpr hx.symm).trans he.symm⟩
      simp [afterMatrix,branchAfter,hn]
    rw [hz,zero_smul]
  · rfl

theorem afterSector_action (h : SeparatesPaths inMark outMark) (hn : k+1≤n) (hd : d≤D₀)
    (t : ℕ) (f : BranchMid μ d → ℂ) (u : Bits m) :
    ‖run (plannedCircuit n D₀ d t) (sectorData inMark (midTag n D₀ t) f u) -
      sectorData outMark (outTag n D₀ t) (afterVector f) u‖ ≤
      ((2:ℝ)^t)⁻¹ * sectorNorm inMark f u := by
  by_cases hu : u ∈ Set.range inMark
  · obtain ⟨c,rfl⟩ := hu
    rw [mid_sector h,out_sector h]
    apply planned_action hd (fun r => (SmallCorner.length_le μ r).trans (by omega))
      (fun r => (mid_path_le c d r).trans hn) (midShape c) (chain_shape c.chain d) _ _
      _ (sectorNorm_nonneg _ _ _)
    exact fun j => sectorNorm_bound _ ((h.input c (midPath μ c.chain j)).mpr rfl)
  obtain ⟨hx,hy⟩ := empty_sector h f hu (midTag n D₀ t) (outTag n D₀ t)
  rw [hx,hy,map_zero,sub_zero,norm_zero]
  exact mul_nonneg (by positivity) (sectorNorm_nonneg _ _ _)

theorem afterGlobal_action (h : SeparatesPaths inMark outMark) (hn : k+1≤n) (hd : d≤D₀)
    (t : ℕ) (f : BranchMid μ d → ℂ) :
    ‖run (carry m (plannedCircuit n D₀ d t)) (combinedData inMark (midTag n D₀ t) f) -
      combinedData outMark (outTag n D₀ t) (afterVector f)‖ ≤
      ((2:ℝ)^t)⁻¹ * Real.sqrt (∑ c, ‖f c‖^2) :=
  sector_combine _ _ _ _ _ _ _ (by positivity) (afterSector_action h hn hd t f)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Path Storage
section

/-! # An explicit binary encoding for all lower levels carried intact through the rotation -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

def bandBits (n D : ℕ) := 6 * channelDigits n D
def bandSize (n D : ℕ) := (D+3)*bandBits n D
def levelsSize (n D d : ℕ) := d*bandSize n D
def bandWord (n D : ℕ) (B : ℕ → ℕ) : Packed (D+3) (BitVec (bandBits n D)) :=
  ⟨fun r => BitVec.ofNat _ (B r.val)⟩

def lowerLevels (n D d : ℕ) (X : ℕ → ℕ → ℕ) : Bits (levelsSize n D d) :=
  code (Packed.mk (fun l : Fin d => bandWord n D (X (l.val+1))))

theorem bandCapacity (n D : ℕ) : n < 2^bandBits n D :=
  (prefix_digits n).trans_le (Nat.pow_le_pow_right (by decide)
    (show bits n ≤ bandBits n D from by unfold bandBits channelDigits;omega))

theorem bandWord_injective (hd : d≤D₀) (hB : rowShape B d) (hC : rowShape C d)
    (hb : ∀ r, B r≤n) (hc : ∀ r, C r≤n)
    (h : bandWord n D₀ B = bandWord n D₀ C) : B=C := by
  funext r
  rcases lt_or_ge r d with hr|hr
  · have he := congrArg BitVec.toNat (congrFun (congrArg Packed.data h) ⟨r,by omega⟩)
    change (BitVec.ofNat (bandBits n D₀) (B r)).toNat =
      (BitVec.ofNat (bandBits n D₀) (C r)).toNat at he
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((hb _).trans_lt (bandCapacity _ _)),
      Nat.mod_eq_of_lt ((hc _).trans_lt (bandCapacity _ _))] at he
  rw [hB.2 r hr,hC.2 r hr]

theorem lowerLevels_eq (hd : d≤D₀) (hx : RowChain X₀ d) (hy : RowChain Y₀ d)
    (hX : ∀ r, X₀ d r ≤ n) (hY : ∀ r, Y₀ d r ≤ n) :
    lowerLevels n D₀ d X₀ = lowerLevels n D₀ d Y₀ ↔ X₀=Y₀ := by
  refine ⟨fun h => ?_,fun he => by rw [he]⟩
  apply (cut_eq hx hy).mpr
  intro j hj
  exact bandWord_injective (Nat.le_trans hj hd) (chain_shape hx _) (chain_shape hy _)
    (fun r => (chain_mono hx (show j+1≤d from hj) r).trans (hX r))
    (fun r => (chain_mono hy (show j+1≤d from hj) r).trans (hY r))
    (congrFun (congrArg Packed.data (BitCircuit.Encoding.inj h)) ⟨j,hj⟩)

def midLevels (n D : ℕ) (c : BranchMid μ d) := lowerLevels n D d c.path
def outLevels (n D : ℕ) (r : LetterResults μ (d+1)) :=
  lowerLevels n D d (cutRows (gtRows r.2) d)

theorem lowerLevels_separate (hn : k+1≤n) (hd : d≤D₀) (μ : Shape k) :
    SeparatesPaths (midLevels (μ:=μ) (d:=d) n D₀) (outLevels n D₀) := by
  have hb (c : BranchMid μ d) (r : ℕ) : c.path d r ≤ n := (mid_path_le c d r).trans hn
  constructor
  · intro c z
    exact lowerLevels_eq hd c.chain z.chain (hb c) (hb z)
  intro c r
  apply lowerLevels_eq hd c.chain (cut_chain (gtRows_chain r.2)) (hb c)
  intro j
  rw [cut_top]
  exact (cut_horizontal r.2 j).2.trans ((SmallCorner.length_le r.1.val j).trans hn)

theorem bandBits_fast (hn : Fast n') (hD : Fast e) :
    Fast (fun q => bandBits (n' q) (e q)) :=
  nprod (fast_const 6)
    (nplus (nplus (bits_small.binary.comp hn) (bits_small.binary.comp hD)) (fast_const 4))

theorem bandSize_fast (hn : Fast n') (hD : Fast e) :
    Fast (fun q => bandSize (n' q) (e q)) :=
  nprod (nplus hD (fast_const 3)) (bandBits_fast hn hD)

theorem levelsSize_fast (hn : Fast n') (hD : Fast e) (hd : Fast d') :
    Fast (fun q => levelsSize (n' q) (e q) (d' q)) :=
  nprod hd (bandSize_fast hn hD)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Basis Storage
section

/-! # Both physical basis encodings at a BCH level are injective and carry unit amplitudes -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

abbrev rotationSpan (n D d t : ℕ) := levelsSize n D d + plannedWidth n D d t

def registerPattern (n D d t : ℕ) (B C : ℕ → ℕ) (j : ℕ) :=
  Reach.zeroFill (plannedWidth n D d t)
    (join (calibratedKey d (6*channelDigits n D) B C) (code (BitVec.ofNat (bits D) j)))

def midPattern (n D t : ℕ) (c : BranchMid μ d) : Bits (rotationSpan n D d t) :=
  join (midLevels n D c) (registerPattern n D d t (lengths μ) (c.path d) (packedChoice (midChoice c).val))

def outPattern (n D t : ℕ) (r : LetterResults μ (d+1)) : Bits (rotationSpan n D d t) :=
  join (outLevels n D r) (registerPattern n D d t (lengths μ) (gtRows r.2 d) (outChoice r).val.val)

theorem fill_inj (h : n≤N) : Function.Injective (@Reach.zeroFill n N) := by
  intro x y he
  funext i
  have hi := congrFun he (Fin.castLE h i)
  have hb : (Fin.castLE h i).val<n := i.isLt
  rw [Reach.zeroFill,Reach.zeroFill,dif_pos hb,dif_pos hb] at hi
  exact hi

theorem registerPattern_read {B' C' : ℕ → ℕ} (hd : d≤D₀) (hi : I≤d) (hj : J≤d)
    (he : registerPattern n D₀ d t B C I = registerPattern n D₀ d t B' C' J) : I=J := by
  have hv := fill_inj (channelTagBound d (6*channelDigits n D₀) (bits D₀)
    (channelPrecision D₀ t)) he
  have hb := (UniformDigitCoin.join_eq _ _ _ _).mp hv
  have hg : BitVec.ofNat (bits D₀) I = BitVec.ofNat (bits D₀) J := BitCircuit.Encoding.inj hb.2
  have hf := congrArg BitVec.toNat hg
  rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((hi.trans hd).trans_lt (prefix_digits D₀)),
    Nat.mod_eq_of_lt ((hj.trans hd).trans_lt (prefix_digits D₀))] at hf

theorem midPattern_inj (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (μ : Shape k) :
    Function.Injective (midPattern (μ:=μ) (d:=d) n D₀ t) := by
  intro c z h
  obtain ⟨hx,hy⟩ := (UniformDigitCoin.join_eq _ _ _ _).mp h
  have hp := ((lowerLevels_separate hn hd μ).input c z).mp hx
  have he := packedChoice_injective d (registerPattern_read hd (packedChoice_le _)
    (packedChoice_le _) hy)
  apply mid_ext _ hp
  rw [← midChoice_spec c,← midChoice_spec z,he,hp]

theorem outPattern_inj (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (μ : Shape k) :
    Function.Injective (outPattern (μ:=μ) (d:=d) n D₀ t) := by
  intro r s h
  obtain ⟨hx,hy⟩ := (UniformDigitCoin.join_eq _ _ _ _).mp h
  have hv (u : LetterResults μ (d+1)) (j : ℕ) : cutRows (gtRows u.2) d d j ≤ n := by
    rw [cut_top]
    exact (cut_horizontal u.2 j).2.trans ((SmallCorner.length_le u.1.val _).trans hn)
  have hp := (lowerLevels_eq hd (cut_chain (gtRows_chain r.2)) (cut_chain (gtRows_chain s.2))
    (hv r) (hv s)).mp hx
  have he := registerPattern_read hd (Nat.le_of_lt_succ (outChoice r).val.isLt)
    (Nat.le_of_lt_succ (outChoice s).val.isLt) hy
  apply result_injective
  have hr := extend_cut (gtRows_chain r.2)
  have hs := extend_cut (gtRows_chain s.2)
  rw [gtRows_full _ le_rfl,← outChoice_spec r,hp,he] at hr
  rw [gtRows_full _ le_rfl,← outChoice_spec s] at hs
  exact hr.symm.trans hs

theorem midPattern_state (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    combinedData (midLevels n D) (midTag n D t) f =
      ∑ c, f c • ket (midPattern n D t c) := by
  unfold combinedData
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z => f i • z) (draw_slot (midLevels n D i)
    (registerPattern n D d t (lengths μ) (i.path d) (packedChoice (midChoice i).val)))

theorem outPattern_state (n D t : ℕ) (f : LetterResults μ (d+1) → ℂ) :
    combinedData (outLevels n D) (outTag n D t) f =
      ∑ r, f r • ket (outPattern n D t r) := by
  unfold combinedData
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z => f i • z) (draw_slot (outLevels n D i)
    (registerPattern n D d t (lengths μ) (gtRows i.2 d) (outChoice i).val.val))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch One Level
section

/-! # A uniformly generated physical implementation of the entire afterMatrix, with coherent control -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

def rotationCircuit (n D d t : ℕ) :=
  carry (levelsSize n D d) (plannedCircuit n D d t)
def levelCircuit (n D d t : ℕ) := parkCircuit (rotationCircuit n D d t)

theorem rotationSpan_fast (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Fast (fun q => rotationSpan (n' q) (e q) (d' q) (p' q)) :=
  nplus (levelsSize_fast hn hD hd) (plannedWidth_fast hn hD hd ht)

theorem rotationCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => rotationSpan (n' q) (e q) (d' q) (p' q))
      (fun q => rotationCircuit (n' q) (e q) (d' q) (p' q)) :=
  carry_uniform (plannedCircuit_print hn hD hd ht) (levelsSize_fast hn hD hd)

theorem levelCircuit_print (hn : Fast n') (hD : Fast e) (hd : Fast d') (ht : Fast p') :
    Uniform parameters (fun q => rotationSpan (n' q) (e q) (d' q) (p' q)+3)
      (fun q => levelCircuit (n' q) (e q) (d' q) (p' q)) :=
  parkCircuit_print (rotationCircuit_print hn hD hd ht)

theorem levelCircuit_cost (n D d t : ℕ) :
    (levelCircuit n D d t).length ≤ plannedConstant*(D+1)*(d+2)^2*(plannedScale n D t)^2 := by
  apply (parkCircuit_fee _).2.trans
  rw [rotationCircuit,SchurControl.length]
  exact plannedCircuit_bound _ _ _ _

theorem levelCircuit_physical (n D d t : ℕ) (b : Bool) (v : Space (rotationSpan n D d t)) :
    run (levelCircuit n D d t) (skipSlot _ b v) =
      skipSlot _ b (if b then v else run (rotationCircuit n D d t) v) :=
  parkCircuit_run (quiet_carry _ (quiet_channelCircuit _ _ _ _)) b v

theorem rotation_action (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (f : BranchMid μ d → ℂ) :
    ‖run (rotationCircuit n D₀ d t) (∑ c, f c • ket (midPattern n D₀ t c)) -
      ∑ r, afterVector f r • ket (outPattern n D₀ t r)‖ ≤
      ((2:ℝ)^t)⁻¹ * ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (BranchMid μ d))‖ := by
  have h := afterGlobal_action (lowerLevels_separate hn hd μ) hn hd t f
  rw [midPattern_state,outPattern_state] at h
  have he : Real.sqrt (∑ c, ‖f c‖^2) =
      ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (BranchMid μ d))‖ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  rwa [he] at h

theorem levelCircuit_action (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (f : BranchMid μ d → ℂ) :
    ‖run (levelCircuit n D₀ d t)
        (skipSlot _ false (∑ c, f c • ket (midPattern n D₀ t c))) -
      skipSlot _ false (∑ r, afterVector f r • ket (outPattern n D₀ t r))‖ ≤
      ((2:ℝ)^t)⁻¹ * ‖∑ c, f c • ket (midPattern n D₀ t c)‖ := by
  rw [levelCircuit_physical,if_neg Bool.false_ne_true,← map_sub,LinearIsometry.norm_map,
    norm_basis _ (midPattern_inj hn hd t μ)]
  exact rotation_action hn hd t f

def levelRequestWidth (q : ℕ) :=
  rotationSpan q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2 + 3

def levelRequest (q : ℕ) : Circuit (levelRequestWidth q) :=
  levelCircuit q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem levelRequest_uniform : Uniform parameters levelRequestWidth levelRequest :=
  levelCircuit_print (TMPair.unpair.fst.comp TMPair.unpair.fst)
    (TMPair.unpair.snd.comp TMPair.unpair.fst) (TMPair.unpair.fst.comp TMPair.unpair.snd)
    (TMPair.unpair.snd.comp TMPair.unpair.snd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch One Level Cost
section

/-! # Explicit width and gate polynomials for the family of controlled BCH levels -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

def levelConstant := plannedConstant+27

theorem level_width (n D d t : ℕ) (hd : d≤D) :
    rotationSpan n D d t + 3 ≤ levelConstant*(D+3)^2*(plannedScale n D t)^2 := by
  have hq := plannedWidth_bound n D d t
  have hs : 1 ≤ plannedScale n D t := by unfold plannedScale;omega
  have hb : bandBits n D ≤ 24 * plannedScale n D t := by
    unfold plannedScale bandBits channelDigits
    omega
  have hbs : bandBits n D ≤ 24 * (plannedScale n D t)^2 :=
    hb.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2≠0) _))
  have he : levelsSize n D d ≤ 24 * (D+3)^2 * (plannedScale n D t)^2 := by
    apply (Nat.mul_le_mul (show d≤D+3 by omega) (Nat.mul_le_mul_left (D+3) hbs)).trans
    exact le_of_eq (by ring)
  have hu := hq.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left plannedConstant
    (Nat.pow_le_pow_left (show d+2≤D+3 by omega) 2)))
  have h₁ : 1 ≤ (D+3)^2 * (plannedScale n D t)^2 :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos hs _)
  rw [rotationSpan,levelConstant,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 27]
  rw [Nat.mul_assoc 24] at he
  omega

theorem level_gates (n D d t : ℕ) (hd : d≤D) :
    (levelCircuit n D d t).length ≤ levelConstant*(D+3)^3*(plannedScale n D t)^2 := by
  apply (levelCircuit_cost n D d t).trans
  rw [show (D+3)^3=(D+3)*(D+3)^2 by ring,← Nat.mul_assoc levelConstant]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_add_right _ _) (by omega))
    (Nat.pow_le_pow_left (by omega) _))

theorem controlled_level (hn : k+1≤n) (hd : d≤D₀) (t : ℕ) (μ : Shape k) :
    Function.Injective (midPattern (μ:=μ) (d:=d) n D₀ t) ∧
    Function.Injective (outPattern (μ:=μ) (d:=d) n D₀ t) ∧
    (∀ v, run (levelCircuit n D₀ d t) (skipSlot _ true v) = skipSlot _ true v) ∧
    ∀ f : BranchMid μ d → ℂ, ‖run (levelCircuit n D₀ d t)
        (skipSlot _ false (∑ c, f c • ket (midPattern n D₀ t c))) -
      skipSlot _ false (∑ r, afterVector f r • ket (outPattern n D₀ t r))‖ ≤
      ((2:ℝ)^t)⁻¹ * ‖∑ c, f c • ket (midPattern n D₀ t c)‖ :=
  ⟨midPattern_inj hn hd _ _,outPattern_inj hn hd _ _,
    levelCircuit_physical _ _ _ _ true,levelCircuit_action hn hd t⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Stage Types
section

/-! # Dense GT words shared by the level transition, letter recursion and final label conversion -/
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
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open LabelConversion (Packed)
variable {j₀ i₀ : BitVec a} {t₁ : BitVec p} {coin : Bool}

open SchurControl (carry)
open GridFlagAux Control ShuffleLift
open scoped InnerProductSpace
variable {a' d' p' n' N' : ℕ → ℕ}

variable {v₀ v₁ : Bits (controlWidth d w)} {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

open SmallBatch (clear clear_iff tail)
open SmallReflectionTM (Sets)

variable {hw : 3<w} {hw' : ∀ q, 3<e q}

open SmallAmplify (step sin_next cos_next)
open Real (cos abs_cos_le_one abs_sin_le_one cos_pi_div_three cos_le_cos_of_nonneg_of_le_pi
  pi_pos cos_pi_div_two sin_pi_div_two_sub)
open GridAmplification (angle_bounds)
open SmallReflection (phase phase_apply phase_ket weight)

variable {src : ValidIn d B C} {dst : ValidOut d B C} {hcap : d<2^a}

variable {α : Type} [Fintype α] {δ : ℝ}

open SmallCycleControl (bits)
variable {D₀ : ℕ}

open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
variable {μ : Shape k} {X₀ : ℕ → ℕ → ℕ}

variable {β : Type} [Fintype β] {label : α → Bits m} {outLabel : β → Bits m}

variable {inMark : BranchMid μ d → Bits m} {outMark : LetterResults μ (d+1) → Bits m}

variable {Y₀ : ℕ → ℕ → ℕ}

abbrev channelBand (D : ℕ) (j : ℕ) : Bits (bits D) := BitCircuit.code (A:=BitVec (bits D)) (BitVec.ofNat (bits D) j)
abbrev rackWidth (n D d : ℕ) := levelsSize n D d + bits D

def rackWord (n D d : ℕ) (X : ℕ → ℕ → ℕ) (j : ℕ) : Bits (rackWidth n D d) :=
  join (lowerLevels n D d X) (channelBand D j)

def updateBand (d : ℕ) (j : ℕ) (B : ℕ → ℕ) :=
  if j≤d then incRow B j else B

abbrev stageSpan (n D d t : ℕ) := bandSize n D + (rotationSpan n D d t + 3)

def stageRecord (n D d t : ℕ) (B : ℕ → ℕ) (X : ℕ → ℕ → ℕ) (j : ℕ) :
    Bits (stageSpan n D d t) :=
  join (code (bandWord n D B)) (join
    (join (lowerLevels n D d X) (registerPattern n D d t B (X d) j))
    (skipper (decide (d<j))))

abbrev denseSpan (n D : ℕ) := levelsSize n D D + n*bits D
def denseLabel {n D : ℕ} (l : Tableaux.SchurLabel n D) : Bits (denseSpan n D) :=
  join (lowerLevels n D D (gtRows l.2.1))
    (SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Layout
section

/-! # An uncompressed GT grid on the original alphabet -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

/-- Keeping the original symbols as levels lets the grid sweeps retain empty levels. -/
def denseLayout (J : Tableau n D) : LabelConversion.Layout n D where
  row i := ⟨(raw J i).1.1.val,
    (Tableaux.row_le_letter J.2 (SchurCode.rowMajor J.1 i)).trans_lt (symbols J i).isLt⟩
  level := symbols J
  sorted := by
    intro i j hij
    apply LabelConversion.slot_le.mpr
    have h := (SchurCode.rowMajor_order J.1).monotone hij
    rcases Prod.Lex.le_iff.mp h with h|⟨hr,hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨Fin.ext (congrArg (fun x : Fin n => x.val) hr),J.2.property.1
        (show SchurCode.rowMajor J.1 i ≤ SchurCode.rowMajor J.1 j from ⟨hr.le,hc⟩)⟩

theorem denseLayout_column (J : Tableau n D) (i : Fin n) :
    (denseLayout J).column i = (raw J i).1.2.val :=
  LabelConversion.actual_column J i

theorem denseLayout_length (J : Tableau n D) (r k : Fin D) :
    (denseLayout J).length r k = gtRows J.2 (k.val+1) r.val := by
  let F := SchurCode.rowMajor J.1
  have hc (i : Fin n) :
      (denseLayout J).row i = r ∧ (denseLayout J).level i ≤ k ↔
      (row (F i)).val = r.val ∧ F i ∈ gt J.2 (k.val+1) := by
    rw [gt_mem,Nat.lt_succ_iff,Fin.ext_iff]
    rfl
  rw [← Finset.card_range (gtRows _ _ _),LabelConversion.Layout.length]
  apply Finset.card_bij (fun i _ => (col (F i)).val)
  · intro i hi
    obtain ⟨hr,hg⟩ := (hc i).mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr ((rowExtent_mem (gt_lower _ _) _ _).mpr ⟨F i,hg,hr,rfl⟩)
  · intro i hi j hj he
    have hr := ((hc i).mp (Finset.mem_filter.mp hi).2).1
    have hs := ((hc j).mp (Finset.mem_filter.mp hj).2).1
    exact F.injective (Subtype.ext (Prod.ext (Fin.ext (hr.trans hs.symm)) (Fin.ext he)))
  · intro a ha
    obtain ⟨c,hg,hr,hc'⟩ := (rowExtent_mem (gt_lower J.2 (k.val+1)) _ _).mp
      (Finset.mem_range.mp ha)
    obtain ⟨i,rfl⟩ := F.surjective c
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc i).mpr ⟨hr,hg⟩⟩,hc'⟩

theorem denseLayout_grid (J : Tableau n D) (r k : Fin D) :
    ((denseLayout J).grid (slot r k)).val = gtRows J.2 (k.val+1) r.val := by
  rw [LabelConversion.Layout.grid,LabelConversion.coord_slot,idx_val ((denseLayout J).length_le _ _)]
  exact denseLayout_length _ _ _

theorem denseLayout_bound (J : Tableau n D) (r k : Fin D) :
    gtRows J.2 (k.val+1) r.val < 2^bits n := by
  rw [← denseLayout_length]
  exact ((denseLayout J).length_le _ _).trans_lt (prefix_digits n)

theorem denseLayout_tail (J : Tableau n D) (k : Fin D) (hr : D≤r) :
    gtRows J.2 (k.val+1) r = 0 :=
  (chain_shape (gtRows_chain J.2) _).2 r (k.isLt.trans_le hr)

theorem denseVec_read {P : ℕ → ℕ} (a : ℕ) :
    Reads v P (code (BitVec.ofNat w a)) ↔ Encodes v w P a := by
  have ha (i : Fin w) : code (BitVec.ofNat w a) i = a.testBit i.val := by
    change (BitVec.ofNat w a).getLsbD i.val = _
    rw [BitVec.getLsbD_ofNat,decide_eq_true i.isLt,Bool.true_and]
  exact ⟨fun h i hi => (h ⟨i,hi⟩).trans (ha ⟨i,hi⟩),fun h i => (h _ i.isLt).trans (ha i).symm⟩

theorem denseBand_width (n D : ℕ) : bits n ≤ bandBits n D := by
  unfold bandBits channelDigits
  omega

theorem denseBits_mono (hD : D≤n) : bits D ≤ bits n :=
  Nat.clog_mono_right 2 (Nat.succ_le_succ hD)

theorem denseSymbol_width (hD : D≤n) : SmallValid.bits D ≤ bits n :=
  Nat.clog_mono_right 2 (hD.trans (Nat.le_succ n))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Ports
section

/-! # Reading and writing the transposed, zero-extended GT bands -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

def denseRawPorts (n D : ℕ) :=
  highBank (compactCellsSize n D) (SmallValid.bits D) (symbolPorts n D)

theorem denseRawPorts_ready (n D : ℕ) : CellBanksReady (compactCellsSize n D+2) n
    (rowPorts n D) (colPorts n D) (denseRawPorts n D) :=
  ⟨(cellPorts_ready n D).1,(cellPorts_ready n D).2,
    highBank_safe (Nat.lt_add_of_pos_right (by decide))
      (lift_bank (symbolPorts_available n D) (Nat.le_add_right ..)) _⟩

theorem denseRawPorts_read (hd : D≤n) (hx : AtBits v 0 (code (cellInput J)))
    (hz : FixedPair v (compactCellsSize n D)) :
    CellBanks v (denseLayout J) (rowPorts n D) (colPorts n D) (denseRawPorts n D) := by
  obtain ⟨hr,hc⟩ := cellPorts_read hx hz
  refine ⟨hr,hc,?_⟩
  intro i
  exact read_index ((symbols J i).isLt.le.trans hd) (zeroPad_read hz (symbolPorts_read hx i)
    ((symbols J i).isLt.trans_le (Nat.le_pow_clog (by decide) _)) _)

theorem denseReturn_read (hd : D≤n) (h : CellBanks v (denseLayout J) X Y A) :
    Reads v (returnCells n D X Y A) (code (cellInput J)) := by
  unfold returnCells
  apply reads_packed
  intro i
  have hy := h.2.1 i
  rw [LabelConversion.Layout.columns,denseLayout_column] at hy
  exact ((returnCoordinate (raw J i).1.1 (h.1 i)).paired
    (returnCoordinate (raw J i).1.2 hy)).paired
    ((reads_word (fin_numbered (symbols J i))).mpr (fun j hj =>
      fetch_index ((symbols J i).isLt.le.trans hd) (h.2.2 i) j (hj.trans_le (denseSymbol_width hd))))

def denseGridInput (n D j : ℕ) :=
  wordAt (0+bandSize n D*(j%D)) (bandBits n D) (j/D)

theorem denseGridInput_safe (n D : ℕ) :
    Available (levelsSize n D D) (D*D) (bits n) (denseGridInput n D) := by
  intro j hj
  have hd := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hk := Nat.mod_lt j hd
  have hr := Nat.div_lt_of_lt_mul hj
  have he := step_limit (bandSize n D) 0 hk
  rw [Nat.zero_add, Nat.zero_add, Nat.mul_comm _ D] at he
  exact (shrink_bank (wordAt_before (0+bandSize n D*(j%D)) (D+3) (bandBits n D))
    (denseBand_width n D) _ (by omega)).weaken (by rw [Nat.zero_add];exact he)

theorem denseGridInput_read (h : AtBits v 0 (lowerLevels n D D (gtRows J.2))) :
    WordBank v (denseGridInput n D) (denseLayout J).grid := by
  intro j
  obtain ⟨⟨r,k⟩,rfl⟩ := (finProdFinEquiv : Fin D × Fin D ≃ Fin (D*D)).surjective j
  have hu : AtBits v (0+bandSize n D*k.val)
      (code (bandWord n D (gtRows J.2 (k.val+1)))) := packed_at h k
  have hv := (denseVec_read (w:=bandBits n D) (gtRows J.2 (k.val+1) r.val)).mp (packed_at hu ⟨r.val,by omega⟩)
  change Encodes v (bits n) (denseGridInput n D (k.val+D*r.val))
    ((denseLayout J).grid (slot r k)).val
  rw [denseGridInput,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt k.isLt),Nat.div_eq_of_lt k.isLt,Nat.zero_add r.val,
    denseLayout_grid]
  exact fun j hj => hv j (hj.trans_le (denseBand_width n D))

def denseGTWord (z n D : ℕ) (A : DataBank) (k r : ℕ) :=
  if r<D then zeroHigh z (bits n) (A (k+D*r)) else fixedWord z 0

def denseGridOutput (z n D : ℕ) (A : DataBank) :=
  interleave (bandSize n D) (fun k => interleave (bandBits n D) (denseGTWord z n D A k))

theorem denseGridOutput_ready (hz : z+2≤N) (ha : Available N (D*D) (bits n) A) :
    Accepts N (levelsSize n D D) (denseGridOutput z n D A) := by
  apply interleave_safe
  intro k hk
  apply interleave_safe
  intro r _
  rw [denseGTWord]
  split
  next hr => exact zeroHigh_safe (by omega) (ha _ (cell_limit hr hk)) _
  next => exact (fixedWord_safe _ _ _).weaken hz

theorem denseGridOutput_read (hz : FixedPair v z) (ha : WordBank v A (denseLayout J).grid) :
    Reads v (denseGridOutput z n D A) (lowerLevels n D D (gtRows J.2)) := by
  refine reads_packed (x:=Packed.mk (fun k : Fin D => bandWord n D (gtRows J.2 (k.val+1))))
    (Z:=fun k => interleave (bandBits n D) (denseGTWord z n D A k)) ?_
  intro k
  refine reads_packed (x:=bandWord n D (gtRows J.2 (k.val+1)))
    (Z:=denseGTWord z n D A k.val) ?_
  intro r
  refine (denseVec_read (w:=bandBits n D) (P:=denseGTWord z n D A k.val r.val)
    (gtRows J.2 (k.val+1) r.val)).mpr ?_
  rw [denseGTWord]
  split
  next hr =>
    have hh := ha (slot ⟨r.val,hr⟩ k)
    rw [denseLayout_grid] at hh
    exact zeroPad_read hz hh (denseLayout_bound J ⟨r.val,hr⟩ k) _
  next hr =>
    rw [denseLayout_tail J k (by omega)]
    exact fixedWord_run hz _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Grid
section

/-! # Clean conversion between dense GT bands and compact cell records -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

theorem denseLevels_pos (hn : 2≤n) (hd : 2≤D) : 0<levelsSize n D D :=
  Nat.mul_pos (stdNonzero hd) (Nat.mul_pos (by omega)
    ((prefix_positive (stdNonzero hn)).trans_le (denseBand_width n D)))

def denseLoadBank (n D : ℕ) :=
  loadGTBank (compactCellsSize n D+2) n D (rowPorts n D) (denseRawPorts n D)

def denseGridLoad (hn : 2≤n) (hd : 2≤D) : BinaryMap (compactCellsSize n D) (levelsSize n D D) where
  count := 2+loadGTSize n D
  rows := concatAt 2 firstPair (loadGTRows (compactCellsSize n D+2) n D
    (rowPorts n D) (colPorts n D) (denseRawPorts n D))
  out := denseGridOutput (compactCellsSize n D) n D (denseLoadBank n D)
  pos := denseLevels_pos hn hd
  safe := concat_safe (firstPair_safe _) (loadGT_safe (denseRawPorts_ready n D) D)
  ready := by
    rw [← Nat.add_assoc]
    exact denseGridOutput_ready (Nat.le_add_right ..) (loadGT_before (denseRawPorts_ready n D) D)

theorem denseGridLoad_action (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (J : Tableau n D) :
    ComputesBits (denseGridLoad hn hd) (code (cellInput J)) (lowerLevels n D D (gtRows J.2)) := by
  intro v hv hs
  unfold denseGridLoad at hs
  dsimp only at hs
  obtain ⟨ha,hb⟩ := concat_run hs
  have hz := firstPair_run ha
  exact denseGridOutput_read hz (loadGT_action hu (denseRawPorts_read hu hv hz) hb)

def denseGridReturn (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    BinaryMap (levelsSize n D D) (compactCellsSize n D) where
  count := columnSweepCost n D
  rows := columnSweepRows (levelsSize n D D) n D (denseGridInput n D)
  out := returnCells n D (expandGTBank (levelsSize n D D) n D)
    (columnSweepBank (levelsSize n D D) n D)
    (rowRankPort n (expandGTBank (levelsSize n D D) n D))
  pos := compactCellsPos hn hd
  safe := columnSweep_safe (denseGridInput_safe n D)
  ready := by
    obtain ⟨hx,hy,hr⟩ := columnSweep_before (levelsSize n D D) n D
    exact returnCells_safe hx hy (shrink_bank hr (denseSymbol_width hu))

theorem denseGridReturn_action (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (J : Tableau n D) :
    ComputesBits (denseGridReturn hn hd hu) (lowerLevels n D D (gtRows J.2)) (code (cellInput J)) := by
  intro v hv hs
  exact denseReturn_read hu (columnSweep_action hu (denseGridInput_read hv) hs)

def denseGridRoom (n D : ℕ) := levelsSize n D D + compactCellsSize n D +
  columnSweepCost n D + (2+loadGTSize n D) + 3

theorem denseGridIn (n D : ℕ) : levelsSize n D D ≤ denseGridRoom n D := by
  unfold denseGridRoom
  omega

theorem denseGridOut (n D : ℕ) : compactCellsSize n D ≤ denseGridRoom n D := by
  unfold denseGridRoom
  omega

def denseGridCodec (hn : 2≤n) (hd : 2≤D) (hu : D≤n) : Circuit (denseGridRoom n D) :=
  codec (denseGridReturn hn hd hu) (denseGridLoad hn hd)

theorem denseGridCodec_run (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (J : Tableau n D) :
    run (denseGridCodec hn hd hu)
      (ReachPad (denseGridIn n D) (ket (lowerLevels n D D (gtRows J.2)))) =
    ReachPad (denseGridOut n D) (ket (code (cellInput J))) :=
  codec_run (denseGridReturn_action hn hd hu J) (denseGridLoad_action hn hd hu J)

theorem denseGridCodec_fee (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    (denseGridCodec hn hd hu).length ≤ 12*(columnSweepCost n D+(2+loadGTSize n D)) +
      levelsSize n D D + 2*compactCellsSize n D :=
  codec_fee (denseGridReturn hn hd hu) (denseGridLoad hn hd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Grid TM
section

/-! # Binary generation of the dense grid converter -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

theorem denseRawPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseRawPorts (f q) (g q)) :=
  fun {_} hi {_} hj => highBank_fast (compactCellsSize_fast hf hg) (index_fast.comp hg)
    (symbolPorts_fast hf hg) hi hj

theorem denseGridInput_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseGridInput (f q) (g q)) :=
  fun {_} hi {_} hj => wordAt_fast (nplus (fast_const 0)
    (nprod (bandSize_fast hf hg) (TMDiv.nat_mod.comp (hi.pair hg))))
    (bandBits_fast hf hg) (TMDiv.nat_div.comp (hi.pair hg)) hj

theorem denseGridOutput_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hr : BinaryBank R) :
    TableBits (fun q => denseGridOutput (l q) (f q) (g q) (R q)) := by
  apply interleave_fast (bandSize_fast hf hg)
  intro k hk
  apply interleave_fast (bandBits_fast hf hg)
  intro r hr' i hi
  unfold denseGTWord
  simp only [ite_apply]
  exact A2TM.choose (p:=fun q => r q < g q) (nat_lt.comp (hr'.pair hg))
    (zeroHigh_fast hl (bits_small.binary.comp hf) (hr (nplus hk (nprod hg hr'))) hi)
    (fixedWord_fast hl (fast_const 0) hi)

theorem denseLoadBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseLoadBank (f q) (g q)) :=
  fun {_} hi {_} hj => loadGTBank_fast (nplus (compactCellsSize_fast hf hg) (fast_const 2))
    hf hg (rowPorts_fast hf hg) (denseRawPorts_fast hf hg) hi hj

theorem denseGridLoad_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => denseGridLoad (hn q) (hd q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hu := hg.comp TMPair.unpair.fst
  have hz := compactCellsSize_fast ht hu
  refine ⟨nplus (fast_const 2) (loadGTSize_fast hf hg),?_,fun {_} hi =>
    denseGridOutput_fast hz ht hu (denseLoadBank_fast ht hu) hi⟩
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (loadGTRows_fast (nplus hz (fast_const 2)) ht hu (rowPorts_fast ht hu)
      (colPorts_fast ht hu) (denseRawPorts_fast ht hu)) hi

theorem denseGridReturn_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    BinaryPrinted (fun q => denseGridReturn (hn q) (hd q) (hu q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hs := hg.comp TMPair.unpair.fst
  have hz := levelsSize_fast ht hs hs
  exact ⟨columnSweepCost_fast hf hg,
    fun {_} hi => columnSweepRows_fast hz ht hs (denseGridInput_fast ht hs) hi,
    fun {_} hi => returnCells_fast ht hs (expandGTBank_fast hz ht hs) (columnSweepBank_fast hz ht hs)
      (rowRankPort_fast ht (expandGTBank_fast hz ht hs)) hi⟩

theorem denseGridRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseGridRoom (f q) (g q)) :=
  nplus (nplus (nplus (nplus (levelsSize_fast hf hg hg) (compactCellsSize_fast hf hg))
    (columnSweepCost_fast hf hg)) (nplus (fast_const 2) (loadGTSize_fast hf hg))) (fast_const 3)

theorem denseGridCodec_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseGridRoom (f q) (g q))
      (fun q => denseGridCodec (hn q) (hd q) (hu q)) :=
  codec_print (levelsSize_fast hf hg hg) (compactCellsSize_fast hf hg)
    (denseGridReturn_print hf hg hn hd hu) (denseGridLoad_print hf hg hn hd)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Count
section

/-! # Reading the sequence of row channels and accumulating all prefix partitions -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {μ : Shape n} {xs : List ℕ}

open Transfer (pathCount)

def denseRowBits (n D : ℕ) (xs : List ℕ) := listWords n (bits D) (rowVal xs)

theorem denseRowBits_eq (l : SchurLabel n D) :
    SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val) =
      denseRowBits n D (entryRows l.2.2) := by
  funext b
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (bits D) ≃ Fin (n*bits D)).surjective b
  rw [SchurCode.pack_bit]
  refine Eq.trans ?_ (listWords_at (rowVal (entryRows l.2.2)) i j).symm
  rw [entryRows_row]
  change (BitVec.ofNat (bits D) (SchurCode.position l i).1.val).getLsbD j.val = _
  rw [BitVec.getLsbD_ofNat,decide_eq_true j.isLt,Bool.true_and]
  rfl

def denseRowPorts (n D : ℕ) :=
  highBank (n*bits D) (bits D) (wordAt 0 (bits D))

def denseCounterLoc (n D j : ℕ) := n*bits D+2+stepCountCost (bits n)*j
def denseCounter (n D j : ℕ) := stepCountOut (denseCounterLoc n D j) (bits n)
def densePrior (n D j : ℕ) :=
  if j<D then fixedWord (n*bits D) 0 else denseCounter n D (j-D)

def denseCounts (n D : ℕ) :=
  concatAt 2 firstPair (tile (stepCountCost (bits n)) fun j =>
    stepCountRows (denseCounterLoc n D j) (n*bits D) (bits n) (j%D)
      (denseRowPorts n D (j/D)) (densePrior n D j))

theorem denseRowPorts_safe (n D : ℕ) :
    Available (n*bits D+2) n (bits n) (denseRowPorts n D) :=
  highBank_safe (Nat.lt_add_of_pos_right (by decide))
    (lift_bank (wordAt_before 0 n (bits D)) (by omega)) _

theorem denseCounter_before (n D : ℕ) (hj : j<k) :
    Accepts (denseCounterLoc n D k) (bits n) (denseCounter n D j) :=
  (stepCount_before _ _).weaken (step_limit _ _ hj)

theorem densePrior_safe (n j : ℕ) (hd : 0<D) :
    Accepts (denseCounterLoc n D j) (bits n) (densePrior n D j) := by
  rw [densePrior]
  split
  · exact (fixedWord_safe _ _ _).weaken (Nat.le_add_right ..)
  · exact denseCounter_before _ _ (by omega)

theorem denseCounts_safe (n D : ℕ) :
    Live (n*bits D) (countFee n D (bits n)) (denseCounts n D) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro j hj
  have hd := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  exact stepCount_safe (Nat.le_add_right ..)
    ((denseRowPorts_safe n D _ ((Nat.div_lt_iff_lt_mul hd).mpr hj)).weaken (Nat.le_add_right ..))
    (densePrior_safe _ _ hd) _

theorem denseCounts_cell (hx : RowsValid xs n D (bits n))
    (hv : AtBits v 0 (denseRowBits n D xs))
    (hs : Runs (n*bits D) (countFee n D (bits n)) (denseCounts n D) v)
    (hr : r<D) (hi : i<n) :
    Encodes v (bits n) (denseCounter n D (r+D*i)) (pathCount xs (i+1) r) := by
  obtain ⟨hz,ht⟩ := concat_run hs
  have h₀ := firstPair_run hz
  have hp := Nat.zero_lt_of_lt hr
  induction i with
  | zero | succ i ih =>
    have hi' : _ < xs.length := hi.trans_eq hx.1.symm
    have he := tile_run ht _ (cell_limit hi hr)
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at he
    have hu := zeroPad_read h₀ (listWord_input hv hi)
      ((hx.2.1 _ hi).trans (prefix_digits D)) (bits n)
    rw [count_step hi']
    refine stepCount_run h₀ hu ?_ (hx.row hi) (hr.trans_le hx.2.2.1 |>.trans hx.2.2.2) ?_ he
    · unfold densePrior
      first
      | simp only [Nat.mul_zero,Nat.add_zero,if_pos hr,count_zero]
        exact fixedWord_run h₀ 0 _
      | rw [Nat.mul_succ,if_neg (by omega),← Nat.add_assoc,Nat.add_sub_cancel]
        apply_assumption
        omega
    · rw [← count_step hi']
      exact hx.bound _ _

theorem denseCounts_run (hx : RowsValid xs n D (bits n))
    (hv : AtBits v 0 (denseRowBits n D xs))
    (hs : Runs (n*bits D) (countFee n D (bits n)) (denseCounts n D) v)
    (hj : j<n*D) : Encodes v (bits n) (denseCounter n D j) (partitionVal xs D j) := by
  have hd := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hh := denseCounts_cell hx hv hs (Nat.mod_lt j hd) ((Nat.div_lt_iff_lt_mul hd).mpr hj)
  rw [Nat.mod_add_div] at hh
  exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Rows
section

/-! # Reversible conversion of a standard tableau between row channels and prefix counts -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

theorem denseRows_pos (hn : 2≤n) (hd : 2≤D) : 0<n*bits D :=
  Nat.mul_pos (stdNonzero hn) (prefix_positive (stdNonzero hd))

def denseCountMap (hn : 2≤n) (hd : 2≤D) : BinaryMap (n*bits D) (countSize n D (bits n)) where
  count := countFee n D (bits n)
  rows := denseCounts n D
  out := interleave (bits n) (denseCounter n D)
  pos := Nat.mul_pos (Nat.mul_pos (stdNonzero hn) (stdNonzero hd)) (prefix_positive (stdNonzero hn))
  safe := denseCounts_safe n D
  ready := by
    rw [countFee,← Nat.add_assoc]
    exact interleave_safe (k:=n*D) (fun _ hj => denseCounter_before n D hj)

def denseChangeMap (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    BinaryMap (countSize n D (bits n)) (n*bits D) where
  count := changeFee n D (bits n)
  rows := changeProgram n D (bits n)
  out := interleave (bits D) (changeResult n D (bits n))
  pos := denseRows_pos hn hd
  safe := changeProgram_safe n D (bits n)
  ready := by
    rw [changeFee,← Nat.add_assoc]
    have hh := denseBits_mono hu
    exact interleave_safe (fun _ hi j hj => changeBus_before n D (bits n)
      (cell_limit hi (Nat.sub_lt (stdNonzero hd) Nat.one_pos)) j (hj.trans_le (hh.trans (Nat.le_add_right _ _))))

theorem denseCountMap_action (hn : 2≤n) (hd : 2≤D) (hx : RowsValid xs n D (bits n)) :
    ComputesBits (denseCountMap hn hd) (denseRowBits n D xs) (partitionBits xs n D (bits n)) :=
  fun _ hv hs => listWord_output (fun _ hj => denseCounts_run hx hv hs hj)

theorem denseChangeMap_action (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (hx : RowsValid xs n D (bits n)) :
    ComputesBits (denseChangeMap hn hd hu) (partitionBits xs n D (bits n)) (denseRowBits n D xs) := by
  intro v hv hs
  have hc : PartitionValues v xs D (bits n) :=
    fun _ hj => listWord_input hv (by rwa [hx.1] at hj)
  refine listWord_output (B:=changeResult n D (bits n)) ?_
  intro i hi
  have hh := changeProgram_run hx hc hs hi
  exact fun j hj => (split_value (hx.row hi) hh).1 j (hj.trans_le (denseBits_mono hu))

def denseCountRoom (n D : ℕ) := n*bits D + countSize n D (bits n) +
  countFee n D (bits n) + changeFee n D (bits n) + 3

def denseRowCodec (hn : 2≤n) (hd : 2≤D) (hu : D≤n) : Circuit (denseCountRoom n D) :=
  codec (denseCountMap hn hd) (denseChangeMap hn hd hu)

theorem denseCountIn (n D : ℕ) : n*bits D ≤ denseCountRoom n D := by
  unfold denseCountRoom
  omega

theorem denseCountOut (n D : ℕ) : countSize n D (bits n) ≤ denseCountRoom n D := by
  unfold denseCountRoom
  omega

theorem denseRowCodec_run (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (denseRowCodec hn hd hu) (ReachPad (denseCountIn n D)
      (ket (SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val)))) =
    ReachPad (denseCountOut n D) (ket (sequenceBits l.2.2 D)) := by
  rw [denseRowBits_eq]
  have hv := entryRows_valid l.2.2 (Tableaux.schur_height l) hu (prefix_digits n)
  exact codec_run (denseCountMap_action hn hd hv) (denseChangeMap_action hn hd hu hv)

theorem denseRowCodec_fee (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    (denseRowCodec hn hd hu).length ≤ standardBudget n D := by
  refine (codec_fee (denseCountMap hn hd) (denseChangeMap hn hd hu)).trans ?_
  have he := Nat.mul_le_mul (Nat.le_mul_of_pos_right n (stdNonzero hd)) (denseBits_mono hu)
  have ht := Nat.mul_pos (stdNonzero hn) (stdNonzero hd)
  change 12*(countFee n D (bits n)+changeFee n D (bits n))+n*bits D+2*countSize n D (bits n) ≤ _
  unfold countFee stepCountCost changeFee changedCost exactCost sumFee countSize standardBudget
  ring_nf at he ht ⊢
  omega

theorem denseCountRoom_le (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    denseCountRoom n D ≤ standardBudget n D := by
  refine le_trans ?_ (standardWidth_le hn (stdNonzero hd))
  have he := Nat.mul_le_mul_left n ((denseBits_mono hu).trans (Nat.le_add_right _ (bits n)))
  unfold denseCountRoom standardWidth prefixRoom prefixSize
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Rows TM
section

/-! # Binary generation of the row-channel converter -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

theorem denseRowPorts_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseRowPorts (f q) (g q)) := by
  have hw := bits_small.binary.comp hg
  exact fun {_} hi {_} hj => highBank_fast (nprod hf hw) hw
    (fun {_} hi => wordAt_fast (fast_const 0) hw hi) hi hj

theorem denseCounterLoc_fast (hf : Fast f) (hg : Fast g) (he : Fast e) :
    Fast (fun q => denseCounterLoc (f q) (g q) (e q)) :=
  nplus (nplus (nprod hf (bits_small.binary.comp hg)) (fast_const 2))
    (nprod (stepCountCost_fast (bits_small.binary.comp hf)) he)

theorem denseCounter_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => denseCounter (f q) (g q)) :=
  fun {_} hi {_} hj => sumWord_fast (nplus (denseCounterLoc_fast hf hg hi)
    (exactCost_fast (bits_small.binary.comp hf))) hj

theorem densePrior_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => densePrior (f q) (g q)) := by
  intro i hi j hj
  unfold densePrior
  simp only [ite_apply]
  exact A2TM.choose (p:=fun q => i q < g q) (nat_lt.comp (hi.pair hg))
    (fixedWord_fast (nprod hf (bits_small.binary.comp hg)) (fast_const 0) hj)
    (denseCounter_fast hf hg (nat_sub.comp (hi.pair hg)) hj)

theorem denseCounts_fast (hf : Fast f) (hg : Fast g) :
    TableRows (fun q => denseCounts (f q) (g q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro k hk
  apply tile_fast (stepCountCost_fast (bits_small.binary.comp hf)) hk
  intro a b ha hb
  exact stepCountRows_fast (denseCounterLoc_fast hf hg ha) (nprod hf (bits_small.binary.comp hg))
    (bits_small.binary.comp hf) (TMDiv.nat_mod.comp (ha.pair hg))
    (denseRowPorts_fast hf hg (TMDiv.nat_div.comp (ha.pair hg)))
    (densePrior_fast hf hg ha) hb

theorem denseCountMap_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    BinaryPrinted (fun q => denseCountMap (hn q) (hd q)) := by
  have hs := hf.comp TMPair.unpair.fst
  have ht := hg.comp TMPair.unpair.fst
  exact ⟨countFee_fast hf hg (bits_small.binary.comp hf),
    fun {_} hi => denseCounts_fast hs ht hi,
    fun {_} hi => interleave_fast (bits_small.binary.comp hs) (denseCounter_fast hs ht) hi⟩

theorem denseChangeMap_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    BinaryPrinted (fun q => denseChangeMap (hn q) (hd q) (hu q)) := by
  have hs := hf.comp TMPair.unpair.fst
  have ht := hg.comp TMPair.unpair.fst
  have hw := bits_small.binary.comp hs
  exact ⟨changeFee_fast hf hg (bits_small.binary.comp hf),
    fun {_} hi => changeProgram_fast hs ht hw hi,
    fun {_} hi => interleave_fast (bits_small.binary.comp ht)
      (fun {_} hj => changeResult_fast hs ht hw hj) hi⟩

theorem denseCountRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseCountRoom (f q) (g q)) := by
  have hw := bits_small.binary.comp hf
  exact nplus (nplus (nplus (nplus (nprod hf (bits_small.binary.comp hg))
    (countSize_fast hf hg hw)) (countFee_fast hf hg hw)) (changeFee_fast hf hg hw)) (fast_const 3)

theorem denseRowCodec_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseCountRoom (f q) (g q))
      (fun q => denseRowCodec (hn q) (hd q) (hu q)) :=
  codec_print (nprod hf (bits_small.binary.comp hg)) (countSize_fast hf hg (bits_small.binary.comp hf))
    (denseCountMap_print hf hg hn hd) (denseChangeMap_print hf hg hn hd hu)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Path
section

/-! # The standard tableau register in SchurCode position order -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

abbrev densePathRoom (n D : ℕ) := denseCountRoom n D + standardWidth n D

theorem densePathIn (n D : ℕ) : n*bits D ≤ densePathRoom n D :=
  (denseCountIn n D).trans (Nat.le_add_right ..)

theorem densePathMid (n D : ℕ) : countSize n D (bits n) ≤ densePathRoom n D :=
  (denseCountOut n D).trans (Nat.le_add_right ..)

theorem densePathOut (n D : ℕ) : pathSpan n ≤ densePathRoom n D :=
  (pathInput n D).trans (Nat.le_add_left ..)

def densePathCodec (hn : 2≤n) (hd : 2≤D) (hu : D≤n) : Circuit (densePathRoom n D) :=
  widen (Nat.le_add_right _ (standardWidth n D)) (denseRowCodec hn hd hu) ++
  widen (Nat.le_add_left _ (denseCountRoom n D)) (dagger (standardConvert hn (stdNonzero hd)))

theorem densePathCodec_run (hn : 2≤n) (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (densePathCodec hn hd hu) (ReachPad (densePathIn n D)
      (ket (SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val)))) =
    ReachPad (densePathOut n D) (ket (standardIn l)) := by
  have hs := widen_action (Nat.le_add_right _ (standardWidth n D)) _ _
    (densePathIn n D) (densePathMid n D) (denseRowCodec_run hn hd hu l)
  have ht := widen_action (Nat.le_add_left _ (denseCountRoom n D)) _ _
    (densePathMid n D) (densePathOut n D)
    (undo_action (standardConvert_run hn (stdNonzero hd) hu l.2.2 (Tableaux.schur_height l)))
  rw [densePathCodec,run_append,hs]
  exact ht

theorem densePathRoom_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => densePathRoom (f q) (g q)) :=
  nplus (denseCountRoom_fast hf hg) (standardWidth_fast hf hg)

theorem densePathCodec_print (hf : Fast f) (hg : Fast g)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => densePathRoom (f q) (g q))
      (fun q => densePathCodec (hn q) (hd q) (hu q)) :=
  TMAdjoint.uniform_append
    (widen_uniform (denseRowCodec_print hf hg hn hd hu) (densePathRoom_fast hf hg)
      (fun _ => Nat.le_add_right ..))
    (widen_uniform (TMAdjoint.uniform_dagger
      (standardConvert_print hf hg hn (fun q => stdNonzero (hd q)))) (densePathRoom_fast hf hg)
        (fun _ => Nat.le_add_left ..))

theorem densePath_bound (hn : 2≤n) (hd : 2≤D) (hu : D≤n) :
    (densePathCodec hn hd hu).length ≤ 2*standardBudget n D ∧
      densePathRoom n D ≤ 2*standardBudget n D := by
  rw [densePathCodec,List.length_append,widen_length,widen_length,dagger_cost,densePathRoom,two_mul]
  exact ⟨Nat.add_le_add (denseRowCodec_fee hn hd hu) (standardConvert_fee hn (stdNonzero hd)),
    Nat.add_le_add (denseCountRoom_le hn hd hu) (standardWidth_le hn (stdNonzero hd))⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Circuit
section

/-! # A clean final conversion of both BCH label registers -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

def denseOutWidth (n D : ℕ) := adjacentSize (levelsSize n D D) (compactCellsSize n D)
  (pathSpan n) (denseGridRoom n D) (densePathRoom n D)

def denseOutBody (hd : 2≤D) (hu : D≤n) : Circuit (denseOutWidth n D) :=
  adjacent (denseLevels_pos (hd.trans hu) hd) (compactCellsPos (hd.trans hu) hd)
    (standardPath (hd.trans hu)) (denseGridCodec (hd.trans hu) hd hu)
    (densePathCodec (hd.trans hu) hd hu)

/-- Final conversion on the small-alphabet domain, with the empty circuit elsewhere. -/
def denseOut (n D : ℕ) : Circuit (denseOutWidth n D) :=
  if h : 2≤D ∧ D≤n then denseOutBody h.1 h.2 else []

theorem denseOut_eq (hd : 2≤D) (hu : D≤n) : denseOut n D = denseOutBody hd hu := by
  rw [denseOut,dif_pos ⟨hd,hu⟩]

theorem denseOutIn (n D : ℕ) : denseSpan n D ≤ denseOutWidth n D :=
  adjacent_in (levelsSize n D D) (compactCellsSize n D) (pathSpan n)
    (denseGridRoom n D) (densePathIn n D)

theorem denseOutOut (n D : ℕ) : SchurCode.wires n D ≤ denseOutWidth n D :=
  adjacent_out (levelsSize n D D) (pathSpan n) (densePathRoom n D) (denseGridOut n D)

theorem denseOut_transport (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    basisTransport (denseOut n D) (denseOutIn n D) (denseOutOut n D)
      (denseLabel l) (SchurCode.output l) := by
  rw [denseOut_eq hd hu,compact_parts l]
  have hn := hd.trans hu
  exact adjacent_transport (x:=lowerLevels n D D (gtRows l.2.1))
    (y:=code (cellInput (tableau l)))
    (z:=SchurCode.pack (fun i => channelBand D (SchurCode.position l i).1.val))
    (w:=standardIn l) (denseLevels_pos hn hd) (compactCellsPos hn hd)
    (standardPath hn) (denseGridCodec hn hd hu) (densePathCodec hn hd hu)
    (denseGridIn n D) (denseGridOut n D) (densePathIn n D) (densePathOut n D)
    (denseGridCodec_run hn hd hu (tableau l)) (densePathCodec_run hn hd hu l)

theorem denseOut_run (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (denseOut n D) (basisPad (denseOutWidth n D) (denseLabel l)) =
      basisPad (denseOutWidth n D) (SchurCode.output l) := by
  rw [basisPad_eq (denseOutIn n D),basisPad_eq (denseOutOut n D)]
  exact denseOut_transport hd hu l

theorem denseOut_reverse (hd : 2≤D) (hu : D≤n) (l : SchurLabel n D) :
    run (dagger (denseOut n D)) (basisPad (denseOutWidth n D) (SchurCode.output l)) =
      basisPad (denseOutWidth n D) (denseLabel l) :=
  undo_action (denseOut_run hd hu l)

theorem denseOutWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseOutWidth (f q) (g q)) :=
  adjacentSize_fast (levelsSize_fast hf hg hg) (compactCellsSize_fast hf hg)
    (pathSpan_fast.comp hf) (denseGridRoom_fast hf hg) (densePathRoom_fast hf hg)

theorem denseOut_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseOutWidth (f q) (g q)) (fun q => denseOut (f q) (g q)) := by
  have hn (q : ℕ) : 2≤f q := (hd q).trans (hu q)
  have he : (fun q => denseOut (f q) (g q)) = (fun q => denseOutBody (hd q) (hu q)) :=
    funext fun q => denseOut_eq (hd q) (hu q)
  rw [he]
  exact adjacent_print (levelsSize_fast hf hg hg) (compactCellsSize_fast hf hg)
    (pathSpan_fast.comp hf) (denseGridRoom_fast hf hg) (densePathRoom_fast hf hg)
    (fun q => denseLevels_pos (hn q) (hd q)) (fun q => compactCellsPos (hn q) (hd q))
    (fun q => standardPath (hn q)) (denseGridCodec_print hf hg hn hd hu)
    (densePathCodec_print hf hg hn hd hu)

theorem denseOut_reverse_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseOutWidth (f q) (g q))
      (fun q => dagger (denseOut (f q) (g q))) :=
  TMAdjoint.uniform_dagger (denseOut_print hf hg hd hu)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Cost
section

/-! # Length and width of the final conversion -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Tableau raw actual symbols cellInput tableau Packed idx idx_val slot coord Layout)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {J : Tableau n D} {xs : List ℕ}

def denseOutCharge (n D : ℕ) :=
  400000*gridVolume n D + 8*levelsSize n D D + 20*standardBudget n D

theorem denseOut_resources (hd : 2≤D) (hu : D≤n) :
    (denseOut n D).length ≤ denseOutCharge n D ∧ denseOutWidth n D ≤ denseOutCharge n D := by
  have hn := hd.trans hu
  obtain ⟨ha,hb,_,_⟩ := grid_dimensions hn hd
  have hc := gridBody_bound hn hd
  rw [gridForwardCount,gridReverseCount,min_eq_right hu] at hc
  obtain ⟨hp,hw⟩ := densePath_bound hn hd hu
  have ht := (densePathOut n D).trans hw
  have hg := denseGridCodec_fee hn hd hu
  unfold denseOutCharge
  constructor
  · rw [denseOut_eq hd hu]
    exact (adjacent_fee (denseLevels_pos hn hd) (compactCellsPos hn hd) (standardPath hn)
      (denseGridCodec hn hd hu) (densePathCodec hn hd hu)).trans (by omega)
  · unfold denseOutWidth adjacentSize swapWidth denseGridRoom
    omega

def denseOutScale (n D : ℕ) := n*(D+3)^4*(bits n+1)^5

theorem denseGridVolume_le (_hd : 2≤D) (hu : D≤n) :
    gridVolume n D ≤ 2*denseOutScale n D := by
  have ha : D*D ≤ n*(D+3)^4 :=
    (Nat.mul_le_mul hu (show D ≤ (D+3)^4 from
      (Nat.le_add_right D 3).trans (Nat.le_self_pow (by decide) _)))
  have hb : n*SmallValid.bits D ≤ n*(D+3)^4*(bits n+1) :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity))
      ((denseSymbol_width hu).trans (Nat.le_succ _))
  have hc : D*D+n*SmallValid.bits D ≤ 2*(n*(D+3)^4*(bits n+1)) := by
    rw [two_mul]
    exact Nat.add_le_add (ha.trans (Nat.le_mul_of_pos_right _ (by omega))) hb
  rw [gridVolume,min_eq_right hu]
  have he : LabelConversion.digits n ≤ bits n+1 := Nat.le_succ _
  exact (Nat.mul_le_mul hc (Nat.pow_le_pow_left he 4)).trans_eq (by unfold denseOutScale; ring)

theorem denseLevels_le (_hd : 2≤D) (hu : D≤n) :
    levelsSize n D D ≤ 24*denseOutScale n D := by
  have h₁ := denseBits_mono hu
  have h₂ : bandBits n D ≤ 24*(bits n+1) := by unfold bandBits channelDigits;omega
  have h₃ : D+3 ≤ (D+3)^4 := Nat.le_self_pow (by decide) _
  have h₄ : bits n+1 ≤ (bits n+1)^5 := Nat.le_self_pow (by decide) _
  rw [levelsSize,bandSize,← Nat.mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul hu h₃) (h₂.trans (Nat.mul_le_mul_left _ h₄))).trans_eq
    (by unfold denseOutScale;ring)

theorem denseStandard_le (n D : ℕ) : standardBudget n D ≤ 1100*denseOutScale n D := by
  have h₁ : D ≤ (D+3)^4 := (Nat.le_add_right D 3).trans (Nat.le_self_pow (by decide) _)
  have h₂ : bits n+1 ≤ (bits n+1)^5 := Nat.le_self_pow (by decide) _
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left (1100*n) h₁) h₂).trans_eq
    (by unfold denseOutScale;ring)

theorem denseOut_bound (hd : 2≤D) (hu : D≤n) :
    (denseOut n D).length ≤ 1000000*n*(D+3)^4*(bits n+1)^5 ∧
      denseOutWidth n D ≤ 1000000*n*(D+3)^4*(bits n+1)^5 := by
  obtain ⟨hl,hw⟩ := denseOut_resources hd hu
  suffices h : denseOutCharge n D ≤ 1000000*n*(D+3)^4*(bits n+1)^5 from
    ⟨hl.trans h,hw.trans h⟩
  have hg := denseGridVolume_le hd hu
  have hx := denseLevels_le hd hu
  have hs := denseStandard_le n D
  unfold denseOutCharge
  rw [show 1000000*n*(D+3)^4*(bits n+1)^5 = 1000000*denseOutScale n D from
    by unfold denseOutScale;ring]
  omega

theorem denseOut_reverse_bound (hd : 2≤D) (hu : D≤n) :
    (dagger (denseOut n D)).length ≤ 1000000*n*(D+3)^4*(bits n+1)^5 := by
  rw [dagger_cost]
  exact (denseOut_bound hd hu).1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Stream
section

/-! # The letter stream, initialized with empty GT bands -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

def streamWord (n D : ℕ) (X : ℕ → ℕ → ℕ) (z : Fin n → ℕ) : Bits (denseSpan n D) :=
  join (lowerLevels n D D X) (SchurCode.pack (fun i => channelBand D (z i)))

theorem streamWord_label (l : SchurLabel n D) :
    streamWord n D (gtRows l.2.1) (fun i => (SchurCode.position l i).1.val) = denseLabel l := rfl

theorem streamZeroBands (n D : ℕ) : lowerLevels n D D 0 = zeros (levelsSize n D D) := by
  funext j
  obtain ⟨⟨k,t⟩,rfl⟩ := (finProdFinEquiv : Fin D × Fin (bandSize n D) ≃ Fin (levelsSize n D D)).surjective j
  obtain ⟨⟨r,b⟩,rfl⟩ := (finProdFinEquiv : Fin (D+3) × Fin (bandBits n D) ≃ Fin (bandSize n D)).surjective t
  change SchurCode.pack (fun _ : Fin D => SchurCode.pack (fun _ : Fin (D+3) =>
    code (BitVec.ofNat (bandBits n D) 0))) _ = false
  erw [SchurCode.pack_bit,SchurCode.pack_bit]
  change (BitVec.ofNat (bandBits n D) 0).getLsbD b.val = false
  rw [BitVec.getLsbD_ofNat,Bool.and_eq_false_iff]
  exact Or.inr (Nat.zero_testBit _)

def streamInitialPorts (n D : ℕ) :=
  joinAt (levelsSize n D D) (fun _ => digitLength n D)
    (interleave (bits D) (highBank (digitLength n D) (SmallValid.bits D)
      (wordAt 0 (SmallValid.bits D))))

def streamOriginalPorts (n D : ℕ) :=
  interleave (SmallValid.bits D) (wordAt (0+levelsSize n D D) (bits D))

theorem streamInitial_safe (n D : ℕ) :
    Accepts (digitLength n D+2) (denseSpan n D) (streamInitialPorts n D) := by
  have hp : digitLength n D < digitLength n D+2 := by omega
  exact join_safe (fun _ _ => hp) (interleave_safe (highBank_safe hp
    (lift_bank (bareWords_ready n D) (Nat.le_add_right ..)) _))

theorem streamOriginal_safe (n D : ℕ) :
    Accepts (denseSpan n D+2) (digitLength n D) (streamOriginalPorts n D) :=
  interleave_safe (shrink_bank (lift_bank (wordAt_before (0+levelsSize n D D) n (bits D))
    (by unfold denseSpan;omega)) (denseSymbol_width le_rfl))

theorem streamInitial_run (x : Tableaux.Word n D) :
    (tapRule (streamInitial_safe n D)).Maps (code (digitInput x))
      (streamWord n D 0 (fun i => (x i).val)) := by
  intro v hv hs
  have hz := firstPair_run hs
  rw [streamWord,streamZeroBands]
  refine Reads.joined (X:=fun _ => digitLength n D) (Y:=interleave (bits D)
    (highBank (digitLength n D) (SmallValid.bits D) (wordAt 0 (SmallValid.bits D))))
    (fun _ => hz.1) ?_
  refine reads_packed (x:=Packed.mk (fun i => BitVec.ofNat (bits D) (x i).val))
    (Z:=highBank (digitLength n D) (SmallValid.bits D) (wordAt 0 (SmallValid.bits D))) ?_
  intro i
  exact (denseVec_read (w:=bits D) (x i).val).mpr
    (zeroPad_read hz (digitLetters_read hv i)
      ((x i).isLt.trans_le (Nat.le_pow_clog (by decide) _)) _)

theorem streamOriginal_run (x : Tableaux.Word n D) :
    (tapRule (streamOriginal_safe n D)).Maps (streamWord n D 0 (fun i => (x i).val))
      (code (digitInput x)) := by
  intro v hv _
  have hc := (at_join.mp hv).2
  refine digitLetters_write (X:=wordAt (0+levelsSize n D D) (bits D)) ?_
  intro i
  have hh := packed_at (P:=Packed.mk (fun j => BitVec.ofNat (bits D) (x j).val)) hc i
  exact fun j hj => (denseVec_read (w:=bits D) (x i).val).mp hh j
    (hj.trans_le (denseSymbol_width le_rfl))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO In
section

/-! # Reversible initialization of the small-alphabet BCH state -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

def denseInWidth (n D : ℕ) := SchurCode.wires n D + denseSpan n D + 3

theorem denseInIn (n D : ℕ) : SchurCode.wires n D ≤ denseInWidth n D := by
  unfold denseInWidth
  omega

theorem denseInOut (n D : ℕ) : denseSpan n D ≤ denseInWidth n D := by
  unfold denseInWidth
  omega

theorem streamWord_fits (n D : ℕ) : digitLength n D+denseSpan n D+2 < denseInWidth n D := by
  have h : digitLength n D ≤ SchurCode.wires n D := SchurCode.word_fits n D
  unfold denseInWidth
  omega

theorem streamInput_pos (hn : 2≤n) (hd : 2≤D) : 0<digitLength n D :=
  Nat.mul_pos (stdNonzero hn) (Nat.clog_pos (by decide) hd)

theorem streamWord_pos (hn : 2≤n) (hd : 2≤D) : 0<denseSpan n D :=
  Nat.add_pos_right _ (denseRows_pos hn hd)

def denseInBody (hn : 2≤n) (hd : 2≤D) : Circuit (denseInWidth n D) :=
  wireBridge (tapRule (streamInitial_safe n D)) (tapRule (streamOriginal_safe n D))
    (streamInput_pos hn hd) (streamWord_pos hn hd) (streamWord_fits n D)

def denseIn (n D : ℕ) : Circuit (denseInWidth n D) :=
  if h : 2≤D ∧ D≤n then denseInBody (h.1.trans h.2) h.1 else []

theorem denseIn_eq (hd : 2≤D) (hu : D≤n) : denseIn n D = denseInBody (hd.trans hu) hd := by
  rw [denseIn,dif_pos ⟨hd,hu⟩]

theorem denseIn_run (hd : 2≤D) (hu : D≤n) (x : Tableaux.Word n D) :
    run (denseIn n D) (basisPad (denseInWidth n D) (SchurCode.input x)) =
      basisPad (denseInWidth n D) (streamWord n D 0 (fun i => (x i).val)) := by
  rw [denseIn_eq hd hu,basisPad_eq (denseInIn n D),basisPad_eq (denseInOut n D),← digitPad,
    ReachPad_comp]
  exact wireBridge_run (streamInput_pos (hd.trans hu) hd) (streamWord_pos (hd.trans hu) hd)
    (streamWord_fits n D) _ _ (streamInitial_run x) (streamOriginal_run x)

theorem denseIn_reverse (hd : 2≤D) (hu : D≤n) (x : Tableaux.Word n D) :
    run (dagger (denseIn n D)) (basisPad (denseInWidth n D)
      (streamWord n D 0 (fun i => (x i).val))) =
      basisPad (denseInWidth n D) (SchurCode.input x) :=
  undo_action (denseIn_run hd hu x)

theorem denseSpan_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseSpan (f q) (g q)) :=
  nplus (levelsSize_fast hf hg hg) (nprod hf (bits_small.binary.comp hg))

theorem denseInWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => denseInWidth (f q) (g q)) :=
  nplus (nplus (nplus (compactCellsSize_fast hf hg) (pathSpan_fast.comp hf))
    (denseSpan_fast hf hg)) (fast_const 3)

theorem streamInitial_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => streamInitialPorts (f q) (g q)) := by
  have hs := digitLength_fast hf hg
  have ht := index_fast.comp hg
  exact fun {_} hi => joinAt_fast (levelsSize_fast hf hg hg) (fun {_} _ => hs)
    (interleave_fast (bits_small.binary.comp hg) (highBank_fast hs ht
      (fun {_} hi => wordAt_fast (fast_const 0) ht hi))) hi

theorem streamOriginal_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => streamOriginalPorts (f q) (g q)) :=
  fun {_} hi => interleave_fast (index_fast.comp hg) (fun {_} hj =>
    wordAt_fast (nplus (fast_const 0) (levelsSize_fast hf hg hg)) (bits_small.binary.comp hg) hj) hi

theorem denseIn_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseInWidth (f q) (g q)) (fun q => denseIn (f q) (g q)) := by
  have hn (q : ℕ) : 2≤f q := (hd q).trans (hu q)
  have he : (fun q => denseIn (f q) (g q)) = (fun q => denseInBody (hn q) (hd q)) :=
    funext fun q => denseIn_eq (hd q) (hu q)
  rw [he]
  have hs := hf.comp TMPair.unpair.fst
  have ht := hg.comp TMPair.unpair.fst
  exact wireBridge_print (r:=fun q => tapRule (streamInitial_safe (f q) (g q)))
    (s:=fun q => tapRule (streamOriginal_safe (f q) (g q))) (digitLength_fast hf hg)
    (denseSpan_fast hf hg) (fast_const 2) (denseInWidth_fast hf hg)
    (tapRule_print _ (streamInitial_fast hs ht)) (tapRule_print _ (streamOriginal_fast hs ht))
    (fun q => streamInput_pos (hn q) (hd q)) (fun q => streamWord_pos (hn q) (hd q))
    (fun _ => streamWord_fits _ _)

theorem denseIn_reverse_print (hf : Fast f) (hg : Fast g)
    (hd : ∀ q, 2≤g q) (hu : ∀ q, g q≤f q) :
    Uniform parameters (fun q => denseInWidth (f q) (g q))
      (fun q => dagger (denseIn (f q) (g q))) :=
  TMAdjoint.uniform_dagger (denseIn_print hf hg hd hu)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO In Cost
section

/-! # Bounds for initializing the input stream -/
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
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

theorem denseIn_budget (hd : 2≤D) (hu : D≤n) :
    1 ≤ denseOutScale n D ∧ SchurCode.wires n D ≤ 5*denseOutScale n D ∧
      denseSpan n D ≤ 25*denseOutScale n D := by
  have hn := stdNonzero (hd.trans hu)
  have hm : n*(bits n+1) ≤ denseOutScale n D :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_self_pow (by decide) _)
  have ha := (Nat.le_mul_of_pos_right n (by omega : 0<bits n+1)).trans hm
  have hb : n*bits D ≤ denseOutScale n D :=
    (Nat.mul_le_mul_left _ ((denseBits_mono hu).trans (Nat.le_succ _))).trans hm
  have hc : SmallValid.bits n ≤ bits n := denseSymbol_width le_rfl
  have he := denseSymbol_width hu
  refine ⟨hn.trans_le ha,?_,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_left 5 hm)
    change n*(SmallValid.bits n + SmallValid.bits n + SmallValid.bits D) +
      n*(SmallValid.bits n + SmallValid.bits n) ≤ _
    rw [← Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm 5 n,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · have hx := denseLevels_le hd hu
    unfold denseSpan
    omega

theorem denseIn_bound (hd : 2≤D) (hu : D≤n) :
    (denseIn n D).length ≤ 110*n*(D+3)^4*(bits n+1)^5 ∧
      denseInWidth n D ≤ 110*n*(D+3)^4*(bits n+1)^5 := by
  obtain ⟨ha,hb,hc⟩ := denseIn_budget hd hu
  have ht : digitLength n D ≤ SchurCode.wires n D := SchurCode.word_fits n D
  have hs := (wireBridge_fee (tapRule (streamInitial_safe n D)) (tapRule (streamOriginal_safe n D))
    (streamInput_pos (hd.trans hu) hd) (streamWord_pos (hd.trans hu) hd) (streamWord_fits n D)).2
  rw [denseIn_eq hd hu,show 110*n*(D+3)^4*(bits n+1)^5 = 110*denseOutScale n D from
    by unfold denseOutScale;ring]
  constructor
  · exact hs.trans (by omega)
  · unfold denseInWidth
    omega

theorem denseIn_reverse_bound (hd : 2≤D) (hu : D≤n) :
    (dagger (denseIn n D)).length ≤ 110*n*(D+3)^4*(bits n+1)^5 := by
  rw [dagger_cost]
  exact (denseIn_bound hd hu).1

end FourierSchur.SmallUniform

end
end
