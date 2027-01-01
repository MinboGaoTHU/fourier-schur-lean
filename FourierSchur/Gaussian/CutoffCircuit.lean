import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Uniformity.AssemblyTM
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.RowOperations.RowRecursionPathRead

-- Discrete Gaussian Print Cut
section

/-! Fixed-width signed threshold comparison. Both the offset constant and
the sign-replicating shift are obtained by selecting existing wires. The
only NAND operations are one ripple addition and one signed comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.DiscreteGaussianPrint
open A2TM EffectiveLibraryBits SmallUniform
open EffectiveLibraryBinary (nat_sub)
open ElementaryFixed (W val)
open DiscreteGaussianArithmetic (offset cut compare_iff compareFee)

def cutCount (d : ℕ) := sumFee (2*d+4) + sltFee (2*d+4)

def cutFlag (n d : ℕ) := sltAddr (n+sumFee (2*d+4)) (2*d+4)

def cutRows (n z d p : ℕ) (Y H : ℕ → ℕ) :=
  concatAt (sumFee (2*d+4))
    (sumRows n (zeroHigh z (p+1) Y) (shifted z p (fun _ => z+1)))
    (sltRows (n+sumFee (2*d+4)) (2*d+4) (sumWord n)
      (beyond (d-p) (signHigh (2*d+4) H)))

section
variable {n z d p w : ℕ} {Y H : ℕ → ℕ} {v : ℕ → Bool}
variable {y : BitVec (p+1)} {h : W d}

theorem cut_before (n d : ℕ) : cutFlag n d < n+cutCount d := by
  rw [cutCount,← Nat.add_assoc]
  exact slt_before _ _

theorem cut_safe (hz : z+2 ≤ n) (hd : p ≤ d) (hy : Accepts n (p+1) Y)
    (hh : Accepts n (2*d+4) H) : Live n (cutCount d) (cutRows n z d p Y H) := by
  have hw : 0 < 2*d+4 := (Nat.succ_pos p).trans_le (by omega)
  have h₁ : Accepts n (2*d+4) (shifted z p (fun _ => z+1)) :=
    shifted_safe (by omega) (fun _ _ => by omega) p
  have h₂ : Accepts n (2*d+4) (beyond (d-p) (signHigh (2*d+4) H)) :=
    beyond_safe (signHigh_safe hw hh (d-p+(2*d+4))) le_rfl
  exact concat_safe (sum_safe (zeroHigh_safe (by omega) hy _) h₁)
    (slt_safe hw (sum_before _ _) (h₂.weaken (Nat.le_add_right _ _)))

theorem negative_power (w p : ℕ) :
    (BitVec.allOnes w <<< p) = BitVec.ofInt w (-(2:ℤ)^p) := by
  rw [← BitVec.neg_one_eq_allOnes,BitVec.shiftLeft_neg,BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.one_mul, BitVec.ofInt_neg]
  have he : (((2:ℕ)^p : ℕ):ℤ) = (2:ℤ)^p := by simp
  rw [← he,BitVec.ofInt_natCast]
  apply congrArg Neg.neg
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow,BitVec.toNat_ofNat]

theorem negative_stores (hz : FixedPair v z) (w p : ℕ) :
    Stores v (shifted z p (fun _ => z+1)) (BitVec.ofInt w (-(2:ℤ)^p)) := by
  rw [← negative_power]
  apply shifted_stores hz
  intro i hi
  rw [BitVec.getLsbD_allOnes,decide_eq_true hi]
  exact hz.2

theorem arithmetic_stores {x : BitVec w} (hh : Stores v H x) (s : ℕ) :
    Stores v (beyond s (signHigh w H)) (x.sshiftRight s) := by
  intro i hi
  rw [beyond,signHigh,BitVec.getLsbD_sshiftRight,decide_eq_false (Nat.not_le.mpr hi),
    Bool.not_false,Bool.true_and,BitVec.msb_eq_getLsbD_last]
  split <;> apply hh <;> omega

theorem cut_run (hz : FixedPair v z) (hd : p ≤ d) (hy : Stores v Y y)
    (hh : Stores v H h) (hr : Runs n (cutCount d) (cutRows n z d p Y H) v) :
    v (cutFlag n d) = decide (y.toNat < cut p (val h)) := by
  obtain ⟨ha,hb⟩ := concat_run hr
  have ho : Stores v (sumWord n) (offset d y) :=
    sum_run (zeroHigh_stores hz hy _) (negative_stores hz _ _) ha
  rw [cutFlag,slt_run (by omega) ho (arithmetic_stores hh (d-p)) hb]
  exact decide_eq_decide.mpr (compare_iff hd y h).symm

theorem cut_bound (d : ℕ) : cutCount d ≤ compareFee d := by
  unfold cutCount sumFee sltFee compareFee
  ring_nf
  omega

end

section
variable {n z d p : ℕ → ℕ} {Y H : ℕ → ℕ → ℕ}

theorem cutWidth_fast (hd : Small d) : Fast (fun q => 2*d q+4) :=
  nplus (nprod (fast_const 2) hd.binary) (fast_const 4)

theorem cutCount_fast (hd : Small d) : Fast (fun q => cutCount (d q)) :=
  nplus (sumFee_fast (cutWidth_fast hd)) (sltFee_fast (cutWidth_fast hd))

theorem cutFlag_fast (hn : Fast n) (hd : Small d) :
    Fast (fun q => cutFlag (n q) (d q)) :=
  sltAddr_fast (nplus hn (sumFee_fast (cutWidth_fast hd))) (cutWidth_fast hd)

theorem cutRows_fast (hn : Fast n) (hz : Fast z) (hd : Small d) (hp : Small p)
    (hy : TableBits Y) (hh : TableBits H) :
    TableRows (fun q => cutRows (n q) (z q) (d q) (p q) (Y q) (H q)) := by
  have hw := cutWidth_fast hd
  have ha := sumFee_fast hw
  have hc : TableBits (fun q : ℕ => fun _ : ℕ => z q+1) :=
    fun {_} _ => nplus hz (fast_const 1)
  intro i hi
  exact concat_fast ha
    (sumRows_fast hn (zeroHigh_fast hz (nplus hp.binary (fast_const 1)) hy)
      (shifted_fast (S:=fun q _ => z q+1) hz hp.binary hc))
    (sltRows_fast (nplus hn ha) hw (sumWord_fast hn)
      (beyond_fast (nat_sub.comp (hd.binary.pair hp.binary)) (signHigh_fast hw hh))) hi

end
end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Candidate
section

/-! # Compute rejection of a proposed dyadic square-root digit using widened products -/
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

open ElementaryRatio (wide candidate cmpCost root divWidth)
open ElementarySearch (trial update loop search charge)
variable {A : ℕ → ℕ} {x y : BitVec w} {r : BitVec d}
variable {U : ℕ → ℕ → ℕ} {j h : ℕ → ℕ}

theorem candidate_less (x y : BitVec w) (r : BitVec d) :
    decide ((x.signExtend (wide w d)).toInt <
      (r.setWidth (wide w d)*r.setWidth (wide w d)*y.signExtend (wide w d)).toInt) =
        !candidate w d ((x,y),r) := by
  let u := wide w d
  have hu : 0 < u := by unfold u wide;omega
  have he : r.setWidth u = BitVec.ofInt u r.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.ofInt_natCast,BitVec.toNat_ofNat]
  have h₁ : (r.toNat:ℤ) ≤ 2^d := by exact_mod_cast r.isLt.le
  have h₂ : |(r.toNat:ℤ)^2 * y.toInt| < 2^(u-1) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) (ElementaryBits.abs_word _)
      (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [← pow_mul,← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold u wide;omega)
  rw [he,BitVec.toInt_signExtend_of_le (by unfold wide;omega),BitVec.signExtend,← BitVec.ofInt_mul,
    ← BitVec.ofInt_mul,← sq,ElementaryBits.exact_cast hu h₂]
  apply Bool.eq_iff_iff.mpr
  simp [candidate]

def rejectFee (w d : ℕ) := mulFee (wide w d)+(mulFee (wide w d)+sltFee (wide w d))
def rejectAddr (n w d : ℕ) := sltAddr (n+mulFee (wide w d)+mulFee (wide w d)) (wide w d)
def rejectRows (n z w d : ℕ) (X Y A : ℕ → ℕ) :=
  let u := wide w d
  let i := zeroHigh z d A
  let b := n+mulFee u
  concatAt (mulFee u) (mulRows n z u i i)
    (concatAt (mulFee u) (mulRows b z u (mulWord n u) (signHigh w Y))
      (sltRows (b+mulFee u) u (signHigh w X) (mulWord b u)))

theorem reject_before (n w d : ℕ) : rejectAddr n w d < n+rejectFee w d := by
  rw [rejectFee,← Nat.add_assoc,← Nat.add_assoc]
  exact slt_before _ _

theorem reject_safe (hw : 0 < w) (hz : z < n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ha : Accepts n d A) : Live n (rejectFee w d) (rejectRows n z w d X Y A) := by
  have hi := zeroHigh_safe hz ha (wide w d)
  apply concat_safe (mul_safe hz hi hi)
  apply concat_safe (mul_safe (hz.trans_le (Nat.le_add_right _ _)) (mul_before _ _)
    ((signHigh_safe hw hy _).weaken (Nat.le_add_right _ _)))
  exact slt_safe (by unfold wide;omega)
    ((signHigh_safe hw hx _).weaken ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (mul_before _ _)

theorem reject_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (ha : Stores v A r) (h : Runs n (rejectFee w d) (rejectRows n z w d X Y A) v) :
    v (rejectAddr n w d) = !candidate w d ((x,y),r) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  have hi := zeroHigh_stores hz ha (wide w d)
  have hh := mul_run hz (mul_run hz hi hi hf) (signHigh_stores hw hy _) hu
  rw [← candidate_less]
  exact slt_run (by unfold wide;omega) (signHigh_stores hw hx _) hh ht

theorem reject_bound (w d : ℕ) : rejectFee w d ≤ 2*cmpCost w d := by
  have ht := mulFee_bound (wide w d)
  unfold rejectFee sltFee cmpCost
  dsimp only
  omega

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Sweep
section

/-! Site-by-site interpolation on the paper's row-major letter code.
Both masks are binary integers. The same scratch region is restored and
reused after each site. No alphabet enumeration occurs in the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open NandCompiler (ket join zeros right join_right)
open QuerySegments (sample)
open Transport (cis)

abbrev inputs (t m d : ℕ) := t + m*Nat.clog 2 d
def address (t d i j : ℕ) := t + (j + Nat.clog 2 d * i)
abbrev bank (t m d k : ℕ) := room (inputs t m d) d k

section
variable {t m d : ℕ}

def packed (u : Bits t) (x : Fin m → Fin d) : Bits (inputs t m d) :=
  join u (SchurCode.pack fun i => SchurCode.binary (x i))

theorem address_safe (t d : ℕ) (i : Fin m) :
    Accepts (inputs t m d) (Nat.clog 2 d) (address t d i.val) :=
  fun j hj => (right t (m*Nat.clog 2 d)
    (finProdFinEquiv (i,⟨j,hj⟩))).isLt

theorem packed_holds (u : Bits t) (x : Fin m → Fin d) (i : Fin m) :
    Holds (address_safe t d i) (packed u x) (x i) := by
  intro j hj
  exact (join_right u (SchurCode.pack fun i => SchurCode.binary (x i))
    (finProdFinEquiv (i,⟨j,hj⟩))).trans (SchurCode.pack_bit
    (fun i => SchurCode.binary (x i)) i ⟨j,hj⟩)

def slot (hm : 0 < m) (i : ℕ) : Fin m := ⟨i%m,Nat.mod_lt i hm⟩

theorem slot_eq (hm : 0 < m) (i : Fin m) : slot hm i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

def entry (hm : 0 < m) (t d k A B : ℕ) (p : Fin 3) (i : ℕ) : Circuit (bank t m d k) :=
  phase (address_safe t d (slot hm i)) k (A.testBit i) p (B.testBit i)

def sweep (hm : 0 < m) (t d k A B : ℕ) (p : Fin 3) : Circuit (bank t m d k) :=
  (List.range m).flatMap (entry hm t d k A B p)

def factor (k A B : ℕ) (p : Fin 3) (x : Fin m → Fin d) (i : Fin m) : ℂ :=
  if answer k (A.testBit i.val) (x i) then
    cis (if B.testBit i.val then -sample p else sample p) else 1

theorem entry_run (hm : 0 < m) (k A B : ℕ) (p : Fin 3) (u : Bits t) (x : Fin m → Fin d)
    (i : Fin m) :
    run (entry hm t d k A B p i.val) (ket (join (packed u x) (zeros (scratch d k)))) =
      factor k A B p x i • ket (join (packed u x) (zeros (scratch d k))) := by
  have he := packed_holds u x (slot hm i.val)
  rw [congrArg x (slot_eq hm i)] at he
  exact phase_run he k (A.testBit i.val) p (B.testBit i.val)

theorem product_run {N : ℕ} (U : ℕ → Circuit N) (v : Space N) (f : Fin m → ℂ)
    (h : ∀ i : Fin m, run (U i.val) v = f i • v) :
    run ((List.range m).flatMap U) v = (∏ i, f i) • v := by
  let g (i : ℕ) := if hi : i<m then f ⟨i,hi⟩ else 1
  have a (s : ℕ) (hs : s ≤ m) :
      run ((List.range s).flatMap U) v = (∏ i ∈ Finset.range s, g i) • v := by
    induction s with
    | zero => rw [Finset.prod_range_zero,one_smul]; rfl
    | succ s ih =>
      have e : g s = f ⟨s,hs⟩ := dif_pos hs
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,ih (by omega),
        map_smul,h ⟨s,hs⟩,smul_smul,Finset.prod_range_succ,e]
  rw [a _ le_rfl,← Fin.prod_univ_eq_prod_range]
  exact congrArg (· • v) (Finset.prod_congr rfl fun i _ => dif_pos i.isLt)

theorem sweep_run (hm : 0 < m) (k A B : ℕ) (p : Fin 3) (u : Bits t) (x : Fin m → Fin d) :
    run (sweep hm t d k A B p) (ket (join (packed u x) (zeros (scratch d k)))) =
      (∏ i, factor k A B p x i) • ket (join (packed u x) (zeros (scratch d k))) :=
  product_run _ _ _ (entry_run hm k A B p u x)

theorem sweep_length (hm : 0 < m) (t d k A B : ℕ) (p : Fin 3) :
    m*(4*count d k+3) ≤ (sweep hm t d k A B p).length ∧
      (sweep hm t d k A B p).length ≤ m*(24*count d k+3) := by
  let U := entry hm t d k A B p
  have h (s : ℕ) :
      s*(4*count d k+3) ≤ ((List.range s).flatMap U).length ∧
        ((List.range s).flatMap U).length ≤ s*(24*count d k+3) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have e := phase_length (address_safe t d (slot hm s)) k (A.testBit s) p (B.testBit s)
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
        Nat.succ_mul s (4*count d k+3),Nat.succ_mul s (24*count d k+3)]
      exact ⟨Nat.add_le_add ih.1 e.1,Nat.add_le_add ih.2 e.2⟩
  exact h m

theorem sweep_cost (hm : 0 < m) (t : ℕ) {d k : ℕ} (hk : k ≤ Nat.clog 2 d)
    (A B : ℕ) (p : Fin 3) :
    (sweep hm t d k A B p).length + scratch d k ≤ m*(384*InteractionLayerWire.phaseRate d+3) := by
  have he := count_rate hk
  have hg : 0 < InteractionLayerWire.phaseRate d := by unfold InteractionLayerWire.phaseRate; positivity
  have hb : 24*count d k+3 + scratch d k ≤ 384*InteractionLayerWire.phaseRate d+3 := by
    unfold scratch memory
    omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left m hb)
  rw [Nat.mul_add]
  exact Nat.add_le_add (sweep_length hm t d k A B p).2 (Nat.le_mul_of_pos_left _ hm)

end

section
variable {t m d k A B i : ℕ → ℕ} {p : ℕ → Fin 3}

theorem inputs_fast (ht : Fast t) (hm : Fast m) (hd : Fast d) :
    Fast (fun q => inputs (t q) (m q) (d q)) :=
  nplus ht (nprod hm (InteractionLayerWindow.clog_fast.comp hd))

theorem address_fast (ht : Fast t) (hd : Fast d) (hi : Fast i) :
    TableBits (fun q => address (t q) (d q) (i q)) :=
  fun {_} hj => nplus ht (nplus hj (nprod (InteractionLayerWindow.clog_fast.comp hd) hi))

theorem bank_fast (ht : Fast t) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => bank (t q) (m q) (d q) (k q)) :=
  room_fast (inputs_fast ht hm hd) hd hk

theorem entry_print (hm : ∀ q, 0 < m q) (ht : Fast t) (hM : Fast m) (hd : Fast d)
    (hk : Fast k) (hA : Fast A) (hB : Fast B) (hp : Fast (fun q => (p q).val)) (hi : Fast i) :
    Uniform parameters (fun q => bank (t q) (m q) (d q) (k q))
      (fun q => entry (hm q) (t q) (d q) (k q) (A q) (B q) (p q) (i q)) := by
  have hj := TMDiv.nat_mod.comp (hi.pair hM)
  exact phase_print (X:=fun q => address (t q) (d q) (i q % m q))
    (inputs_fast ht hM hd) hd hk (bit_fast.comp (hA.pair hi))
    (address_fast (ht.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
      (hj.comp TMPair.unpair.fst))
    (fun q => address_safe (t q) (d q) (slot (hm q) (i q))) hp (bit_fast.comp (hB.pair hi))

theorem sweep_print (hm : ∀ q, 0 < m q) (ht : Fast t) (hM : Fast m) (hd : Fast d)
    (hk : Fast k) (hA : Fast A) (hB : Fast B) (hp : Fast (fun q => (p q).val)) :
    Uniform parameters (fun q => bank (t q) (m q) (d q) (k q))
      (fun q => sweep (hm q) (t q) (d q) (k q) (A q) (B q) (p q)) := by
  refine uniform_range (fun q => entry (hm q) (t q) (d q) (k q) (A q) (B q) (p q))
    (bank_fast ht hM hd hk) hM ?_ ?_
  · intro q
    exact (Nat.le_mul_of_pos_right (m q) (by omega : 0 < 4*count (d q) (k q)+3)).trans
      (sweep_length (hm q) (t q) (d q) (k q) (A q) (B q) (p q)).1
  · have h := TMPair.unpair.fst
    exact entry_print (p:=fun z => p z.unpair.1) (fun z => hm z.unpair.1)
      (ht.comp h) (hM.comp h) (hd.comp h) (hk.comp h) (hA.comp h) (hB.comp h)
      (hp.comp h) TMPair.unpair.snd

end
end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Route
section

/-! Fused encoding and stable routing. The only quantum input to this
gate family is the packed alphabet register. Its output consists of the
sorted records with their original indices. All temporary rows are
uncomputed by the same circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits Model Model.Generation
open BitCircuit (code)
open SmallEraseTM (parameters)
open NandCompiler (Frame ket join join_left join_right left right zeros)
open QueryKey (keyBits)
open QueryCapacityPack (Seq)

def routeBase (m d k : ℕ) := inputSize m d + encodeCount m d k
def routeCount (m d k : ℕ) := encodeCount m d k + scanCount m (keyBits m d)
def routeSpan (m d : ℕ) := visible m (keyBits m d) 1
def routeSpace (m d k : ℕ) := flatWidth (inputSize m d) (routeSpan m d) (routeCount m d k)
def routeInput (m d k b : ℕ) := encodeBank (inputSize m d) m d k (siteBool b)
def routeRows (m d k a u b : ℕ) :=
  concatAt (encodeCount m d k) (keyRows m d k a u)
    (scanRows (routeBase m d k) m (keyBits m d) (routeInput m d k b))
def routeBank (m d k b : ℕ) :=
  scanBank (routeBase m d k) m (keyBits m d) (routeInput m d k b)
def routeOutputs (m d k b : ℕ) :=
  outputPort m (scanWidth m (keyBits m d)) (inputSize m d) (routeBank m d k b)
def routeTarget (m d k : ℕ) := flatOut (inputSize m d) (routeSpan m d) (routeCount m d k)

theorem route_safe (m d k a u b : ℕ) :
    Live (inputSize m d) (routeCount m d k) (routeRows m d k a u b) :=
  concat_safe (keyRows_safe _ _ _ _ _) (scan_safe (encode_before _ _ _ _ _))

theorem route_before (m d k b : ℕ) :
    Results (inputSize m d) (routeSpan m d) (routeCount m d k) (routeOutputs m d k b) := by
  apply outputPort_safe
  · rw [routeCount, ← Nat.add_assoc]
    exact scan_before (encode_before _ _ _ _ _)
  · unfold routeCount encodeCount
    omega

def routeCircuit (m d k a u b : ℕ) : Circuit (routeSpace m d k) :=
  emitFlat (route_safe m d k a u b) (route_before m d k b)

theorem route_length (m d k a u b : ℕ) :
    routeSpan m d+1 ≤ (routeCircuit m d k a u b).length ∧
    (routeCircuit m d k a u b).length ≤ 12*routeCount m d k+(routeSpan m d+1) :=
  flat_cost _ _

theorem route_bound {m d k : ℕ} (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    let w := scanWidth m (keyBits m d)
    (routeCircuit m d k a u b).length ≤
      25 + m*(1200*QueryKey.size m d^3+w+24*(1+11*w)*SmallValid.bits m^2) := by
  intro w
  refine (route_length m d k a u b).2.trans ?_
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.add_le_add
    (encode_near_linear (by omega : 0 < m) hk) (scan_bound hm (keyBits m d)))) _).trans_eq ?_
  change 12 * (m * (100*QueryKey.size m d^3) + (2+m*(2*(1+11*w)*SmallValid.bits m^2))) +
    (w*m+1) = _
  ring

section
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def layerRoute (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :=
  routeCircuit m d k (siteCode e r) (boolCode e (QueryKey.live r)) (boolCode e (QueryKey.side r))

def routeBlank (x : Seq m d) (k : ℕ) : Bits (routeSpace m d k) :=
  join (code (LabelConversion.Packed.mk x))
    (zeros (1+scratchSize (routeSpan m d) (routeCount m d k)))

theorem route_zero (x : Seq m d) (i : Fin (routeSpace m d k)) (hi : inputSize m d ≤ i.val) :
    routeBlank x k i = false := by
  let j : Fin (1+scratchSize (routeSpan m d) (routeCount m d k)) :=
    ⟨i.val-inputSize m d, by have := i.isLt; unfold routeSpace flatWidth at this; omega⟩
  have he : i = right (inputSize m d) _ j := by
    apply Fin.ext
    change i.val = inputSize m d + (i.val - inputSize m d)
    omega
  rw [he]
  exact join_right _ _ _

theorem route_tape (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    let a := siteCode e r
    let u := boolCode e (QueryKey.live r)
    let b := boolCode e (QueryKey.side r)
    let q := QueryKey.encode e r k x
    ∃ v, (∀ i : Fin (inputSize m d), code (LabelConversion.Packed.mk x) i = v i.val) ∧
      Runs (inputSize m d) (routeCount m d k) (routeRows m d k a u b) v ∧
      v (inputSize m d) = false ∧
      StableValues v (stream q) (QueryScan.perm q) (routeBank m d k b) ∧
      ∀ i : Fin m, Encodes v (scanWidth m (keyBits m d)) (routeBank m d k b i.val)
        (packedCell (RoutingRecord.tag (stream q) (QueryScan.perm q i).val)) := by
  intro a u b q
  let P := LabelConversion.Packed.mk x
  let V (i : ℕ) := if h : i < inputSize m d then code P ⟨i,h⟩ else false
  obtain ⟨v,hv,hr⟩ := execute (route_safe m d k a u b) V
  have hx (i : Fin (inputSize m d)) : code P i = v i.val := by
    rw [hv _ i.isLt, show V i.val = code P i from dif_pos i.isLt]
  have hp : AtBits v 0 (code P) := by
    intro j
    rw [Nat.zero_add]
    exact (hx j).symm
  obtain ⟨he,hs⟩ := concat_run hr
  have hq : ∀ i : Fin m, Reads v (routeInput m d k b i.val) (code (q i)) :=
    encode_run (n:=inputSize m d) (k:=k) (X:=keyWires d) (A:=siteID m a)
      (U:=siteBool u) (B:=siteBool b) e r x (siteID_eq e r) (siteBool_eq e (QueryKey.live r))
      (siteBool_eq e (QueryKey.side r)) (fun i => reads_packed_at (x:=P) hp i) he
  exact ⟨v,hx,hr,(firstPair_run (concat_run he).1).1,scan_run q hq hs,scan_cell q hq hs⟩

theorem route_run (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    let q := QueryKey.encode e r k x
    ∃ y, run (layerRoute e r k) (ket (routeBlank x k)) = ket y ∧
      run (dagger (layerRoute e r k)) (ket y) = ket (routeBlank x k) ∧
      Frame (routeTarget m d k) (routeBlank x k) y ∧
      y (routeTarget m d k (Fin.last _)) = false ∧
      ∀ (i : Fin m) (j : Fin (scanWidth m (keyBits m d))),
        y (routeTarget m d k (stableBit (keyBits m d) 1 i j)) =
          (packedCell (RoutingRecord.tag (stream q) (QueryScan.perm q i).val)).testBit j.val := by
  intro q
  let a := siteCode e r
  let u := boolCode e (QueryKey.live r)
  let b := boolCode e (QueryKey.side r)
  obtain ⟨v,hv,hr,hz,_,ho⟩ := route_tape e r x k
  have ht (i : Fin (routeSpan m d+1)) : routeBlank x k (routeTarget m d k i) = false :=
    route_zero x _ (by unfold routeTarget flatOut; dsimp; omega)
  obtain ⟨y,hy,hw,hf⟩ := flat_run (route_safe m d k a u b) (route_before m d k b)
    (routeBlank x k) v (fun i =>
      (join_left (n:=inputSize m d) (code (LabelConversion.Packed.mk x))
        (zeros (1+scratchSize (routeSpan m d) (routeCount m d k))) i).trans (hv i))
    (fun i => route_zero x _ (by unfold flatTemp; dsimp; omega)) hr
  have hrun : run (layerRoute e r k) (ket (routeBlank x k)) = ket y := hy
  refine ⟨y,hrun,reverse_exact hrun,hf,?_,?_⟩
  · have he := hw (Fin.last _)
    have hl : routeOutputs m d k b (Fin.last (routeSpan m d)).val = inputSize m d :=
      if_neg (Nat.lt_irrefl _)
    rw [hl,hz,Bool.xor_false] at he
    exact he.trans (ht _)
  · intro i j
    let p := stableBit (keyBits m d) 1 i j
    have hp : routeOutputs m d k b p.val = routeBank m d k b i.val j.val :=
      outputPort_result (w:=scanWidth m (keyBits m d)) i.isLt j.isLt _ _
    refine (hw p).trans ?_
    change (routeBlank x k (routeTarget m d k p) ^^ v (routeOutputs m d k b p.val)) = _
    rw [ht p, Bool.false_xor, hp]
    exact ho i j.val j.isLt

end

section
variable {m d k a u b : ℕ → ℕ}

theorem routeCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => routeCount (m q) (d q) (k q)) :=
  nplus (encodeCount_fast hm hd hk) (scanCount_fast hm (keyBits_fast hm hd))

theorem routeInput_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    BinaryBank (fun q => routeInput (m q) (d q) (k q) (b q)) :=
  encodeBank_fast (inputSize_fast hm hd) hm hd hk (fun {_} hi => siteBool_fast hb hi)

theorem routeRows_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    TableRows (fun q => routeRows (m q) (d q) (k q) (a q) (u q) (b q)) :=
  fun {_} hi => concat_fast (encodeCount_fast hm hd hk) (keyRows_fast hm hd hk ha hu)
    (scanRows_fast (nplus (inputSize_fast hm hd) (encodeCount_fast hm hd hk)) hm
      (keyBits_fast hm hd) (routeInput_fast hm hd hk hb)) hi

theorem routeOutputs_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    TableBits (fun q => routeOutputs (m q) (d q) (k q) (b q)) :=
  outputPort_fast hm (scanWidth_fast hm (keyBits_fast hm hd)) (inputSize_fast hm hd)
    (scanBank_fast (nplus (inputSize_fast hm hd) (encodeCount_fast hm hd hk)) hm
      (keyBits_fast hm hd) (routeInput_fast hm hd hk hb))

theorem route_print (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Uniform parameters (fun q => routeSpace (m q) (d q) (k q))
      (fun q => routeCircuit (m q) (d q) (k q) (a q) (u q) (b q)) := by
  have h₁ := hm.comp TMPair.unpair.fst
  have h₂ := hd.comp TMPair.unpair.fst
  have h₃ := hk.comp TMPair.unpair.fst
  have hs := visible_fast hm (keyBits_fast hm hd) (fast_const 1)
  exact flat_print (R:=fun q => routeRows (m q) (d q) (k q) (a q) (u q) (b q))
    (O:=fun q => routeOutputs (m q) (d q) (k q) (b q))
    (inputSize_fast hm hd) hs (routeCount_fast hm hd hk)
    (routeRows_fast h₁ h₂ h₃ (ha.comp TMPair.unpair.fst) (hu.comp TMPair.unpair.fst)
      (hb.comp TMPair.unpair.fst) TMPair.unpair.snd)
    (routeOutputs_fast h₁ h₂ h₃ (hb.comp TMPair.unpair.fst)
      (min_binary TMPair.unpair.snd (hs.comp TMPair.unpair.fst)))
    (fun q => route_safe _ _ _ _ _ _) (fun q => route_before _ _ _ _)

end

def routeRequestSpace (q : ℕ) := routeSpace q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
def routeRequest (q : ℕ) :=
  routeCircuit q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

theorem routeRequest_print : Uniform parameters routeRequestSpace routeRequest ∧
    Uniform parameters routeRequestSpace (fun q => dagger (routeRequest q)) := by
  have h₁ := TMPair.unpair.snd
  have h₂ := TMPair.unpair.snd.comp h₁
  have h₃ := TMPair.unpair.snd.comp h₂
  have h₄ := TMPair.unpair.snd.comp h₃
  have he := route_print TMPair.unpair.fst (TMPair.unpair.fst.comp h₁)
    (TMPair.unpair.fst.comp h₂) (TMPair.unpair.fst.comp h₃) (TMPair.unpair.fst.comp h₄)
    (TMPair.unpair.snd.comp h₄)
  exact ⟨he, TMAdjoint.uniform_dagger he⟩

theorem routeRequest_eq {m d : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :
    (⟨routeRequestSpace (requestCode e r k), routeRequest (requestCode e r k)⟩ : Σ n, Circuit n) =
      ⟨routeSpace m d k, layerRoute e r k⟩ := by
  let f (m d k a u b : ℕ) : Σ n, Circuit n := ⟨routeSpace m d k,routeCircuit m d k a u b⟩
  have he (q : ℕ) : (⟨routeRequestSpace q, routeRequest q⟩ : Σ n, Circuit n) =
      f q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
        q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
        q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 := rfl
  rw [he, requestCode]
  simp only [Nat.unpair_pair]
  rfl

section
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

theorem route_cubic (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    (routeCircuit m d k a u b).length ≤ m * (2574*QueryKey.size m d^3) := by
  let L := QueryKey.size m d
  let w := scanWidth m (keyBits m d)
  have hl : 1 ≤ L := by unfold L QueryKey.size; omega
  have hl₃ : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have hb : SmallValid.bits m ≤ L :=
    (Nat.clog_mono_right 2 (show m ≤ m+1 by omega)).trans (by unfold L QueryKey.size; omega)
  have hw : w ≤ 5*L := by
    have := QueryKey.keyBits_le m d
    unfold w scanWidth packedSize SmallValid.bits L QueryKey.size
    unfold QueryKey.size at this
    omega
  have hh : 24*(1+11*w)*SmallValid.bits m^2 ≤ 1344*L^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 24 (show 1+11*w ≤ 56*L by omega))
      (Nat.pow_le_pow_left hb 2)).trans_eq (by ring)
  have hh' : 1200*L^3+w+24*(1+11*w)*SmallValid.bits m^2 ≤ 2549*L^3 := by omega
  have hf : 25 ≤ m * (25*L^3) := by
    have : 0 < m*L^3 := Nat.mul_pos (by omega) (by omega)
    rw [mul_left_comm m 25]
    omega
  refine (route_bound hm hk a u b).trans ?_
  exact (Nat.add_le_add hf (Nat.mul_le_mul_left m hh')).trans_eq (by unfold L; ring)

theorem route_bill (lib : QueryPhysical.Library) (e : Fin m ≃ S) (r : QueryKey.Layer S d)
    (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    ∃ g ≤ m * (2574*QueryKey.size m d^3),
      QueryPhysical.Billed lib (layerRoute e r k) g [] ∧
      QueryPhysical.Billed lib (dagger (layerRoute e r k)) g [] := by
  refine ⟨(layerRoute e r k).length, route_cubic hm hk _ _ _, .gates _, ?_⟩
  have h := QueryPhysical.Billed.gates (lib:=lib) (dagger (layerRoute e r k))
  rw [dagger_cost] at h
  exact h

theorem route_superposition {I : Type} [Fintype I] (e : Fin m ≃ S)
    (r : QueryKey.Layer S d) (k : ℕ) (x : I → Seq m d) :
    ∃ y : I → Bits (routeSpace m d k),
      (∀ t, Frame (routeTarget m d k) (routeBlank (x t) k) (y t) ∧
        y t (routeTarget m d k (Fin.last _)) = false ∧
        ∀ (i : Fin m) (j : Fin (scanWidth m (keyBits m d))),
          let q := QueryKey.encode e r k (x t)
          y t (routeTarget m d k (stableBit (keyBits m d) 1 i j)) =
            (packedCell (RoutingRecord.tag (stream q) (QueryScan.perm q i).val)).testBit j.val) ∧
      ∀ μ : I → ℂ,
        run (layerRoute e r k) (∑ t, μ t • ket (routeBlank (x t) k)) = ∑ t, μ t • ket (y t) ∧
        run (dagger (layerRoute e r k)) (∑ t, μ t • ket (y t)) = ∑ t, μ t • ket (routeBlank (x t) k) := by
  choose y hy using fun t => route_run e r (x t) k
  refine ⟨y,fun t => (hy t).2.2,fun μ => ?_⟩
  have he : run (layerRoute e r k) (∑ t, μ t • ket (routeBlank (x t) k)) = ∑ t, μ t • ket (y t) := by
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl (fun t _ => congrArg (fun z => μ t • z) (hy t).1)
  exact ⟨he,reverse_exact he⟩

end

end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Trial
section

/-! # One restoring square-root search step and its register addresses -/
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

open ElementaryRatio (wide candidate cmpCost root divWidth)
open ElementarySearch (trial update loop search charge)
variable {A : ℕ → ℕ} {x y : BitVec w} {r : BitVec d}
variable {U : ℕ → ℕ → ℕ} {j h : ℕ → ℕ}

def trialFee (w d : ℕ) := sumFee d+(rejectFee w d+4*d)
def trialWord (n w d : ℕ) := moved (n+sumFee d+rejectFee w d)
def trialRows (n z w d b : ℕ) (X Y A : ℕ → ℕ) :=
  concatAt (sumFee d) (sumRows n A (powerWord z b))
    (concatAt (rejectFee w d) (rejectRows (n+sumFee d) z w d X Y (sumWord n))
      (moveRows (n+sumFee d+rejectFee w d) (rejectAddr (n+sumFee d) w d) A (sumWord n)))

theorem trial_before (n w d : ℕ) : Accepts (n+trialFee w d) d (trialWord n w d) := by
  rw [trialFee,← Nat.add_assoc,← Nat.add_assoc]
  exact moved_before _ _

theorem trial_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ha : Accepts n d A) (b : ℕ) : Live n (trialFee w d) (trialRows n z w d b X Y A) := by
  apply concat_safe (sum_safe ha (power_safe hz b d))
  have ht := Nat.le_add_right n (sumFee d)
  exact concat_safe (reject_safe hw (by omega) (hx.weaken ht) (hy.weaken ht) (sum_before _ _))
    (move_safe (ha.weaken (ht.trans (Nat.le_add_right _ _)))
      ((sum_before _ _).weaken (Nat.le_add_right _ _)) (reject_before _ _ _))

theorem trial_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (ha : Stores v A r) (h : Runs n (trialFee w d) (trialRows n z w d b X Y A) v) :
    Stores v (trialWord n w d) (ElementarySearch.update (candidate w d) b ((x,y),r)).2 := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  have hi := sum_run ha (power_stores hz b d) hf
  have he := move_stores ht ha hi
  rw [reject_run hw hz hx hy hi hu] at he
  dsimp only [ElementarySearch.update,ElementarySearch.trial]
  have flip_ite (q : Bool) (a b : BitVec d) :
      (if !q then a else b) = (if q then b else a) := by cases q <;> rfl
  rw [flip_ite] at he
  exact he

theorem trial_bound (w d : ℕ) :
    trialFee w d ≤ 2*(2*(2+8*(d+1)^2)+cmpCost w d+3*d) := by
  have ht := reject_bound w d
  unfold trialFee sumFee
  ring_nf
  omega

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Ticket
section

/-! A total binary request for the row-major phase circuit. It stores
the number of sites minus one, tag width, alphabet size, depth, the two
site masks and one of the three interpolation indices. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)

def ticket (t m d k A B : ℕ) (p : Fin 3) :=
  Nat.pair (Nat.pair (Nat.pair t (m-1)) (Nat.pair d k)) (Nat.pair (Nat.pair A B) p.val)

def phaseIndex (q : ℕ) : Fin 3 := ⟨q%3,Nat.mod_lt _ (by decide)⟩

def total (q : ℕ) :=
  let y := q.unpair.1.unpair
  bank y.1.unpair.1 (y.1.unpair.2+1) y.2.unpair.1 y.2.unpair.2

def generate (q : ℕ) : Circuit (total q) :=
  let y := q.unpair.1.unpair
  let z := q.unpair.2.unpair
  sweep (Nat.succ_pos y.1.unpair.2) y.1.unpair.1 y.2.unpair.1 y.2.unpair.2
    z.1.unpair.1 z.1.unpair.2 (phaseIndex z.2)

theorem ticket_ok {m : ℕ} (hm : 0 < m) (t d k A B : ℕ) (p : Fin 3) :
    (⟨total (ticket t m d k A B p),generate (ticket t m d k A B p)⟩ : Σ n, Circuit n) =
      ⟨bank t m d k,sweep hm t d k A B p⟩ := by
  let F (a b c e f g : ℕ) (i : Fin 3) : Σ n, Circuit n :=
    ⟨bank a (b+1) c e,sweep (Nat.succ_pos b) a c e f g i⟩
  have eq (q : ℕ) : (⟨total q,generate q⟩ : Σ n, Circuit n) =
      F q.unpair.1.unpair.1.unpair.1 q.unpair.1.unpair.1.unpair.2
        q.unpair.1.unpair.2.unpair.1 q.unpair.1.unpair.2.unpair.2
        q.unpair.2.unpair.1.unpair.1 q.unpair.2.unpair.1.unpair.2
        (phaseIndex q.unpair.2.unpair.2) := rfl
  have hi : phaseIndex p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  rw [eq,ticket]
  simp only [Nat.unpair_pair,hi]
  cases m with
  | zero => omega
  | succ r => rfl

theorem family_print {t m d k A B i : ℕ → ℕ}
    (ht : Fast t) (hm : Fast m) (hd : Fast d) (hk : Fast k) (ha : Fast A) (hb : Fast B)
    (hi : Fast i) :
    Uniform parameters (fun q => bank (t q) (m q+1) (d q) (k q))
      (fun q => sweep (Nat.succ_pos (m q)) (t q) (d q) (k q) (A q) (B q) (phaseIndex (i q))) :=
  sweep_print (p:=fun q => phaseIndex (i q)) (m:=fun q => m q+1)
    (fun q => Nat.succ_pos (m q)) ht (nplus hm (fast_const 1)) hd hk ha hb
    (TMDiv.nat_mod.comp (hi.pair (fast_const 3)))

theorem generate_print : Uniform parameters total generate := by
  have y := TMPair.unpair.comp TMPair.unpair.fst
  have z := TMPair.unpair.comp TMPair.unpair.snd
  have tm := TMPair.unpair.comp y.fst
  have dk := TMPair.unpair.comp y.snd
  have ab := TMPair.unpair.comp z.fst
  have h := family_print tm.fst tm.snd dk.fst dk.snd ab.fst ab.snd z.snd
  exact h

theorem generate_inverse_print :
    Uniform parameters total (fun q => dagger (generate q)) :=
  TMAdjoint.uniform_dagger generate_print

end FourierSchur.InteractionLayerFlag

end
end

-- Small Uniform Chronology Root
section

/-! # Unroll the actual binary search at any width, including the empty output -/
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

open ElementaryRatio (wide candidate cmpCost root divWidth)
open ElementarySearch (trial update loop search charge)
variable {A : ℕ → ℕ} {x y : BitVec w} {r : BitVec d}
variable {U : ℕ → ℕ → ℕ} {j h : ℕ → ℕ}

def rootFee (w d : ℕ) := trialFee w d*d
def rootBase (n w d i : ℕ) := n+trialFee w d*i
def rootPrior (n z w d i : ℕ) :=
  if i = 0 then (fun _ => z) else trialWord (rootBase n w d (i-1)) w d
def rootWord (n z w d : ℕ) := rootPrior n z w d d
def rootRows (n z w d : ℕ) (X Y : ℕ → ℕ) :=
  tile (trialFee w d) (fun i => trialRows (rootBase n w d i) z w d (d-1-i) X Y (rootPrior n z w d i))

theorem rootBase_next (n w d i : ℕ) : rootBase n w d (i+1) = rootBase n w d i+trialFee w d := by
  simp only [rootBase,Nat.mul_succ,Nat.add_assoc]
theorem rootPrior_next (n z w d i : ℕ) :
    rootPrior n z w d (i+1) = trialWord (rootBase n w d i) w d := by
  rw [rootPrior,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
theorem rootPrior_before (hz : z < n) (w d i : ℕ) :
    Accepts (rootBase n w d i) d (rootPrior n z w d i) := by
  cases i with
  | zero =>
    rw [rootPrior,if_pos rfl]
    exact fun _ _ => hz.trans_le (Nat.le_add_right _ _)
  | succ i =>
    rw [rootPrior_next,rootBase_next]
    exact trial_before _ _ _
theorem root_before (hz : z < n) (w d : ℕ) :
    Accepts (n+rootFee w d) d (rootWord n z w d) := rootPrior_before hz _ _ _

theorem root_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (d : ℕ) : Live n (rootFee w d) (rootRows n z w d X Y) := by
  apply tile_safe
  intro i hi
  have he : n ≤ rootBase n w d i := Nat.le_add_right _ _
  exact trial_safe hw (hz.trans he) (hx.weaken he) (hy.weaken he) (rootPrior_before (by omega) _ _ _) _

theorem root_tail (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (rootFee w d) (rootRows n z w d X Y) v)
    (i j : ℕ) (he : i+j=d) (hr : Stores v (rootPrior n z w d i) r) :
    Stores v (rootWord n z w d) (ElementarySearch.loop (candidate w d) j ((x,y),r)) := by
  induction j generalizing i r with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    exact hr
  | succ j ih =>
    have hu  := trial_run (n:=rootBase n w d i) hw hz hx hy hr (tile_run h i (by omega))
    rw [show d-1-i = j by omega,← rootPrior_next n z w d i] at hu
    exact ih (i+1) (by omega) hu

theorem root_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (rootFee w d) (rootRows n z w d X Y) v) :
    Stores v (rootWord n z w d) (root d (x,y)) := by
  apply root_tail hw hz hx hy h 0 d (Nat.zero_add _)
  rw [rootPrior,if_pos rfl]
  exact zero_stores hz _

theorem root_bound (w d : ℕ) : rootFee w d ≤ 2*charge d (cmpCost w d) := by
  have ht := Nat.mul_le_mul_right d (trial_bound w d)
  unfold rootFee ElementarySearch.charge
  ring_nf at ht ⊢
  omega

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Layer
section

/-! Lemma 6.1, the full phase of a cut layer. Site masks are folded
into binary integers in the physical order chosen for the words. On a
superposition the emitted gates implement the exponential of the field,
with the same clean ancillas on every component. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open Model NandCompiler
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Strip Cuts)
open QueryCutLevel (Level)
open QuerySegmentsLayer (Full)
open QuerySegments (sample)
open ModeDecomposition (rotation)
open InteractionLayerWire (field site phase_apply phaseFee)
open scoped Classical

variable {k d t n : ℕ} {J : Type} {xs : List (Strip k d)}

def sideMask (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d)) :=
  BinaryQFT.number (fun i => QueryKey.side xs (e i))

def signMask (e : Fin (2*k) ≃ Sites k) (back : Bool) :=
  BinaryQFT.number (fun i => (e i).1 ^^ back)

theorem mask_eq (e : Fin (2*k) ≃ Sites k) (F : Sites k → Bool) :
    BinaryQFT.number (fun i => F (e i)) = InteractionLayerWindow.boolCode e F := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2*k
  · have h := InteractionLayerWindow.siteBool_eq e F ⟨i,hi⟩
    rw [InteractionLayerWindow.siteBool,InteractionLayerWindow.atSite,one_mul,pow_one] at h
    rw [GridFlagAux.number_bit (fun j => F (e j)) ⟨i,hi⟩,Nat.testBit_eq_decide_div_mod_eq]
    exact h.symm
  · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    have hb : InteractionLayerWindow.boolCode e F < 2^(2*k) := by
      simpa only [InteractionLayerWindow.boolCode,one_mul] using
        InteractionLayerWindow.pack_bound (InteractionLayerWindow.boolList_lt e F)
    rw [Nat.testBit_lt_two_pow ((BinaryQFT.number_lt _).trans_le ha),
      Nat.testBit_lt_two_pow (hb.trans_le ha)]

theorem side_code (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d)) :
    sideMask e xs = InteractionLayerWindow.boolCode e (QueryKey.side xs) :=
  mask_eq e _

theorem mask_bound (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d)) (back : Bool) :
    sideMask e xs < 2^(2*k) ∧ signMask e back < 2^(2*k) :=
  ⟨BinaryQFT.number_lt _, BinaryQFT.number_lt _⟩

def angle (p : Fin 3) (back : Bool) := if back then -sample p else sample p

def layer (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t n : ℕ) (p : Fin 3) (back : Bool) : Circuit (bank t (2*k) d n) :=
  sweep (by omega : 0 < 2*k) t d n (sideMask e xs) (signMask e back) p

theorem layer_cost (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t : ℕ) (hn : n ≤ Nat.clog 2 d) (p : Fin 3) (back : Bool) :
    (layer hk e xs t n p back).length + scratch d n ≤ phaseFee k d :=
  sweep_cost (by omega : 0 < 2*k) t hn _ _ p

theorem layer_ticket (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t n : ℕ) (p : Fin 3) (back : Bool) :
    let q := ticket t (2*k) d n (sideMask e xs) (signMask e back) p
    (⟨total q,generate q⟩ : Σ w, Circuit w) = ⟨bank t (2*k) d n,layer hk e xs t n p back⟩ :=
  ticket_ok (by omega : 0 < 2*k) _ _ _ _ _ _

theorem site_factor (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (n : ℕ) (p : Fin 3) (back : Bool) (x : Sites k → Fin d) (i : Fin (2*k)) :
    factor n (sideMask e xs) (signMask e back) p (x ∘ e) i =
      site xs n (angle p back) (e i) x := by
  rw [factor,sideMask,signMask,GridFlagAux.number_bit,GridFlagAux.number_bit]
  simp only [site,InteractionLayerWire.flag,answer,angle,Function.comp_apply]
  cases back <;> cases (e i).1 <;> simp

theorem layer_basis (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (n : ℕ) (p : Fin 3) (back : Bool) (u : Bits t) (x : Sites k → Fin d) :
    run (layer hk e xs t n p back) (ket (join (packed u (x ∘ e)) (zeros (scratch d n)))) =
      (∏ s, site xs n (angle p back) s x) • ket (join (packed u (x ∘ e)) (zeros (scratch d n))) := by
  rw [layer,sweep_run]
  exact congrArg (· • _) (Fintype.prod_equiv e _ _ (site_factor e xs n p back x))

def label (e : Fin (2*k) ≃ Sites k) (τ : J → Bits t)
    (i : J × (Sites k → Fin d)) : Bits (inputs t (2*k) d) :=
  packed (τ i.1) (i.2 ∘ e)

theorem label_inj (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) : Function.Injective (label (d:=d) e τ) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change join (τ i) (SchurCode.pack fun b => SchurCode.binary (x (e b))) =
    join (τ j) (SchurCode.pack fun b => SchurCode.binary (y (e b))) at h
  apply Prod.ext
  · apply hτ
    funext u
    exact (join_left _ _ u).symm.trans ((congrFun h _).trans (join_left _ _ u))
  · have hp : SchurCode.pack (fun b => SchurCode.binary (x (e b))) =
        SchurCode.pack (fun b => SchurCode.binary (y (e b))) := by
      funext u
      exact (join_right _ _ u).symm.trans ((congrFun h _).trans (join_right _ _ u))
    funext s
    obtain ⟨b,rfl⟩ := e.surjective s
    exact SchurCode.binary_injective (congrFun (SchurCode.pack_injective hp) b)

variable [Fintype J]

def embed (d : ℕ) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t} (hτ : Function.Injective τ) :
    PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Space (inputs t (2*k) d) where
  toFun v := ∑ i : J × (Sites k → Fin d), v i.1 i.2 • ket (label e τ i)
  map_add' v w := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [PiLp.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_eq_mul,smul_smul]
  norm_map' v := by
    change ‖∑ i : J × (Sites k → Fin d), v i.1 i.2 • ket (label e τ i)‖ = ‖v‖
    rw [ShuffleLift.norm_basis _ (label_inj e hτ)]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (v i)).symm

def state (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t} (hτ : Function.Injective τ)
    (n : ℕ) (v : J → Full k d) :=
  clean _ (scratch d n) (embed d e hτ (WithLp.toLp 2 v))

theorem layer_run (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (hl : Level n xs)
    (p : Fin 3) (back : Bool) (v : J → Full k d) :
    run (layer hk e xs t n p back) (state e hτ n v) =
      state e hτ n (fun j => rotation (field xs) (angle p back) (v j)) := by
  let u := fun i : J × (Sites k → Fin d) => ket (label e τ i)
  change run _ (clean _ _ (∑ i : J × (Sites k → Fin d), v i.1 i.2 • u i)) =
    clean _ _ (∑ i : J × (Sites k → Fin d),
      rotation (field xs) (angle p back) (v i.1) i.2 • u i)
  simp only [map_sum,map_smul,u,clean_ket,label,layer_basis,phase_apply hx hl,smul_smul,mul_comm]

theorem layer_reverse (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (hl : Level n xs)
    (p : Fin 3) (back : Bool) (v : J → Full k d) :
    run (dagger (layer hk e xs t n p back)) (state e hτ n v) =
      state e hτ n (fun j => rotation (field xs) (-angle p back) (v j)) := by
  have ht := TwistSites.rot_cancel (field xs) (-angle p back)
  rw [neg_neg] at ht
  have he := layer_run hk e hτ hx hl p back (fun j => rotation (field xs) (-angle p back) (v j))
  have hr (j : J) : rotation (field xs) (angle p back)
      (rotation (field xs) (-angle p back) (v j)) = v j := by
    rw [← mul_apply_eq_comp,ht]
    rfl
  simp only [hr] at he
  rw [← he,run_dagger,LinearIsometryEquiv.symm_apply_apply]

open QuerySegmentsConjugate (bar bar_apply)
open QueryCapacityPack (bar_sum bar_ket)

theorem real_encoding (d : ℕ) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) : QuerySegmentsFlags.RealEncoding (embed d e hτ) := by
  intro v
  change (∑ i : J × (Sites k → Fin d), bar (v i.1) i.2 • ket (label e τ i)) =
    bar (∑ i : J × (Sites k → Fin d), v i.1 i.2 • ket (label e τ i))
  simp only [bar_sum,QuerySegmentsConjugate.bar_smul,bar_ket,bar_apply]

theorem layer_reach {X : Type} (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (hn : n ≤ Nat.clog 2 d) (hl : Level n xs)
    (p : Fin 3) (back : Bool) (v : X → J → Full k d) :
    Reach (fun u => embed d e hτ (WithLp.toLp 2 (v u)))
      (fun u => embed d e hτ (WithLp.toLp 2
        (fun j => rotation (field xs) (angle p back) (v u j)))) (phaseFee k d) := by
  have hc := layer_cost hk e xs t hn p back
  exact Reach.of_circuit (layer hk e xs t n p back) (by omega) (by omega)
    (fun u => layer_run hk e hτ hx hl p back (v u))

open InteractionLayerWire (raw mid target cut_pulse)

/-- The two sides of a digital pulse use exactly one circuit and its
adjoint. The signed time and both physical states use the bank conventions. -/
theorem conjugators {X : Type} (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (hl : Level n xs) (p : Fin 3) (a : ℝ)
    (u : J → ℝ) (v : X → J → Full k d) (x : X) :
    run (dagger (layer hk e xs t n p false)) (state e hτ n (v x)) =
        state e hτ n (raw xs p v x) ∧
      run (layer hk e xs t n p false) (state e hτ n (mid xs a u p v x)) =
        state e hτ n (target xs a u p v x) := by
  refine ⟨layer_reverse hk e hτ hx hl p false (v x),?_⟩
  have he : target xs a u p v x =
      fun j => rotation (field xs) (sample p) (mid xs a u p v x j) := by
    funext j
    rw [target,cut_pulse hx,mul_apply_eq_comp,mul_apply_eq_comp]
    rfl
  rw [he]
  exact layer_run hk e hτ hx hl p false (mid xs a u p v x)

theorem conjugators_cost (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t : ℕ) (hn : n ≤ Nat.clog 2 d) (p : Fin 3) :
    let C := layer hk e xs t n p false
    (dagger C).length + C.length + scratch d n ≤ 2*phaseFee k d := by
  have hc := layer_cost hk e xs t hn p false
  dsimp only
  rw [dagger_cost]
  omega

end FourierSchur.InteractionLayerFlag

end
end

-- Small Uniform Chronology Root TM
section

/-! # Generate every comparison, shift and state transfer in the shared search program -/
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

open ElementaryRatio (wide candidate cmpCost root divWidth)
open ElementarySearch (trial update loop search charge)
variable {A : ℕ → ℕ} {x y : BitVec w} {r : BitVec d}
variable {U : ℕ → ℕ → ℕ} {j h : ℕ → ℕ}

theorem ratioWide_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => wide (e q) (g q)) :=
  nplus (nplus he (nprod (fast_const 2) hg)) (fast_const 3)
theorem rejectFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => rejectFee (e q) (g q)) := by
  have hw := ratioWide_fast he hg
  have hc := mulFee_fast hw
  exact nplus hc (nplus hc (sltFee_fast hw))
theorem rejectAddr_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => rejectAddr (l q) (e q) (g q)) := by
  have hw := ratioWide_fast he hg
  have hc := mulFee_fast hw
  exact sltAddr_fast (nplus (nplus hl hc) hc) hw
theorem rejectRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => rejectRows (l q) (f q) (e q) (g q) (S q) (T q) (U q)) := by
  intro i hi
  have hw := ratioWide_fast he hg
  have hc := mulFee_fast hw
  have ha : TableBits (fun q => zeroHigh (f q) (g q) (U q)) := fun {_} hi => zeroHigh_fast hf hg hu hi
  have hb := nplus hl hc
  apply concat_fast hc (mulRows_fast hl hf hw ha ha) _ hi
  intro j hj
  exact concat_fast hc (mulRows_fast hb hf hw (mulWord_fast hl hw) (signHigh_fast he ht))
    (sltRows_fast (nplus hb hc) hw (signHigh_fast he hs) (mulWord_fast hb hw)) hj

theorem trialFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => trialFee (e q) (g q)) :=
  nplus (sumFee_fast hg) (nplus (rejectFee_fast he hg) (nprod (fast_const 4) hg))
theorem trialWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => trialWord (l q) (e q) (g q)) :=
  fun {_} hi => moved_fast (nplus (nplus hl (sumFee_fast hg)) (rejectFee_fast he hg)) hi
theorem trialRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hj : Fast j)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => trialRows (l q) (f q) (e q) (g q) (j q) (S q) (T q) (U q)) := by
  intro i hi
  have ha := nplus hl (sumFee_fast hg)
  have hb := rejectFee_fast he hg
  apply concat_fast (sumFee_fast hg) (sumRows_fast hl hu (powerWord_fast hf hj)) _ hi
  intro r hr
  exact concat_fast hb (rejectRows_fast ha hf he hg hs ht (sumWord_fast hl))
    (move_fast (nplus ha hb) (rejectAddr_fast ha he hg) hu (sumWord_fast hl)) hr

theorem rootFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => rootFee (e q) (g q)) := nprod (trialFee_fast he hg) hg
theorem rootBase_fast (hl : Fast l) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => rootBase (l q) (e q) (g q) (i q)) :=
  nplus hl (nprod (trialFee_fast he hg) hi)
theorem rootPrior_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => rootPrior (l q) (f q) (e q) (g q) (i q)) := by
  intro j hj
  simp only [rootPrior,ite_apply]
  exact fast_if_eq (z:=0) hi hf (trialWord_fast
    (rootBase_fast hl he hg (nat_sub.comp (hi.pair (fast_const 1)))) he hg hj)
theorem rootWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => rootWord (l q) (f q) (e q) (g q)) :=
  fun {_} hi => rootPrior_fast hl hf he hg hg hi
theorem rootRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => rootRows (l q) (f q) (e q) (g q) (S q) (T q)) := by
  intro r hr
  apply tile_fast (trialFee_fast he hg) hr
  intro i j hi hj
  have hu := nat_sub.comp ((nat_sub.comp (hg.pair (fast_const 1))).pair hi)
  exact trialRows_fast (rootBase_fast hl he hg hi) hf he hg hu hs ht (rootPrior_fast hl hf he hg hi) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quotient
section

/-! # Compute the absolute-value component of fixed precision division by the actual ratio search -/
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

open ElementaryRatio (wide candidate cmpCost root divWidth)
open ElementarySearch (trial update loop search charge)
variable {A : ℕ → ℕ} {x y : BitVec w} {r : BitVec d}
variable {U : ℕ → ℕ → ℕ} {j h : ℕ → ℕ}

variable {p : ℕ}
def quotientFee (w p : ℕ) :=
  let u := divWidth w p
  mulFee u+(mulFee u+(mulFee u+rootFee u (w+p+1)))
def quotientWord (n z w p : ℕ) :=
  let u := divWidth w p
  rootWord (n+mulFee u+mulFee u+mulFee u) z u (w+p+1)
def quotientRows (n z w p : ℕ) (X Y : ℕ → ℕ) :=
  let u := divWidth w p
  let i := n+mulFee u
  let j := i+mulFee u
  concatAt (mulFee u) (mulRows n z u (signHigh w X) (signHigh w X))
    (concatAt (mulFee u) (mulRows i z u (mulWord n u) (powerWord z (2*p)))
      (concatAt (mulFee u) (mulRows j z u (signHigh w Y) (signHigh w Y))
        (rootRows (j+mulFee u) z u (w+p+1) (mulWord i u) (mulWord j u))))

theorem quotient_before (hz : z < n) (w p : ℕ) :
    Accepts (n+quotientFee w p) (w+p+1) (quotientWord n z w p) := by
  simp only [quotientFee,← Nat.add_assoc]
  exact root_before (hz.trans_le (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _))) _ _

theorem quotient_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (p : ℕ) : Live n (quotientFee w p) (quotientRows n z w p X Y) := by
  let u := divWidth w p
  have hu : 0 < u := by unfold u divWidth;omega
  have hi := Nat.le_add_right n (mulFee u)
  have hj := hi.trans (Nat.le_add_right _ (mulFee u))
  have hx' := signHigh_safe hw hx u
  have hy' := (signHigh_safe hw hy u).weaken hj
  apply concat_safe (mul_safe (by omega) hx' hx')
  apply concat_safe (mul_safe (by omega) (mul_before _ _) (power_safe (hz.trans hi) _ _))
  apply concat_safe (mul_safe (by omega) hy' hy')
  exact root_safe hu (hz.trans (hj.trans (Nat.le_add_right _ _)))
    ((mul_before _ _).weaken (Nat.le_add_right _ _)) (mul_before _ _) _

theorem quotient_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (quotientFee w p) (quotientRows n z w p X Y) v) :
    Stores v (quotientWord n z w p) (ElementaryRatio.division p (x,y)).2 := by
  let u := divWidth w p
  have hu : 0 < u := by unfold u divWidth;omega
  obtain ⟨hf,h₁⟩ := concat_run h
  obtain ⟨hg,h₂⟩ := concat_run h₁
  obtain ⟨hh,ht⟩ := concat_run h₂
  have hx' := signHigh_stores hw hx u
  have hy' := signHigh_stores hw hy u
  have hx₂ := mul_run hz (mul_run hz hx' hx' hf) (power_stores hz (2*p) u) hg
  have hy₂ := mul_run hz hy' hy' hh
  have he : BitVec.ofInt u ((2:ℤ)^(2*p)) = BitVec.ofNat u (2^(2*p)) := by
    rw [← BitVec.ofInt_natCast]
    push_cast
    rfl
  simp only [ElementaryRatio.division,ElementaryRatio.divInputs,sq,BitVec.ofInt_mul]
  unfold u at he
  rw [he]
  exact root_run hu hz hx₂ hy₂ ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quotient TM
section

/-! # Machine and size bounds for the quotient magnitude -/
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

open ElementaryRatio (wide candidate cmpCost root divWidth)
open ElementarySearch (trial update loop search charge)
variable {A : ℕ → ℕ} {x y : BitVec w} {r : BitVec d}
variable {U : ℕ → ℕ → ℕ} {j h : ℕ → ℕ}

theorem divWidth_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => divWidth (e q) (g q)) :=
  nplus (nplus (nprod (fast_const 2) he) (nprod (fast_const 2) hg)) (fast_const 4)
theorem quotientFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => quotientFee (e q) (g q)) := by
  have hu := divWidth_fast he hg
  have hm := mulFee_fast hu
  exact nplus hm (nplus hm (nplus hm (rootFee_fast hu (nplus (nplus he hg) (fast_const 1)))))
theorem quotientWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => quotientWord (l q) (f q) (e q) (g q)) := by
  intro j hj
  have hu := divWidth_fast he hg
  have hm := mulFee_fast hu
  exact rootWord_fast (nplus (nplus (nplus hl hm) hm) hm) hf hu (nplus (nplus he hg) (fast_const 1)) hj
theorem quotientRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => quotientRows (l q) (f q) (e q) (g q) (S q) (T q)) := by
  intro r hr
  have hu := divWidth_fast he hg
  have hm := mulFee_fast hu
  have hi := nplus hl hm
  have hj := nplus hi hm
  apply concat_fast hm (mulRows_fast hl hf hu (signHigh_fast he hs) (signHigh_fast he hs)) _ hr
  intro a ha
  apply concat_fast hm (mulRows_fast hi hf hu (mulWord_fast hl hu)
    (powerWord_fast hf (nprod (fast_const 2) hg))) _ ha
  intro b hb
  exact concat_fast hm (mulRows_fast hj hf hu (signHigh_fast he ht) (signHigh_fast he ht))
    (rootRows_fast (nplus hj hm) hf hu (nplus (nplus he hg) (fast_const 1))
      (mulWord_fast hi hu) (mulWord_fast hj hu)) hb

theorem quotient_bound (w p : ℕ) : quotientFee w p ≤ 2*ElementaryRatio.divCharge w p := by
  have ht := root_bound (divWidth w p) (w+p+1)
  have hw := mulFee_bound (divWidth w p)
  simp only [quotientFee,ElementaryRatio.divCharge]
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Content
section

/-! # Signed content of an actual packed corner record -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}
abbrev wordWidth (k : ℕ) := SmallProbability.width k

def contentWord (n k : ℕ) := diffWord n (wordWidth k)
def contentRows (n z k : ℕ) (X : ℕ → ℕ) :=
  diffRows n z (wordWidth k) (zeroHigh z (digits k) (beyond 1 X))
    (zeroHigh z (digits k) (beyond (digits k) (beyond 1 X)))
def contentFee (k : ℕ) := diffFee (wordWidth k)

theorem reads_position {i : Fin (k+1)} (hz : FixedPair v z)
    (hx : Reads v X (code i)) :
    Stores v (zeroHigh z (digits k) X) (BitVec.ofInt (wordWidth k) i.val) := by
  rw [BitVec.ofInt_natCast]
  have hu : Stores v X (BitVec.ofNat (digits k) i.val) := by
    apply stores_nat.mpr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (narrow_bound i)]
    exact (reads_word (fin_numbered _)).mp hx
  have hh : (BitVec.ofNat (digits k) i.val).setWidth (wordWidth k) =
      BitVec.ofNat (wordWidth k) i.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (narrow_bound i)]
  rw [← hh]
  exact zeroHigh_stores hz hu _

theorem content_before (n k : ℕ) : Accepts (n+contentFee k) (wordWidth k) (contentWord n k) :=
  diff_before _ _
theorem content_safe (hz : z+2 ≤ n) (hx : Accepts n (itemSpan k) X) :
    Live n (contentFee k) (contentRows n z k X) :=
  diff_safe hz (zeroHigh_safe (by omega) (split_safe (split_safe hx).2).1 _)
    (zeroHigh_safe (by omega) (split_safe (split_safe hx).2).2 _)

theorem content_run {x : Item k} (hz : FixedPair v z) (hx : Reads v X (code x))
    (h : Runs n (contentFee k) (contentRows n z k X) v) :
    Stores v (contentWord n k) (BitVec.ofInt (wordWidth k) (SmallCornersBits.value x)) := by
  rw [SmallCornersBits.value,SmallProbability.minus_int]
  exact diff_run hz (reads_position hz hx.parts.2.parts.1) (reads_position hz hx.parts.2.parts.2) h

theorem wordWidth_fast : Fast wordWidth := nplus digit_function_fast (fast_const 3)
theorem contentFee_fast : Fast contentFee := diffFee_fast wordWidth_fast
theorem contentWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => contentWord (l q) (e q)) :=
  fun {_} hi => diffWord_fast hl (wordWidth_fast.comp he) hi
theorem contentRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hs : TableBits S) :
    TableRows (fun q => contentRows (l q) (f q) (e q) (S q)) := by
  intro i hi
  have hd := digit_function_fast.comp he
  exact diffRows_fast hl hf (wordWidth_fast.comp he)
    (zeroHigh_fast hf hd (beyond_fast (fast_const 1) hs))
    (zeroHigh_fast hf hd (beyond_fast hd (beyond_fast (fast_const 1) hs))) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Delta
section

/-! # Padded signed differences between two contents in the physical record array -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

def deltaFee (k : ℕ) := contentFee k+(contentFee k+diffFee (wordWidth k))
def deltaWord (n k : ℕ) := diffWord (n+contentFee k+contentFee k) (wordWidth k)
def deltaRows (n z k : ℕ) (X Y : ℕ → ℕ) :=
  let b := n+contentFee k
  concatAt (contentFee k) (contentRows n z k X)
    (concatAt (contentFee k) (contentRows b z k Y)
      (diffRows (b+contentFee k) z (wordWidth k) (contentWord n k) (contentWord b k)))

theorem delta_before (n k : ℕ) : Accepts (n+deltaFee k) (wordWidth k) (deltaWord n k) := by
  rw [deltaFee,← Nat.add_assoc,← Nat.add_assoc]
  exact diff_before _ _

theorem delta_safe (hz : z+2 ≤ n) (hx : Accepts n (itemSpan k) X) (hy : Accepts n (itemSpan k) Y) :
    Live n (deltaFee k) (deltaRows n z k X Y) := by
  have hi := Nat.le_add_right n (contentFee k)
  apply concat_safe (content_safe hz hx)
  apply concat_safe (content_safe (hz.trans hi) (hy.weaken hi))
  exact diff_safe ((hz.trans hi).trans (Nat.le_add_right _ _))
    ((content_before _ _).weaken (Nat.le_add_right _ _)) (content_before _ _)

theorem delta_run {x y : Item k} (hz : FixedPair v z) (hx : Reads v X (code x))
    (hy : Reads v Y (code y)) (h : Runs n (deltaFee k) (deltaRows n z k X Y) v) :
    Stores v (deltaWord n k) (SmallProbability.delta x y) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  rw [SmallProbability.delta,SmallProbability.minus_int]
  exact diff_run hz (content_run hz hx hf) (content_run hz hy hu) ht

theorem deltaFee_fast : Fast deltaFee :=
  nplus contentFee_fast (nplus contentFee_fast (diffFee_fast wordWidth_fast))
theorem deltaWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => deltaWord (l q) (e q)) :=
  fun {_} hi => diffWord_fast (nplus (nplus hl (contentFee_fast.comp he))
    (contentFee_fast.comp he)) (wordWidth_fast.comp he) hi

theorem deltaRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => deltaRows (l q) (f q) (e q) (S q) (T q)) := by
  intro i hi
  have hc := contentFee_fast.comp he
  have hb := nplus hl hc
  apply concat_fast hc (contentRows_fast hl hf he hs) _ hi
  intro j hj
  exact concat_fast hc (contentRows_fast hb hf he ht)
    (diffRows_fast (nplus hb hc) hf (wordWidth_fast.comp he)
      (contentWord_fast hl he) (contentWord_fast hb he)) hj

theorem delta_bound (k : ℕ) : deltaFee k ≤ SmallProbability.deltaPrice k := by
  have ht := diffFee_bound (wordWidth k)
  unfold deltaFee contentFee SmallProbability.deltaPrice SmallProbability.contentPrice
  unfold wordWidth at *
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Factor
section

/-! # Use two content differences and the removable flag to evaluate one branching factor -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

def factorFee (k p : ℕ) :=
  deltaFee k+(deltaFee k+(quotientFee (wordWidth k) p+4*(p+1)))
def factorWord (n k p : ℕ) :=
  moved (n+deltaFee k+deltaFee k+quotientFee (wordWidth k) p)
def factorRows (n z k p : ℕ) (X Y A : ℕ → ℕ) :=
  let i := n+deltaFee k
  let j := i+deltaFee k
  let w := wordWidth k
  concatAt (deltaFee k) (deltaRows n z k X Y)
    (concatAt (deltaFee k) (deltaRows i z k X A)
      (concatAt (quotientFee w p) (quotientRows j z w p (deltaWord n k) (deltaWord i k))
        (moveRows (j+quotientFee w p) (Y 0)
          (zeroHigh z (w+p+1) (quotientWord j z w p)) (powerWord z p))))

theorem factor_before (n k p : ℕ) : Accepts (n+factorFee k p) (p+1) (factorWord n k p) := by
  rw [factorFee,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact moved_before _ _

theorem item_flag (k : ℕ) : 0 < itemSpan k := Nat.add_pos_left (by decide) _
theorem factor_safe (hz : z+2 ≤ n) (hx : Accepts n (itemSpan k) X) (hy : Accepts n (itemSpan k) Y)
    (ha : Accepts n (itemSpan k) A) (p : ℕ) :
    Live n (factorFee k p) (factorRows n z k p X Y A) := by
  have hi := Nat.le_add_right n (deltaFee k)
  have hj := hi.trans (Nat.le_add_right _ (deltaFee k))
  have hw : 0 < wordWidth k := by unfold wordWidth SmallProbability.width;omega
  apply concat_safe (delta_safe hz hx hy)
  apply concat_safe (delta_safe (hz.trans hi) (hx.weaken hi) (ha.weaken hi))
  apply concat_safe (quotient_safe hw (hz.trans hj)
    ((delta_before _ _).weaken (Nat.le_add_right _ _)) (delta_before _ _) p)
  have hu := hj.trans (Nat.le_add_right _ (quotientFee (wordWidth k) p))
  exact move_safe (zeroHigh_safe (by omega) (quotient_before (by omega) _ _) _)
    (power_safe (hz.trans hu) p _) ((hy _ (item_flag k)).trans_le hu)

theorem factor_run {x y a : Item k} (hz : FixedPair v z) (hx : Reads v X (code x))
    (hy : Reads v Y (code y)) (ha : Reads v A (code a))
    (h : Runs n (factorFee k p) (factorRows n z k p X Y A) v) :
    Stores v (factorWord n k p)
      (if y.1 then SmallProbability.quotient p x y a else SmallProbability.unit p) := by
  obtain ⟨hf,h₁⟩ := concat_run h
  obtain ⟨hg,h₂⟩ := concat_run h₁
  obtain ⟨hu,ht⟩ := concat_run h₂
  have hw : 0 < wordWidth k := by unfold wordWidth SmallProbability.width;omega
  have hr := quotient_run hw hz (delta_run hz hx hy hf) (delta_run hz hx ha hg) hu
  have hm := move_stores ht (zeroHigh_stores hz hr (p+1)) (power_stores hz p (p+1))
  have he : v (Y 0) = y.1 := hy.parts.1 0
  rw [he] at hm
  exact hm

theorem factor_bound (k p : ℕ) : factorFee k p ≤ 2*SmallProbability.termPrice k p := by
  have ht := delta_bound k
  have hu := quotient_bound (wordWidth k) p
  unfold factorFee SmallProbability.termPrice SmallProbability.divPrice
  unfold wordWidth at *
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Factor TM
section

/-! # Bit-index machine for each factor and the directed truncating multiplication -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

theorem factorFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => factorFee (e q) (g q)) := by
  have hd := deltaFee_fast.comp he
  exact nplus hd (nplus hd (nplus (quotientFee_fast (wordWidth_fast.comp he) hg)
    (nprod (fast_const 4) (nplus hg (fast_const 1)))))
theorem factorWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => factorWord (l q) (e q) (g q)) := by
  intro i hi
  have hd := deltaFee_fast.comp he
  exact moved_fast (nplus (nplus (nplus hl hd) hd) (quotientFee_fast (wordWidth_fast.comp he) hg)) hi
theorem factorRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => factorRows (l q) (f q) (e q) (g q) (S q) (T q) (U q)) := by
  intro d hd
  have hw := wordWidth_fast.comp he
  have hc := deltaFee_fast.comp he
  have hi := nplus hl hc
  have hj := nplus hi hc
  have hh := quotientFee_fast hw hg
  apply concat_fast hc (deltaRows_fast hl hf he hs ht) _ hd
  intro a ha
  apply concat_fast hc (deltaRows_fast hi hf he hs hu) _ ha
  intro b hb
  exact concat_fast hh (quotientRows_fast hj hf hw hg (deltaWord_fast hl he) (deltaWord_fast hi he))
    (move_fast (nplus hj hh) (ht (fast_const 0))
      (zeroHigh_fast hf (nplus (nplus hw hg) (fast_const 1)) (quotientWord_fast hj hf hw hg))
      (powerWord_fast hf hg)) hb

def truncateFee (p : ℕ) := mulFee (2*p+2)
def truncateWord (n p : ℕ) := beyond p (mulWord n (2*p+2))
def truncateRows (n z p : ℕ) (X Y : ℕ → ℕ) :=
  mulRows n z (2*p+2) (zeroHigh z (p+1) X) (zeroHigh z (p+1) Y)

theorem truncate_before (n p : ℕ) : Accepts (n+truncateFee p) (p+1) (truncateWord n p) :=
  beyond_safe (mul_before n (2*p+2)) (by omega)
theorem truncate_safe (hz : z < n) (hx : Accepts n (p+1) X) (hy : Accepts n (p+1) Y) :
    Live n (truncateFee p) (truncateRows n z p X Y) :=
  mul_safe hz (zeroHigh_safe hz hx _) (zeroHigh_safe hz hy _)
theorem truncate_run {x y : Word p} (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (truncateFee p) (truncateRows n z p X Y) v) :
    Stores v (truncateWord n p) (SmallProbability.mul p x y) := by
  rw [SmallProbability.mul_eq]
  exact beyond_stores (mul_run hz (zeroHigh_stores hz hx _) (zeroHigh_stores hz hy _) h) (by omega)
theorem truncate_bound (p : ℕ) : truncateFee p ≤ SmallProbability.multPrice p :=
  (mulFee_bound _).trans (Nat.le_add_left _ _)

theorem truncateFee_fast : Fast truncateFee :=
  mulFee_fast (nplus (nprod (fast_const 2) (fast_id (α:=ℕ))) (fast_const 2))
theorem truncateWord_fast (hl : Fast l) (hg : Fast g) :
    TableBits (fun q => truncateWord (l q) (g q)) :=
  fun {_} hi => beyond_fast hg (mulWord_fast hl (nplus (nprod (fast_const 2) hg) (fast_const 2))) hi
theorem truncateRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => truncateRows (l q) (f q) (g q) (S q) (T q)) :=
  fun {_} hi => mulRows_fast hl hf (nplus (nprod (fast_const 2) hg) (fast_const 2))
    (zeroHigh_fast hf (nplus hg (fast_const 1)) hs)
    (zeroHigh_fast hf (nplus hg (fast_const 1)) ht) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Directed
section

/-! # Directed floor error for the concrete ascending list of all slots -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

open SmallProbability (term fold prob Lower model paired)
open SmallPrepare (precision Estimate)
open Tableaux (Shape)
variable {L : ℕ}

def directedValue (p : ℕ) (B : SmallCornersBits.Data k) (i : Slot k) (j : ℕ) :=
  fold p (term p B i) ((List.finRange (cap k)).drop (cap k-j))
def directedScore (p : ℕ) (B : SmallCornersBits.Data k) (i : Slot k) :=
  if (B.1 i).1 then directedValue p B i (cap k) else 0

theorem directed_zero (B : SmallCornersBits.Data k) (i : Slot k) :
    directedValue p B i 0 = SmallProbability.unit p := by
  rw [directedValue,Nat.sub_zero,List.drop_eq_nil_of_le (List.length_finRange.le),SmallProbability.fold]
theorem directed_succ (B : SmallCornersBits.Data k) (i : Slot k) (j : ℕ) (hj : j < cap k) :
    directedValue p B i (j+1) = SmallProbability.mul p
      (term p B i ⟨cap k-1-j,by omega⟩) (directedValue p B i j) := by
  have hi : cap k-1-j < (List.finRange (cap k)).length := by rw [List.length_finRange];omega
  rw [directedValue,show cap k-(j+1) = cap k-1-j by omega,List.drop_eq_getElem_cons hi,
    List.getElem_finRange,show cap k-1-j+1 = cap k-j by omega,SmallProbability.fold]
  rfl

theorem directed_perm (k : ℕ) :
    (List.finRange (cap k)).Perm (Finset.univ.toList : List (Slot k)) := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)]
  intro i
  simp

theorem directed_lower (s : Shape k) (i : Slot k) :
    Lower (directedScore p (book s) i) (prob s i) (2*cap k) := by
  by_cases h : i ∈ Set.range (SmallCornersBits.up s)
  · obtain ⟨u,rfl⟩ := h
    have ht := SmallProbability.fold_lower (p:=p) u (List.finRange (cap k))
    rw [((directed_perm k).map (model u)).prod_eq,Finset.prod_map_toList,paired,
      List.length_finRange] at ht
    rw [directedScore,if_pos ((SmallCornersBits.up_valid s _).mpr ⟨u,rfl⟩),
      SmallProbability.prob_up,directedValue,Nat.sub_self,List.drop_zero]
    exact ht
  · rw [directedScore,if_neg (mt (SmallCornersBits.up_valid _ _).mp h),SmallProbability.prob_else _ _ h]
    constructor <;> simp

theorem directed_estimate (s : Shape k) :
    Estimate (L:=L) (directedScore (precision L) (book s)) (prob s) := by
  intro j
  have h := directed_lower (p:=precision L) s j
  rw [SmallPrepare.weight]
  have hpos : (0:ℝ) < 2^precision L := by positivity
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr h.low)
  · rw [← mul_div_cancel_right₀ (prob s j) hpos.ne',← sub_div]
    exact div_le_div_of_nonneg_right h.high hpos.le

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Mate
section

/-! # Generate addable, removable and matching optional corner record locations -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

variable {B : SmallCornersBits.Data k}
def addPort (k i : ℕ) := wordAt 0 (itemSpan k) i
def removePort (k j : ℕ) := addPort k (cap k+j)
def matePort (k i j : ℕ) :=
  addPort k (if j < i then j else if j+1 < cap k then j+1 else j)

theorem mate_port (i j : Slot k) :
    matePort k i.val j.val = addPort k (SmallProbability.skip i j).val := by
  unfold matePort SmallProbability.skip
  by_cases h : j < i
  · rw [if_pos h,if_pos (Fin.lt_def.mp h)]
  · rw [if_neg h,if_neg (mt Fin.lt_def.mpr h)]
    by_cases he : j.val+1 < cap k
    · rw [if_pos he,dif_pos he]
    · rw [if_neg he,dif_neg he]

theorem addPort_safe (i : Slot k) : Accepts (renderSpan k) (itemSpan k) (addPort k i.val) := by
  have h := bookRecords_safe 0 k i.val i.isLt
  rwa [Nat.zero_add] at h
theorem removePort_safe (j : Slot k) :
    Accepts (renderSpan k) (itemSpan k) (removePort k j.val) := by
  have h := wordAt_before 0 (renderCount k) (itemSpan k) (cap k+j.val)
    (Nat.add_lt_add_left j.isLt (cap k))
  rwa [Nat.zero_add] at h

theorem removePort_read (hb : AtBits v 0 (code (asBook B))) (j : Slot k) :
    Reads v (removePort k j.val) (code (B.2 j)) := by
  have ht := reads_packed_at (x:=asBook B) hb (Fin.natAdd (cap k) j)
  simp only [asBook,cornerRecords,Fin.append_right,Fin.val_natAdd] at ht
  exact ht

def termRows (n z k p i j : ℕ) :=
  factorRows n z k p (addPort k i) (removePort k j) (matePort k i j)
theorem term_safe (hz : z+2 ≤ n) (hn : renderSpan k ≤ n) (p : ℕ) (i j : Slot k) :
    Live n (factorFee k p) (termRows n z k p i.val j.val) := by
  rw [termRows,mate_port]
  exact factor_safe hz ((addPort_safe i).weaken hn) ((removePort_safe j).weaken hn)
    ((addPort_safe _).weaken hn) p
theorem term_run (hz : FixedPair v z) (hb : AtBits v 0 (code (asBook B))) (i j : Slot k)
    (h : Runs n (factorFee k p) (termRows n z k p i.val j.val) v) :
    Stores v (factorWord n k p) (SmallProbability.term p B i j) := by
  rw [termRows,mate_port] at h
  exact factor_run hz (bookRecords_read hb i) (removePort_read hb j) (bookRecords_read hb _) h

theorem addPort_fast (he : Fast e) : BinaryBank (fun q => addPort (e q)) :=
  fun {_} hi {_} hj => wordAt_fast (fast_const 0) (itemSpan_fast.comp he) hi hj
theorem removePort_fast (he : Fast e) : BinaryBank (fun q => removePort (e q)) :=
  fun {_} hi {_} hj => addPort_fast he (nplus (cap_fast.comp he) hi) hj
theorem matePort_fast (he : Fast e) (hi : Fast i₀) (hj : Fast j₀) :
    TableBits (fun q => matePort (e q) (i₀ q) (j₀ q)) := by
  intro t ht
  have h₁ := nplus hj (fast_const 1)
  have h₂ := A2TM.choose (p:=fun q => j₀ q+1 < cap (e q))
    (nat_lt.comp (h₁.pair (cap_fast.comp he))) h₁ hj
  exact addPort_fast he (A2TM.choose (p:=fun q => j₀ q < i₀ q) (nat_lt.comp (hj.pair hi)) hj h₂) ht
theorem termRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hi : Fast i₀) (hj : Fast j₀) :
    TableRows (fun q => termRows (l q) (f q) (e q) (g q) (i₀ q) (j₀ q)) :=
  fun {_} ht => factorRows_fast hl hf he hg
    (addPort_fast he hi) (removePort_fast he hj) (matePort_fast he hi hj) ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Accumulate
section

/-! # Multiply all branching factors while retaining the low-error directed truncation -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

variable {B : SmallCornersBits.Data k}
def productFee (k p : ℕ) := factorFee k p+truncateFee p
def productBase (k p j : ℕ) := renderSpan k+2+productFee k p*j
def productWord (k p j : ℕ) := truncateWord (productBase k p j+factorFee k p) p
def productPrev (k p j : ℕ) :=
  if j = 0 then powerWord (renderSpan k) p else productWord k p (j-1)
def productLayer (k p i j : ℕ) :=
  let b := productBase k p j
  concatAt (factorFee k p) (termRows b (renderSpan k) k p i (cap k-1-j))
    (truncateRows (b+factorFee k p) (renderSpan k) p (factorWord b k p) (productPrev k p j))
def productRows (k p i : ℕ) := tile (productFee k p) (productLayer k p i)

theorem productBase_next (k p j : ℕ) :
    productBase k p (j+1) = productBase k p j+factorFee k p+truncateFee p := by
  simp only [productBase,Nat.mul_succ,productFee,Nat.add_assoc]
theorem productPrev_next (k p j : ℕ) : productPrev k p (j+1) = productWord k p j := by
  rw [productPrev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
theorem productPrev_before (k p j : ℕ) : Accepts (productBase k p j) (p+1) (productPrev k p j) := by
  cases j with
  | zero =>
    rw [productPrev,if_pos rfl]
    exact power_safe (Nat.le_add_right _ _) _ _
  | succ j =>
    rw [productPrev_next,productBase_next]
    exact truncate_before _ _

theorem product_safe (p : ℕ) (i : Slot k) :
    Live (renderSpan k+2) (productFee k p*cap k) (productRows k p i.val) := by
  apply tile_safe
  intro j hj
  have hh : renderSpan k+2 ≤ productBase k p j := Nat.le_add_right _ _
  apply concat_safe (term_safe hh (by omega) p i ⟨cap k-1-j,by omega⟩)
  exact truncate_safe (show renderSpan k < productBase k p j+factorFee k p by omega)
    (factor_before _ _ _) ((productPrev_before _ _ _).weaken (Nat.le_add_right _ _))

theorem product_run (hz : FixedPair v (renderSpan k)) (hb : AtBits v 0 (code (asBook B)))
    (i : Slot k) (h : Runs (renderSpan k+2) (productFee k p*cap k) (productRows k p i.val) v)
    (j : ℕ) (hj : j ≤ cap k) :
    Stores v (productPrev k p j) (directedValue p B i j) := by
  induction j with
  | zero =>
    rw [productPrev,if_pos rfl,directed_zero]
    exact power_stores hz p _
  | succ j ih =>
    obtain ⟨hf,hg⟩ := concat_run (tile_run h j hj)
    rw [productPrev_next,directed_succ B i j hj]
    exact truncate_run hz (term_run hz hb i ⟨cap k-1-j,by omega⟩ hf) (ih (by omega)) hg

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score
section

/-! # Compute a score including explicit zero on every invalid addable entry -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

variable {B : SmallCornersBits.Data k}
def scoreWork (k p : ℕ) := 2+(productFee k p*cap k+4*(p+1))
def scoreWord (k p : ℕ) := moved (productBase k p (cap k))
def scoreRows (k p i : ℕ) :=
  concatAt 2 firstPair
    (concatAt (productFee k p*cap k) (productRows k p i)
      (moveRows (productBase k p (cap k)) (addPort k i 0)
        (productPrev k p (cap k)) (fun _ => renderSpan k)))

theorem score_before (k p : ℕ) : Accepts (renderSpan k+scoreWork k p) (p+1) (scoreWord k p) := by
  rw [scoreWork,← Nat.add_assoc,← Nat.add_assoc]
  exact moved_before _ _

theorem score_safe (p : ℕ) (i : Slot k) :
    Live (renderSpan k) (scoreWork k p) (scoreRows k p i.val) := by
  have hh : renderSpan k < productBase k p (cap k) :=
    (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le (Nat.le_add_right _ _)
  apply concat_safe (firstPair_safe _)
  apply concat_safe (product_safe p i)
  exact move_safe (productPrev_before _ _ _) (fun _ _ => hh)
    (((addPort_safe i) _ (item_flag k)).trans hh)

theorem score_run (hb : AtBits v 0 (code (asBook B))) (i : Slot k)
    (h : Runs (renderSpan k) (scoreWork k p) (scoreRows k p i.val) v) :
    Stores v (scoreWord k p) (directedScore p B i) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  have hz := firstPair_run hf
  have he := move_stores ht (product_run hz hb i hu (cap k) le_rfl) (zero_stores hz _)
  have hh : v (addPort k i.val 0) = (B.1 i).1 := (bookRecords_read hb i).parts.1 0
  rw [hh] at he
  exact he

theorem score_work (k p : ℕ) : scoreWork k p < 16*scorePrice k p := by
  have ht := factor_bound k p
  have hu := truncate_bound p
  have hp : productFee k p ≤ 2*(SmallProbability.termPrice k p+SmallProbability.multPrice p) := by
    unfold productFee;omega
  have hh := Nat.mul_le_mul_left (cap k) hp
  rw [scoreWork,Nat.mul_comm (productFee k p),scorePrice]
  ring_nf at hh ⊢
  omega

theorem score_length (k p : ℕ) : 12*scoreWork k p+(p+1) ≤ 192*scorePrice k p+(p+1) := by
  have ht := score_work k p
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score TM
section

/-! # Binary addressability of every intermediate multiplication and final score -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

theorem productFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => productFee (e q) (g q)) :=
  nplus (factorFee_fast he hg) (truncateFee_fast.comp hg)
theorem productBase_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => productBase (e q) (g q) (i q)) :=
  nplus (nplus (renderSpan_fast.comp he) (fast_const 2)) (nprod (productFee_fast he hg) hi)
theorem productWord_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => productWord (e q) (g q) (i q)) :=
  fun {_} hj => truncateWord_fast (nplus (productBase_fast he hg hi) (factorFee_fast he hg)) hg hj
theorem productPrev_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => productPrev (e q) (g q) (i q)) := by
  intro j hj
  simp only [productPrev,ite_apply]
  exact fast_if_eq (z:=0) hi (powerWord_fast (renderSpan_fast.comp he) hg hj)
    (productWord_fast he hg (nat_sub.comp (hi.pair (fast_const 1))) hj)
theorem productLayer_fast (he : Fast e) (hg : Fast g) (hi : Fast i₀) (hj : Fast j₀) :
    TableRows (fun q => productLayer (e q) (g q) (i₀ q) (j₀ q)) := by
  intro a ha
  have hz := renderSpan_fast.comp he
  have hb := productBase_fast he hg hj
  have hf := factorFee_fast he hg
  have hw := nat_sub.comp ((nat_sub.comp ((cap_fast.comp he).pair (fast_const 1))).pair hj)
  exact concat_fast hf (termRows_fast hb hz he hg hi hw)
    (truncateRows_fast (nplus hb hf) hz hg (factorWord_fast hb he hg) (productPrev_fast he hg hj)) ha

theorem productRows_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableRows (fun q => productRows (e q) (g q) (i q)) := by
  intro j hj
  apply tile_fast (productFee_fast he hg) hj
  intro a b ha hb
  exact productLayer_fast he hg hi ha hb
theorem scoreWork_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => scoreWork (e q) (g q)) :=
  nplus (fast_const 2) (nplus (nprod (productFee_fast he hg) (cap_fast.comp he))
    (nprod (fast_const 4) (nplus hg (fast_const 1))))
theorem scoreWord_fast (he : Fast e) (hg : Fast g) :
    TableBits (fun q => scoreWord (e q) (g q)) :=
  fun {_} hi => moved_fast (productBase_fast he hg (cap_fast.comp he)) hi
theorem scoreRows_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableRows (fun q => scoreRows (e q) (g q) (i q)) := by
  intro j hj
  have hc := cap_fast.comp he
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro a ha
  exact concat_fast (nprod (productFee_fast he hg) hc) (productRows_fast he hg hi)
    (move_fast (productBase_fast he hg hc) (addPort_fast he hi (fast_const 0))
      (productPrev_fast he hg hc) (fun {_} _ => renderSpan_fast.comp he)) ha

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packed Range
section

/-! # Combine one-output reversible writers over a common clean work register -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

open NandCompiler (ket)
variable {x : Bits n} {y : Fin k → BitVec w} {U : ℕ → Circuit N}
theorem single_toggle {s u : ℕ → Bool} {r : BitVec w}
    (h : BitXor b (code r) s u) :
    Toggled (b+0) (fun _ : Fin 1 => r.toFin) s u := by
  refine ⟨?_,by rw [Nat.one_mul];exact h.2⟩
  intro i j hj
  rw [wordAt,show i.val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt),
    Nat.mul_zero,Nat.add_zero]
  exact h.1 ⟨j,hj⟩

theorem packed_toggle {s u : ℕ → Bool}
    (h : RowChanges b k (fun i _ => (y i).toFin : Fin k → SparseLookup.Arr w 1) s u) :
    Toggled b (fun i => (y i).toFin) s u := by
  refine ⟨?_,by simpa only [Nat.one_mul] using h.2⟩
  intro i j hj
  have ht := h.1 i i.isLt 0 j hj
  simpa only [wordAt,Nat.one_mul,Fin.val_zero,Nat.mul_zero,Nat.add_zero,Nat.mul_comm i.val] using ht

theorem packed_range (ha : a+n ≤ b) (hb : b+k*w ≤ c)
    (h : ∀ i : Fin k, Transfer (U i.val) a (b+i.val*w) c t x (code (y i))) :
    Transfer (rowRange U k) a b c t x (code (Packed.mk y)) := by
  intro s hx hz
  have hh (i : Fin k) (q : Bits N) (hq : Keeps b (i.val*(1*w)) (observe s) (observe q)) :
      ∃ z, run (U i.val) (ket q) = ket z ∧
        Toggled (b+i.val*(1*w)) (fun _ : Fin 1 => (y i).toFin) (observe q) (observe z) := by
    have h₁ := at_preserved hx hq (Or.inl ha)
    have h₂ : b+i.val*(1*w) ≤ c := by
      rw [Nat.one_mul]
      exact (Nat.le_add_right _ _).trans (row_room hb i)
    obtain ⟨z,hu,ht⟩ := h i q h₁ (keeps_blank hq h₂ hz)
    rw [Nat.one_mul]
    exact ⟨z,hu,single_toggle ht⟩
  obtain ⟨u,hu,ht⟩ := rowRange_run (x:=(fun i _ => (y i).toFin : Fin k → SparseLookup.Arr w 1))
    (U:=U) s hh k le_rfl
  refine ⟨u,hu,xor_array (packed_toggle (y:=y) ht) ?_⟩
  intro z
  exact packed_read (x:=Packed.mk y) (y:=fun i => (y i).toFin) (fun _ _ => rfl)

theorem row_length_lower (U : ℕ → Circuit N) (h : ∀ j, 0 < (U j).length) (r : ℕ) :
    r ≤ (rowRange U r).length := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
    exact Nat.add_le_add ih (h r)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score Gate
section

/-! # One reusable score scratch area for the entire packed book -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

open NandCompiler (ket join zeros)
abbrev PackedScores (k p : ℕ) := Packed (cap k) (Word p)
def packedScores (p : ℕ) (y : PackedBook k) : PackedScores k p :=
  ⟨directedScore p (asLines y)⟩
def clippedSlot (k j : ℕ) : Slot k :=
  ⟨min j (cap k-1),by have : 0 < cap k := keyCount_pos true k;omega⟩
theorem clippedSlot_val (i : Slot k) : clippedSlot k i.val = i :=
  Fin.ext (min_eq_left (by omega))

def scoreSpan (k p : ℕ) := cap k*(p+1)
def scoreWidth (k p m w : ℕ) := renderSpan k+m+(scoreSpan k p+w)
def scoreDest (k p m j : ℕ) := renderSpan k+m+(clippedSlot k j).val*(p+1)

theorem score_room (h : 16*scorePrice k p ≤ w) (m j : ℕ) :
    Windows (scoreWidth k p m w) 0 (renderSpan k) (scoreDest k p m j) (p+1)
      (renderSpan k+m+scoreSpan k p) (scoreWork k p) := by
  have ht := (score_work k p).trans_le h
  have hp : 2 ≤ scoreWork k p := Nat.le_add_right _ _
  have hu : scoreDest k p m j+(p+1) ≤ renderSpan k+m+scoreSpan k p :=
    row_room le_rfl (clippedSlot k j)
  unfold scoreWidth
  exact ⟨Nat.succ_pos p,Or.inl (by unfold scoreDest;omega),by omega,hu,by omega,by omega⟩

def scoreCircuit (h : 16*scorePrice k p ≤ w) (m j : ℕ) :=
  windowEmit (score_room h m j) (score_safe p (clippedSlot k j)) (score_before k p)
def scoreGate (h : 16*scorePrice k p ≤ w) (m : ℕ) := rowRange (scoreCircuit h m) (cap k)

theorem scoreCircuit_fee (h : 16*scorePrice k p ≤ w) (m j : ℕ) :
    0 < (scoreCircuit h m j).length ∧ (scoreCircuit h m j).length ≤ 192*scorePrice k p+(p+1) := by
  have ht := window_cost (score_room h m j) (score_safe p (clippedSlot k j)) (score_before k p)
  exact ⟨(Nat.succ_pos _).trans_le ht.1,ht.2.trans (score_length _ _)⟩

theorem scoreGate_fee (h : 16*scorePrice k p ≤ w) (m : ℕ) :
    cap k ≤ (scoreGate h m).length ∧ (scoreGate h m).length ≤ cap k*(192*scorePrice k p+(p+1)) :=
  ⟨row_length_lower _ (fun j => (scoreCircuit_fee h m j).1) _,
    rowRange_fee (k:=cap k) (U:=scoreCircuit h m) (fun i => (scoreCircuit_fee h m i.val).2) _ le_rfl⟩

theorem scoreCircuit_run (h : 16*scorePrice k p ≤ w) (m : ℕ) (B : SmallCornersBits.Data k)
    (i : Slot k) :
    Transfer (scoreCircuit h m i.val) 0 (renderSpan k+m+i.val*(p+1))
      (renderSpan k+m+scoreSpan k p) (scoreWork k p)
      (code (asBook B)) (code (directedScore p B i)) := by
  have he : renderSpan k+m+i.val*(p+1) = scoreDest k p m i.val := by
    rw [scoreDest,clippedSlot_val]
  rw [he]
  apply window_transfer
  intro v hb hr
  rw [clippedSlot_val] at hr
  exact stores_code.mp (score_run hb i hr)

theorem scoreGate_run (h : 16*scorePrice k p ≤ w) (m : ℕ) (B : SmallCornersBits.Data k) :
    Transfer (scoreGate h m) 0 (renderSpan k+m) (renderSpan k+m+scoreSpan k p) (scoreWork k p)
      (code (asBook B)) (code (Packed.mk (directedScore p B))) :=
  packed_range (U:=scoreCircuit h m) (show 0+renderSpan k ≤ renderSpan k+m by omega) le_rfl (scoreCircuit_run h m B)

theorem scoreGate_load (h : 16*scorePrice k p ≤ w) (m : ℕ) :
    Loads (packedScores (k:=k) p) m w (scoreGate h m) := by
  intro x y
  obtain ⟨B,rfl⟩ := (bookEquiv k).surjective x
  change run _ (ket (join (join (code (asBook B)) y) (zeros (scoreSpan k p+w)))) =
    ket (join (join (code (asBook B)) y)
      (join (code (packedScores p (asBook B))) (zeros w)))
  rw [packedScores,book_left]
  let z := join (code (asBook B)) y
  have hz := all_input (m:=scoreSpan k p) (t:=w) z
  obtain ⟨u,hu,ht⟩ := scoreGate_run h m B _ (at_join.mp hz.1).1
    (blank_weaken hz.2.2 ((score_work k p).le.trans h))
  exact hu.trans (congrArg ket (all_output (n:=renderSpan k+m) (m:=scoreSpan k p)
    (t:=w) (x:=z) ht.2 (xor_load ht hz.2.1)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score Print
section

/-! # Print every row of the table with a shared work register and no enumeration advice -/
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

open SmallGrowth (Slot)
open SmallCornersBits (cap Item book)
open SmallProbability (Word scorePrice)
open LabelConversion (digits Packed)
variable {p : ℕ} {A : ℕ → ℕ} {U : ℕ → ℕ → ℕ} {r i₀ j₀ : ℕ → ℕ}

variable {L P M W J : ℕ → ℕ}

theorem clippedSlot_fast (hl : Fast L) (hj : Fast J) :
    Fast (fun q => (clippedSlot (L q) (J q)).val) :=
  min_binary hj (nat_sub.comp ((cap_fast.comp hl).pair (fast_const 1)))
theorem scoreSpan_fast (hl : Fast L) (hp : Fast P) : Fast (fun q => scoreSpan (L q) (P q)) :=
  nprod (cap_fast.comp hl) (nplus hp (fast_const 1))
theorem scoreWidth_fast (hl : Fast L) (hp : Fast P) (hm : Fast M) (hw : Fast W) :
    Fast (fun q => scoreWidth (L q) (P q) (M q) (W q)) :=
  nplus (nplus (renderSpan_fast.comp hl) hm) (nplus (scoreSpan_fast hl hp) hw)
theorem scoreDest_fast (hl : Fast L) (hp : Fast P) (hm : Fast M) (hj : Fast J) :
    Fast (fun q => scoreDest (L q) (P q) (M q) (J q)) :=
  nplus (nplus (renderSpan_fast.comp hl) hm) (nprod (clippedSlot_fast hl hj) (nplus hp (fast_const 1)))

theorem indexed_score_fast (hl : Fast L) (hp : Fast P) (hj : Fast J) :
    Fast (fun q : ℕ => scoreRows (L q.unpair.1) (P q.unpair.1)
      (clippedSlot (L q.unpair.1) (J q.unpair.1)).val q.unpair.2) :=
  scoreRows_fast (hl.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)
    ((clippedSlot_fast hl hj).comp TMPair.unpair.fst) TMPair.unpair.snd

theorem indexed_scoreBit (hl : Fast L) (hp : Fast P) :
    Fast (fun q : ℕ => scoreWord (L q.unpair.1) (P q.unpair.1)
      (min q.unpair.2 (P q.unpair.1 + 1 - 1))) :=
  scoreWord_fast (hl.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)
    (min_binary TMPair.unpair.snd (nat_sub.comp
      ((nplus (hp.comp TMPair.unpair.fst) (fast_const 1)).pair (fast_const 1))))

theorem scoreCore_print {D C : ℕ → ℕ} (hl : Fast L) (hp : Fast P) (hw : Fast W) (hj : Fast J)
    (hd : Fast D) (hc : Fast C)
    (h : ∀ q, Windows (W q) 0 (renderSpan (L q)) (D q) (P q+1) (C q) (scoreWork (L q) (P q))) :
    Uniform parameters W (fun q => windowEmit (h q) (score_safe (P q) (clippedSlot (L q) (J q)))
      (score_before (L q) (P q))) := by
  have hf := nplus hp (fast_const 1)
  exact window_print (w:=W) (l:=fun _ => 0) (d:=fun q => renderSpan (L q)) (e:=D)
    (f:=fun q => P q+1) (g:=C) (u:=fun q => scoreWork (L q) (P q))
    (R:=fun q => scoreRows (L q) (P q) (clippedSlot (L q) (J q)).val)
    (O:=fun q => scoreWord (L q) (P q))
    hw (fast_const 0) (renderSpan_fast.comp hl) hd hf hc (scoreWork_fast hl hp)
    (indexed_score_fast hl hp hj)
    (indexed_scoreBit hl hp)
    h (fun q => score_safe (P q) (clippedSlot (L q) (J q)))
    (fun q => score_before (L q) (P q))

theorem scoreCircuit_print (hl : Fast L) (hp : Fast P) (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (h : ∀ q, 16*scorePrice (L q) (P q) ≤ W q) :
    Uniform parameters (fun q => scoreWidth (L q) (P q) (M q) (W q))
      (fun q => scoreCircuit (h q) (M q) (J q)) :=
  scoreCore_print hl hp (scoreWidth_fast hl hp hm hw) hj (scoreDest_fast hl hp hm hj)
    (nplus (nplus (renderSpan_fast.comp hl) hm) (scoreSpan_fast hl hp))
    (fun q => score_room (h q) (M q) (J q))

theorem scoreGate_print (hl : Fast L) (hp : Fast P) (hm : Fast M) (hw : Fast W)
    (h : ∀ q, 16*scorePrice (L q) (P q) ≤ W q) :
    Uniform parameters (fun q => scoreWidth (L q) (P q) (M q) (W q))
      (fun q => scoreGate (h q) (M q)) := by
  apply uniform_range (fun q => scoreCircuit (h q) (M q)) (scoreWidth_fast hl hp hm hw)
    (cap_fast.comp hl) (fun q => (scoreGate_fee (h q) (M q)).1)
  have hu := TMPair.unpair.fst
  exact scoreCircuit_print (hl.comp hu) (hp.comp hu) (hm.comp hu) (hw.comp hu)
    TMPair.unpair.snd (fun q => h q.unpair.1)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Columns
section

/-! # Packed table control for the two nested compute, prepare and erase stages -/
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

open BitCircuit (code width)
open SmallValid (label label_injective)
open SmallCornersBits (cap book)
open SmallProbability (scorePrice prob)
open SmallPrepare (precision Addr)
open Tableaux (Shape FourierLabel)
open COneCost (Column)
open SmallColumn (space labelSpace labelCost ideal tableCost)
variable {L : ℕ} {K P W : ℕ → ℕ}

def packedSpace (k L : ℕ) := scoreSpan k (precision L)+scoreBank k L
def packedLabelSpace (k L : ℕ) := renderSpan k+labelBank k L
def driverWidth (k L : ℕ) := scoreSpan k (precision L)+addrWidth k+driverRoom k L
def packedBookWidth (k L : ℕ) := renderSpan k+addrWidth k+packedSpace k L
def packedLabelWidth (k L : ℕ) := inputCount k+packedLabelSpace k L
abbrev PackedDriver (k L : ℕ) := Circuit (driverWidth k L)

theorem packed_space (k L : ℕ) : packedSpace k L = space k L := by
  rw [space,SmallCost.scores_width]
  rfl
theorem packed_label_space (k L : ℕ) : packedLabelSpace k L = labelSpace k L :=
  congrArg (fun z => z+labelBank k L) (width_render k).symm
theorem packed_fits (k L : ℕ) : packedSpace k L ≤ labelBank k L := by
  rw [packed_space]
  exact le_max_right _ _
theorem scores_fit (k L : ℕ) : 16*scorePrice k (precision L) ≤ scoreBank k L := le_max_left _ _
theorem book_fit (k L : ℕ) : SmallRows.diagramRoom k ≤ labelBank k L :=
  ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)).trans (le_max_left _ _)
def tableOf (L : ℕ) (s : Shape k) := packedScores (precision L) (asBook (book s))
def PackedDrives (k L : ℕ) (T : PackedDriver k L) :=
  T.length ≤ driverRoom k L ∧ ∃ f : Shape k → Addr (cap k) → ℂ,
    Column (tableOf L) f (driverRoom k L) T ∧ ShapeError k L f

def packedBookColumn (T : PackedDriver k L) : Circuit (packedBookWidth k L) :=
  useTable (renderSpan k) (addrWidth k) (scoreSpan k (precision L))
    (show driverRoom k L ≤ scoreBank k L from le_max_right _ _)
    (scoreGate (scores_fit k L) (addrWidth k)) T

def packedLabelColumn (hk : 0 < k) (T : PackedDriver k L) : Circuit (packedLabelWidth k L) :=
  useTable (labelBits k) (addrWidth k) (renderSpan k) (packed_fits k L)
    (bookGate hk (addrWidth k) (book_fit k L)) (packedBookColumn T)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Columns Run
section

/-! # Explicit preparation lengths within the paper's original charges -/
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

open BitCircuit (code width)
open SmallValid (label label_injective)
open SmallCornersBits (cap book)
open SmallProbability (scorePrice prob)
open SmallPrepare (precision Addr)
open Tableaux (Shape FourierLabel)
open COneCost (Column)
open SmallColumn (space labelSpace labelCost ideal tableCost)
variable {L : ℕ} {K P W : ℕ → ℕ}

variable {T : PackedDriver k L}
theorem packedBookColumn_fee (hc : T.length ≤ driverRoom k L) :
    (packedBookColumn T).length ≤ SmallColumn.cost k L :=
  (useTable_length (n:=renderSpan k) (m:=addrWidth k) (b:=scoreSpan k (precision L))
    (show driverRoom k L ≤ scoreBank k L from le_max_right _ _)
    (scoreGate (scores_fit k L) (addrWidth k)) T).le.trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (scoreGate_fee (scores_fit k L) (addrWidth k)).2) hc)

theorem packedLabelColumn_fee (hk : 0 < k) (hc : (packedBookColumn T).length ≤ SmallColumn.cost k L) :
    (packedLabelColumn hk T).length ≤ labelCost k L :=
  (useTable_length (n:=labelBits k) (m:=addrWidth k) (b:=renderSpan k)
    (packed_fits k L) (bookGate hk (addrWidth k) (book_fit k L)) (packedBookColumn T)).le.trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2
      ((bookGate_fee hk (addrWidth k) (book_fit k L)).trans (Nat.le_add_left _ _))) hc)

theorem packedLabel_fits (hn : SmallGrowth.room k L ≤ N) : packedLabelWidth k L ≤ N := by
  rw [packedLabelWidth,packed_label_space]
  exact column_fits hn

def packedAddress (hk : 0 < k) (hn : SmallGrowth.room k L ≤ N) (T : PackedDriver k L) :=
  widen (packedLabel_fits hn) (packedLabelColumn hk T)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Columns TM
section

/-! # Uniform generation of the reversible score/diagram preparation surrounding its driver -/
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

open BitCircuit (code width)
open SmallValid (label label_injective)
open SmallCornersBits (cap book)
open SmallProbability (scorePrice prob)
open SmallPrepare (precision Addr)
open Tableaux (Shape FourierLabel)
open COneCost (Column)
open SmallColumn (space labelSpace labelCost ideal tableCost)
variable {L : ℕ} {K P W : ℕ → ℕ}

variable {T : ∀ q, PackedDriver (K q) (P q)}

theorem driverWidth_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun q => driverWidth (K q) (P q)) :=
  nplus (nplus (scoreSpan_fast hk (address_precision_fast.comp hp)) (slot_width_fast.comp hk))
    (prepare_price_fast (cap_fast.comp hk) hp)
theorem packedSpace_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun q => packedSpace (K q) (P q)) :=
  nplus (scoreSpan_fast hk (address_precision_fast.comp hp)) (scoreBank_fast hk hp)
theorem packedLabelWidth_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun q => packedLabelWidth (K q) (P q)) :=
  nplus (input_width_fast.comp hk) (nplus (renderSpan_fast.comp hk) (labelBank_fast hk hp))

theorem packedBookColumn_print (hk : Fast K) (hp : Fast P)
    (ht : Uniform parameters (fun q => driverWidth (K q) (P q)) T) :
    Uniform parameters (fun q => packedBookWidth (K q) (P q)) (fun q => packedBookColumn (T q)) := by
  have hd := address_precision_fast.comp hp
  have ha := slot_width_fast.comp hk
  have hh := scoreBank_fast hk hp
  have hu := scoreGate_print hk hd ha hh (fun q => scores_fit (K q) (P q))
  exact uniform_useTable (renderSpan_fast.comp hk) ha (scoreSpan_fast hk hd) hh
    (fun q => show driverRoom (K q) (P q) ≤ scoreBank (K q) (P q) from le_max_right _ _) hu ht

theorem packedLabelColumn_print (hk : Fast K) (hp : Fast P) (h : ∀ q, 0 < K q)
    (ht : Uniform parameters (fun q => driverWidth (K q) (P q)) T) :
    Uniform parameters (fun q => packedLabelWidth (K q) (P q))
      (fun q => packedLabelColumn (h q) (T q)) := by
  have ha := slot_width_fast.comp hk
  have hh := labelBank_fast hk hp
  have hu := bookGate_print hk ha hh h (fun q => book_fit (K q) (P q))
  exact uniform_useTable (labelBits_fast.comp hk) ha (renderSpan_fast.comp hk) hh
    (fun q => packed_fits (K q) (P q)) hu (packedBookColumn_print hk hp ht)

theorem packedAddress_print (hk : Fast K) (hp : Fast P) (hw : Fast W) (h : ∀ q, 0 < K q)
    (hn : ∀ q, SmallGrowth.room (K q) (P q) ≤ W q)
    (ht : Uniform parameters (fun q => driverWidth (K q) (P q)) T) :
    Uniform parameters W (fun q => packedAddress (h q) (hn q) (T q)) :=
  widen_uniform (packedLabelColumn_print hk hp h ht) hw (fun q => packedLabel_fits (hn q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prepare
section

/-! # The two packed tables prepare the coherent column on the actual old path pair -/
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

open BitCircuit (code width)
open SmallValid (label label_injective)
open SmallCornersBits (cap book)
open SmallProbability (scorePrice prob)
open SmallPrepare (precision Addr)
open Tableaux (Shape FourierLabel)
open COneCost (Column)
open SmallColumn (space labelSpace labelCost ideal tableCost)
variable {L : ℕ} {K P W : ℕ → ℕ}

variable {T : PackedDriver k L}

theorem tableOf_value (s : Shape k) :
    (tableOf L s).data = directedScore (precision L) (book s) := by
  rw [tableOf,packedScores,book_left]
theorem tableOf_estimate (s : Shape k) :
    SmallPrepare.Estimate (L:=L) (tableOf L s).data (prob s) := by
  rw [tableOf_value]
  exact directed_estimate s

theorem packedBookColumn_run (h : PackedDrives k L T) :
    (packedBookColumn T).length ≤ SmallColumn.cost k L ∧
      ∃ f : Shape k → Addr (cap k) → ℂ,
        Column (fun s => asBook (book s)) f (packedSpace k L) (packedBookColumn T) ∧ ShapeError k L f := by
  obtain ⟨hc,f,hf,ef⟩ := h
  exact ⟨packedBookColumn_fee hc,f,
    useTable_column (a:=fun s : Shape k => asBook (book s))
      (g:=packedScores (k:=k) (precision L)) (f:=f)
      (show driverRoom k L ≤ scoreBank k L from le_max_right _ _)
      (scoreGate_load (scores_fit k L) (addrWidth k)) hf,ef⟩

theorem packedLabelColumn_run (hk : 0 < k) (h : PackedDrives k L T) :
    (packedLabelColumn hk T).length ≤ labelCost k L ∧
      ∃ f : FourierLabel k → Addr (cap k) → ℂ,
        Column label f (packedLabelSpace k L) (packedLabelColumn hk T) ∧
          ∀ x, ∑ z, ‖f x z - ideal x z‖^2 ≤ (SmallGrowth.loss k L)^2 := by
  obtain ⟨hc,f,hf,ef⟩ := packedBookColumn_run h
  have hu : Column (fun x : FourierLabel k => packedTable hk (label x))
      (fun x => f x.1) (packedSpace k L) (packedBookColumn T) := by
    intro x
    simp only [packedTable,SmallGrowth.table,label,SmallRows.diagram_path]
    exact hf x.1
  exact ⟨packedLabelColumn_fee hk hc,fun x => f x.1,
    useTable_column (a:=label (k:=k)) (g:=packedTable hk) (f:=fun x => f x.1)
      (packed_fits k L) (bookGate_load hk (addrWidth k) (book_fit k L)) hu,fun x => ef x.1⟩

theorem packed_pass {a : ℕ} (hn : inputCount k+a ≤ N)
    (hi : labelBits k ≤ N) (hm : inputCount k ≤ N)
    {D : Circuit (inputCount k+a)}
    (hd : D.length ≤ labelCost k L ∧
      ∃ f : FourierLabel k → Addr (cap k) → ℂ,
        Column label f a D ∧ ∀ x, ∑ z, ‖f x z - ideal x z‖^2 ≤ (SmallGrowth.loss k L)^2) :
    InitialPass k L hi hm (widen hn D) := by
  obtain ⟨hc,f,hf,ef⟩ := hd
  refine ⟨(widen_length hn D).le.trans hc,fun z => ?_⟩
  unfold SmallYoung.input SmallGrowth.intermediate
  exact coherent_column label_injective (SmallGrowth.loss_nonneg k L)
    (g:=ideal) hf ef hn (WithLp.toLp 2 z)

theorem packedAddress_pass (hk : 0 < k) (hn : SmallGrowth.room k L ≤ N) (h : PackedDrives k L T) :
    InitialPass k L (SmallGrowth.fits hn).1 (SmallGrowth.fits hn).2.1 (packedAddress hk hn T) :=
  packed_pass (a:=packedLabelSpace k L) (D:=packedLabelColumn hk T)
    (packedLabel_fits hn) _ _ (packedLabelColumn_run hk h)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Unary
section

/-! # Spend output length on a unary precision index while preserving the original input tape -/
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

open SmallCycleControl (bits)
variable {W : ℕ → ℕ} {C : ∀ q, Circuit (W q)} {f : ℕ → ℕ}

theorem uniform_generated_index (hC : Uniform parameters W C)
    (hf : Writes (charge parameters (fun q => C (f q))) (query parameters)
      (fun q => code (f q.1))) :
    Uniform parameters (fun q => W (f q)) (fun q => C (f q)) := by
  let D := fun q => C (f q)
  obtain ⟨S,hS,hu⟩ := SKInput.input C hC
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (parse D)
  have hc : ∀ q : ℕ × ℕ, (C (f q.1)).length ≤ charge parameters D q :=
    fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hr := TMRequestTable.row (params:=parameters) (C:=C)
    (i:=fun q : ℕ × ℕ => f q.1) (p:=Prod.snd) S hu hf hp hc
  apply (uniform_iff parameters D).mpr
  refine ⟨_,hr,?_⟩
  intro q
  obtain ⟨ts,ht,he⟩ := slot_stream (S (f q.1)) q.2
  rw [hS] at ht
  exact ⟨ts,ht,congrArg (fun z => unsigned (W (f q.1)) ++ z) he⟩

def unaryIndex (f : ℕ → ℕ) (q : ℕ) := Nat.pair q (2^f q)
def unaryValue (z : ℕ) := bits z.unpair.2 - 1
theorem unaryValue_small : Small unaryValue :=
  (bits_small.comp TMPair.unpair.snd).sub (Small.const 1)

theorem unaryIndex_left (f : ℕ → ℕ) (q : ℕ) : (unaryIndex f q).unpair.1 = q := by
  rw [unaryIndex,Nat.unpair_pair]
theorem unaryIndex_right (f : ℕ → ℕ) (q : ℕ) : unaryValue (unaryIndex f q) = f q := by
  rw [unaryValue,unaryIndex,Nat.unpair_pair]
  change Nat.clog 2 (2^f q+1)-1=f q
  have hi : 2^f q+1 ≤ 2^(f q+1) := by rw [pow_succ];have := Nat.two_pow_pos (f q);omega
  have hh : f q < Nat.clog 2 (2^f q+1) := by
    by_contra! he
    have h := (Nat.le_pow_clog (by decide : 1 < 2) (2^f q+1)).trans
      (Nat.pow_le_pow_right (by decide) he)
    omega
  have := Nat.clog_le_of_le_pow hi
  omega

theorem unaryIndex_print (hf : Fast f) (h : ∀ q, f q ≤ (C q).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (unaryIndex f q.1)) := by
  have hu := unary_budget C hf h
  have hx := (A2TMSqrt.power (Small.of_fast (fast_id (α:=Ix)))).apply
    (u:=fun q : ℕ × ℕ => Ix.mk (f q.1)) hu
  have he := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => q.1)
    (g:=fun q => 2^f q.1) (binary_k C) hx
  exact TMPair.pair.apply (u:=fun q : ℕ × ℕ => (q.1,2^f q.1)) he

theorem uniform_unary {w : ℕ → ℕ → ℕ} {B : ∀ q p, Circuit (w q p)}
    (hf : Fast f) (h : ∀ q, f q ≤ (B q (f q)).length)
    (hu : Uniform parameters (fun z => w z.unpair.1 (unaryValue z))
      (fun z => B z.unpair.1 (unaryValue z))) :
    Uniform parameters (fun q => w q (f q)) (fun q => B q (f q)) := by
  have hl : ∀ q, f q ≤ (B (unaryIndex f q).unpair.1 (unaryValue (unaryIndex f q))).length := by
    intro q
    rw [unaryIndex_left,unaryIndex_right]
    exact h q
  have ht := uniform_generated_index (f:=unaryIndex f) hu (unaryIndex_print hf hl)
  have hh : (fun q => ((unaryIndex f q).unpair.1,unaryValue (unaryIndex f q))) =
      (fun q => (q,f q)) := by
    funext q
    rw [unaryIndex_left,unaryIndex_right]
  let P (r : ℕ → ℕ × ℕ) := Uniform parameters (fun z => w (r z).1 (r z).2)
    (fun z => B (r z).1 (r z).2)
  exact Eq.mp (congrArg P hh) ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coefficients
section

/-! # Evaluate rescaled arctangent coefficient integers exactly and reduce modulo a word width -/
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

open EffectiveLibraryBinary (nat_cast positive posPart)
open ElementarySeries (arcLength arcPoly)
open ElementaryFunctions (rescale)
variable {P : ℕ → Polynomial ℝ}
def coefficientAt (w d p q : ℕ) (P : Polynomial ℝ) (i : ℕ) :=
  BitVec.ofInt (2*precision w d p q+4) ⌊P.coeff i * 2^(precision w d p q)⌋

theorem intWord_fast {x : ℕ → ℤ} (he : Small e) (hx : Fast x) :
    Fast (fun a => (BitVec.ofInt (e a) (x a)).toNat) := by
  have hi := nat_cast.comp (A2TMSqrt.power he)
  have hh := TMDiv.int_mod.comp (hx.pair hi)
  have ht (z : ℤ) : z.toNat = EffectiveLibraryBinary.posPart z := by unfold EffectiveLibraryBinary.posPart;split <;> omega
  simp only [BitVec.toNat_ofInt,ht]
  exact positive.comp hh

theorem coefficientAt_fast (he : Small e) (hg : Small g) (hp : Small p₀) (hq : Small q₀)
    (hP : Coeffs P) (hi : Small i) :
    Fast (fun a => (coefficientAt (e a) (g a) (p₀ a) (q₀ a) (P a) (i a)).toNat) := by
  have hb := he.precision hg hp hq
  exact intWord_fast (((Small.const 2).mul hb).add (Small.const 4))
    (((hP.get fast_id hi).mul (Exact.two.pow hb)).floor)

def arcDegree (p : ℕ) := arcLength (p+1) 4*2+2
def arcShape (p : ℕ) := rescale p (arcPoly (p+1) 4)
def arcConstant (w p j : ℕ) :=
  (coefficientAt w (arcDegree p) (p+1) 1 (arcShape p) (arcDegree p-1-j)).toNat

theorem arcDegree_small (hp : Small p₀) : Small (fun a => arcDegree (p₀ a)) :=
  ((((hp.add (Small.const 1)).arc_length (Small.const 4)).mul (Small.const 2)).add (Small.const 2))
theorem arcShape_exact (hp : Small p₀) : Coeffs (fun a => arcShape (p₀ a)) :=
  (A2TM.arctangent (hp.add (Small.const 1)) (Small.const 4)).rescaled hp
theorem arcConstant_fast (he : Small e) (hp : Small p₀) :
    TableBits (fun a => arcConstant (e a) (p₀ a)) := by
  intro j hj
  have hd := arcDegree_small hp
  have hi := small_of_cap
    (nat_sub.comp ((nat_sub.comp (hd.binary.pair (fast_const 1))).pair hj))
    hd (fun _ => Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
  exact coefficientAt_fast he hd (hp.add (Small.const 1)) (Small.const 1) (arcShape_exact hp) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Horner
section

/-! # Horner evaluation agrees with the formal polynomial quantization modulo the working width -/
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

open Finset (range)
def suffixValue (F : ℕ → BitVec w) (x : BitVec w) (d j : ℕ) :=
  ∑ i ∈ range j, F (d-j+i) * x^i

theorem suffix_zero (F : ℕ → BitVec w) (x : BitVec w) (d : ℕ) :
    suffixValue F x d 0 = 0 := by
  simp [suffixValue]
theorem suffix_next (F : ℕ → BitVec w) (x : BitVec w) {j : ℕ} (hj : j < d) :
    suffixValue F x d (j+1) = suffixValue F x d j * x + F (d-1-j) := by
  unfold suffixValue
  rw [Finset.sum_range_succ',pow_zero,mul_one,Nat.add_zero,show d-(j+1)=d-1-j by omega,
    Finset.sum_mul]
  apply congrArg (· + F (d-1-j))
  apply Finset.sum_congr rfl
  intro i hi
  rw [show d-1-j+(i+1) = d-j+i by omega,pow_succ,mul_assoc]

theorem suffix_value (w d p q : ℕ) (P : Polynomial ℝ) (x : BitVec w) :
    suffixValue (coefficientAt w d p q P) (x.signExtend (2*precision w d p q+4)) d d =
      evaluate w d p q P x := by
  let u := 2*precision w d p q+4
  simp only [suffixValue,Nat.sub_self,Nat.zero_add]
  change _ = ((∑ i ∈ range d, ⌊P.coeff i * 2^(precision w d p q)⌋ * x.toInt^i : ℤ) : BitVec u)
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Int.cast_mul,Int.cast_pow]
  rfl

theorem fixed_stores (hz : FixedPair v z) (x : BitVec w) : Stores v (fixedWord z x.toNat) x :=
  stores_nat.mpr (fixedWord_run hz _ _)

def hornerStep (w : ℕ) := mulFee w+sumFee w
def hornerFee (w d : ℕ) := hornerStep w*d
def hornerBase (n w j : ℕ) := n+hornerStep w*j
def hornerWord (n w j : ℕ) := sumWord (hornerBase n w j+mulFee w)
def hornerPrev (n z w j : ℕ) := if j=0 then (fun _ => z) else hornerWord n w (j-1)
def hornerRows (n z w : ℕ) (X A : ℕ → ℕ) :=
  tile (hornerStep w) (fun j =>
    let b := hornerBase n w j
    concatAt (mulFee w) (mulRows b z w (hornerPrev n z w j) X)
      (sumRows (b+mulFee w) (mulWord b w) (fixedWord z (A j))))

theorem hornerPrev_next (n z w j : ℕ) :
    hornerPrev n z w (j+1) = hornerWord n w j := by
  rw [hornerPrev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]

theorem horner_before (hz : z < n) (w d : ℕ) :
    Accepts (n+hornerFee w d) w (hornerPrev n z w d) := by
  cases d with
  | zero =>
    rw [hornerPrev,if_pos rfl]
    exact fun _ _ => hz.trans_le (Nat.le_add_right _ _)
  | succ j =>
    rw [hornerPrev_next,hornerFee,Nat.mul_succ,← Nat.add_assoc]
    change Accepts (hornerBase n w j+(mulFee w+sumFee w)) w _
    rw [← Nat.add_assoc]
    exact sum_before _ _

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Keep
section

/-! Signed support clipping after the fixed-point Horner evaluation. The two
comparisons use two guard bits even when the mathematical support extends
beyond the signed input register. The upper endpoint is excluded. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section

namespace FourierSchur.DiscreteGaussianPrint
open SmallUniform EffectiveLibraryBits
open A2TM (Small)
open EffectiveLibraryBinary (nat_cast int_neg)
open ElementaryPolynomial (evaluate)
open DiscreteGaussianArithmetic (prec entries entries_small scaled kept radius_fast)
open DiscreteGaussianError (radius Within)

variable {n z w c b p : ℕ} {u : ℕ → Bool} {X H : ℕ → ℕ} {x : BitVec w}

def keepRad (w c : ℕ) := min (radius c : ℤ) (2^w)

theorem keepRad_fit (w c : ℕ) : |keepRad w c| < 2^(w+2-1) := by
  rw [abs_of_nonneg (by unfold keepRad; positivity : 0 ≤ keepRad w c)]
  exact (min_le_right (radius c : ℤ) (2^w)).trans_lt
    (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem keepRad_iff (c : ℕ) (x : BitVec w) :
    Within c x.toInt ↔ ¬ x.toInt < -keepRad w c ∧ x.toInt < keepRad w c := by
  have hi : x.toInt < 2^w := BitVec.toInt_lt.trans_le
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlo := (abs_le.mp (ElementaryBits.abs_word x)).1
  rw [not_lt]
  unfold Within keepRad
  rcases le_total (radius c : ℤ) (2^w) with hr | hr
  · rw [min_eq_left hr]
  · rw [min_eq_right hr]
    exact iff_of_true ⟨by omega,by omega⟩ ⟨hlo,hi⟩

def keepCount (w c p : ℕ) :=
  let d := 2*prec w c p+4
  sltFee (w+2)+(sltFee (w+2)+(4*d+4*d))

def keepWord (n w c p : ℕ) :=
  moved (n+sltFee (w+2)+sltFee (w+2)+4*(2*prec w c p+4))

def keepRows (n z w c p : ℕ) (X H : ℕ → ℕ) :=
  let a := n+sltFee (w+2)
  let m := a+sltFee (w+2)
  let d := 2*prec w c p+4
  let lo := (BitVec.ofInt (w+2) (-keepRad w c)).toNat
  let hi := (BitVec.ofInt (w+2) (keepRad w c)).toNat
  concatAt (sltFee (w+2)) (sltRows n (w+2) (signHigh w X) (fixedWord z lo))
    (concatAt (sltFee (w+2)) (sltRows a (w+2) (signHigh w X) (fixedWord z hi))
      (concatAt (4*d) (moveRows m (sltAddr a (w+2)) H (fun _ => z))
        (moveRows (m+4*d) (sltAddr n (w+2)) (fun _ => z) (moved m))))

theorem keep_before (n w c p : ℕ) :
    Accepts (n+keepCount w c p) (2*prec w c p+4) (keepWord n w c p) := by
  simp only [keepCount,← Nat.add_assoc]
  exact moved_before _ _

theorem keep_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X)
    (hh : Accepts n (2*prec w c p+4) H) :
    Live n (keepCount w c p) (keepRows n z w c p X H) := by
  let a := n+sltFee (w+2)
  let m := a+sltFee (w+2)
  let d := 2*prec w c p+4
  have ha : n ≤ a := Nat.le_add_right ..
  have hm : a ≤ m := Nat.le_add_right ..
  have ht : m ≤ m+4*d := Nat.le_add_right ..
  have h₀ : Accepts m d (fun _ => z) := fun _ _ =>
    (show z < n by omega).trans_le (ha.trans hm)
  have hs := signHigh_safe hw hx (w+2)
  have hlo := fixedWord_safe z (BitVec.ofInt (w+2) (-keepRad w c)).toNat (w+2)
  have hhi := fixedWord_safe z (BitVec.ofInt (w+2) (keepRad w c)).toNat (w+2)
  apply concat_safe (slt_safe (by omega) hs (hlo.weaken hz))
  apply concat_safe (slt_safe (by omega) (hs.weaken ha) (hhi.weaken (hz.trans ha)))
  exact concat_safe (move_safe (hh.weaken (ha.trans hm)) h₀ (slt_before a (w+2)))
    (move_safe (h₀.weaken ht) (moved_before m d)
      ((slt_before n (w+2)).trans_le (hm.trans ht)))

theorem keep_select {d : ℕ} (c : ℕ) (x : BitVec w) (a : BitVec d) :
    (if decide (Within c x.toInt) then a else 0) =
      (if decide (x.toInt < -keepRad w c) then 0
        else if decide (x.toInt < keepRad w c) then a else 0) := by
  by_cases h₁ : x.toInt < -keepRad w c
  · have hn : ¬ Within c x.toInt := fun h => ((keepRad_iff c x).mp h).1 h₁
    simp [h₁,hn]
  · by_cases h₂ : x.toInt < keepRad w c
    · have hy := (keepRad_iff c x).mpr ⟨h₁,h₂⟩
      simp [h₁,h₂,hy]
    · have hn : ¬ Within c x.toInt := fun h => h₂ ((keepRad_iff c x).mp h).2
      simp [h₁,h₂,hn]

theorem keep_run (hw : 0 < w) (hz : FixedPair u z) (hx : Stores u X x)
    (hh : Stores u H (evaluate w (entries c) p 2 (scaled c b p) x))
    (h : Runs n (keepCount w c p) (keepRows n z w c p X H) u) :
    Stores u (keepWord n w c p) (kept c b p x) := by
  obtain ⟨hl,ha⟩ := concat_run h
  obtain ⟨hr,hm⟩ := concat_run ha
  obtain ⟨hi,ho⟩ := concat_run hm
  have hs := signHigh_stores hw hx (w+2)
  have hlo := slt_run (by omega) hs (fixed_stores hz (BitVec.ofInt (w+2) (-keepRad w c))) hl
  have hhi := slt_run (by omega) hs (fixed_stores hz (BitVec.ofInt (w+2) (keepRad w c))) hr
  have hf := keepRad_fit w c
  rw [BitVec.toInt_signExtend_of_le (by omega),
    ElementaryBits.exact_cast (by omega) (show |-keepRad w c| < _ by rw [abs_neg]; exact hf)] at hlo
  rw [BitVec.toInt_signExtend_of_le (by omega),ElementaryBits.exact_cast (by omega) hf] at hhi
  have h₀ := zero_stores hz (2*prec w c p+4)
  have hu := move_stores ho h₀ (move_stores hi hh h₀)
  rw [hlo,hhi] at hu
  exact Eq.mpr (congrArg (Stores u (keepWord n w c p))
    (keep_select c x (evaluate w (entries c) p 2 (scaled c b p) x))) hu

variable {l f e g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

theorem keepRad_fast (he : Small e) (hg : Small g) :
    Fast (fun q => keepRad (e q) (g q)) := by
  have h := nat_cast.comp (min_binary (radius_fast hg) (A2TMSqrt.power he))
  simpa only [keepRad,Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat] using h

theorem keepSpan_fast (he : Small e) (hg : Small g) (hi : Small i) :
    Fast (fun q => 4*(2*prec (e q) (g q) (i q)+4)) :=
  nprod (fast_const 4)
    (nplus (nprod (fast_const 2) (he.precision (entries_small hg) hi (Small.const 2)).binary)
      (fast_const 4))

theorem keepCount_fast (he : Small e) (hg : Small g) (hi : Small i) :
    Fast (fun q => keepCount (e q) (g q) (i q)) := by
  have ht := sltFee_fast (nplus he.binary (fast_const 2))
  have hu := keepSpan_fast he hg hi
  exact nplus ht (nplus ht (nplus hu hu))

theorem keepWord_fast (hl : Fast l) (he : Small e) (hg : Small g) (hi : Small i) :
    TableBits (fun q => keepWord (l q) (e q) (g q) (i q)) := by
  have ht := sltFee_fast (nplus he.binary (fast_const 2))
  exact fun {_} hj => moved_fast (nplus (nplus (nplus hl ht) ht) (keepSpan_fast he hg hi)) hj

theorem keepRows_fast (hl : Fast l) (hf : Fast f) (he : Small e) (hg : Small g)
    (hi : Small i) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => keepRows (l q) (f q) (e q) (g q) (i q) (S q) (T q)) := by
  have hw := he.add (Small.const 2)
  have hc := sltFee_fast hw.binary
  have hd := keepSpan_fast he hg hi
  have ha := nplus hl hc
  have hm := nplus ha hc
  have hr := keepRad_fast he hg
  have hx : TableBits (fun q => signHigh (e q) (S q)) := signHigh_fast he.binary hs
  have h₀ : TableBits (fun q _ => f q) := fun {_} _ => hf
  have hu : TableBits (fun q => moved (l q+sltFee (e q+2)+sltFee (e q+2))) :=
    fun {_} hj => moved_fast hm hj
  intro j hj
  apply concat_fast hc (sltRows_fast hl hw.binary hx
    (fixedWord_fast hf (intWord_fast hw (int_neg.comp hr)))) _ hj
  intro k hk
  apply concat_fast hc (sltRows_fast ha hw.binary hx
    (fixedWord_fast hf (intWord_fast hw hr))) _ hk
  intro r h
  exact concat_fast hd
    (move_fast hm (sltAddr_fast ha hw.binary) ht h₀)
    (move_fast (nplus hm hd) (sltAddr_fast hl hw.binary) h₀ hu) h

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Horner TM
section

/-! # A binary machine for the signed fixed-point Horner circuit and its cost -/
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

variable {A : ℕ → ℕ} {x : BitVec w}
theorem horner_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (A : ℕ → ℕ) (d : ℕ) :
    Live n (hornerFee w d) (hornerRows n z w X A) := by
  apply tile_safe
  intro j hj
  have hh : n ≤ hornerBase n w j := Nat.le_add_right _ _
  apply concat_safe (mul_safe ((show z < n by omega).trans_le hh) (horner_before (by omega) w j)
    (hx.weaken hh))
  exact sum_safe (mul_before _ _) ((fixedWord_safe z (A j) w).weaken
    ((hz.trans hh).trans (Nat.le_add_right _ _)))

theorem horner_run (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (hornerFee w d) (hornerRows n z w X A) v)
    (ha : ∀ i < d, A i = (F (d-1-i)).toNat) (j : ℕ) (hj : j ≤ d) :
    Stores v (hornerPrev n z w j) (suffixValue F x d j) := by
  induction j with
  | zero =>
    rw [hornerPrev,if_pos rfl,suffix_zero]
    exact zero_stores hz _
  | succ i ih =>
    obtain ⟨hf,hg⟩ := concat_run (tile_run h i hj)
    rw [ha i hj] at hg
    rw [hornerPrev_next,suffix_next F x hj]
    exact sum_run (mul_run hz (ih (by omega)) hx hf) (fixed_stores hz _) hg

theorem hornerStep_fast (he : Fast e) : Fast (fun q => hornerStep (e q)) :=
  nplus (mulFee_fast he) (sumFee_fast he)
theorem hornerFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => hornerFee (e q) (g q)) := nprod (hornerStep_fast he) hg
theorem hornerBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => hornerBase (l q) (e q) (i q)) :=
  nplus hl (nprod (hornerStep_fast he) hi)
theorem hornerWord_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => hornerWord (l q) (e q) (i q)) :=
  fun {_} hj => sumWord_fast (nplus (hornerBase_fast hl he hi) (mulFee_fast he)) hj
theorem hornerPrev_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => hornerPrev (l q) (f q) (e q) (i q)) := by
  intro j hj
  simp only [hornerPrev,ite_apply]
  exact fast_if_eq (z:=0) hi hf (hornerWord_fast hl he (nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem hornerRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => hornerRows (l q) (f q) (e q) (S q) (T q)) := by
  intro i hi
  apply tile_fast (hornerStep_fast he) hi
  intro j k hj hk
  have hb := hornerBase_fast hl he hj
  exact concat_fast (mulFee_fast he)
    (mulRows_fast hb hf he (hornerPrev_fast hl hf he hj) hs)
    (sumRows_fast (nplus hb (mulFee_fast he)) (mulWord_fast hb he) (fixedWord_fast hf (ht hj))) hk

theorem horner_step (w : ℕ) : hornerStep w ≤ IntegerGates.wordCost w := by
  unfold hornerStep mulFee mulStep sumFee IntegerGates.wordCost
  ring_nf
  omega

theorem horner_bound (w d p q : ℕ) :
    hornerFee (2*precision w d p q+4) d ≤ gates w d p q := by
  have ht := Nat.mul_le_mul_right d (horner_step (2*precision w d p q+4))
  unfold hornerFee gates
  dsimp only
  ring_nf at ht ⊢
  omega

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Horner
section

/-! The Gaussian coefficient machine supplies every constant in decreasing
degree order. The NAND program retains the full signed fixed-point result,
including all bits subsequently inspected by the threshold comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.DiscreteGaussianPrint
open A2TM EffectiveLibraryBits SmallUniform
open EffectiveLibraryBinary (nat_sub)
open ElementaryPolynomial (evaluate gates)
open DiscreteGaussianArithmetic (entries entries_small prec scaled scaled_coeffs)

def evalConstant (w c b p j : ℕ) :=
  (coefficientAt w (entries c) p 2 (scaled c b p) (entries c-1-j)).toNat

def evalCount (w c p : ℕ) := hornerFee (2*prec w c p+4) (entries c)

def evalWord (n z w c p : ℕ) := hornerPrev n z (2*prec w c p+4) (entries c)

def evalRows (n z w c b p : ℕ) (X : ℕ → ℕ) :=
  hornerRows n z (2*prec w c p+4) (signHigh w X) (evalConstant w c b p)

section
variable {n z w c b p : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool} {x : BitVec w}

theorem eval_before (hz : z < n) (w c p : ℕ) :
    Accepts (n+evalCount w c p) (2*prec w c p+4) (evalWord n z w c p) :=
  horner_before hz _ _

theorem eval_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (c b p : ℕ) :
    Live n (evalCount w c p) (evalRows n z w c b p X) :=
  horner_safe hz (signHigh_safe hw hx _) _ _

theorem eval_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (evalCount w c p) (evalRows n z w c b p X) v) :
    Stores v (evalWord n z w c p) (evaluate w (entries c) p 2 (scaled c b p) x) := by
  rw [← suffix_value]
  exact horner_run (F:=coefficientAt w (entries c) p 2 (scaled c b p))
    hz (signHigh_stores hw hx (2*prec w c p+4)) h (fun _ _ => rfl) (entries c) le_rfl

theorem eval_bound (w c p : ℕ) :
    evalCount w c p ≤ gates w (entries c) p 2 := horner_bound w (entries c) p 2

end

section
variable {n z w c b p : ℕ → ℕ} {X : ℕ → ℕ → ℕ}

theorem evalConstant_fast (hw : Small w) (hc : Small c) (hb : Small b) (hp : Small p) :
    TableBits (fun q => evalConstant (w q) (c q) (b q) (p q)) := by
  intro j hj
  have hd := entries_small hc
  have hi := small_of_cap
    (nat_sub.comp ((nat_sub.comp (hd.binary.pair (fast_const 1))).pair hj))
    hd (fun _ => Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
  exact coefficientAt_fast hw hd hp (Small.const 2) (scaled_coeffs hc hb hp) hi

theorem evalWidth_small (hw : Small w) (hc : Small c) (hp : Small p) :
    Small (fun q => 2*prec (w q) (c q) (p q)+4) :=
  ((Small.const 2).mul (hw.precision (entries_small hc) hp (Small.const 2))).add (Small.const 4)

theorem evalCount_fast (hw : Small w) (hc : Small c) (hp : Small p) :
    Fast (fun q => evalCount (w q) (c q) (p q)) :=
  hornerFee_fast (evalWidth_small hw hc hp).binary (entries_small hc).binary

theorem evalWord_fast (hn : Fast n) (hz : Fast z) (hw : Small w) (hc : Small c) (hp : Small p) :
    TableBits (fun q => evalWord (n q) (z q) (w q) (c q) (p q)) :=
  hornerPrev_fast hn hz (evalWidth_small hw hc hp).binary (entries_small hc).binary

theorem evalRows_fast (hn : Fast n) (hz : Fast z) (hw : Small w) (hc : Small c) (hb : Small b)
    (hp : Small p) (hx : TableBits X) :
    TableRows (fun q => evalRows (n q) (z q) (w q) (c q) (b q) (p q) (X q)) :=
  fun {_} hi => hornerRows_fast hn hz (evalWidth_small hw hc hp).binary
    (signHigh_fast hw.binary hx) (evalConstant_fast hw hc hb hp) hi

end
end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Arc
section

/-! # Fixed precision arctangent on the full radius required by the rotation -/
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

theorem shorten_stores {b r : ℕ} (hb : r ≤ b) {x : W b} (hx : Stores v X x) :
    Stores v (beyond (b-r) X) (shorten b r x) := by
  intro i hi
  rw [shorten,ElementaryBits.floor_shift,← BitVec.toInt_sshiftRight]
  change v (beyond (b-r) X i) =
    ((x.sshiftRight (b-r)).signExtend (2*r+4)).getLsbD i
  have ht : i < 2*b+4 := by omega
  have hu : b-r+i < 2*b+4 := by omega
  rw [BitVec.getLsbD_signExtend,decide_eq_true hi,Bool.true_and,if_pos ht,
    BitVec.getLsbD_sshiftRight,decide_eq_false (Nat.not_le.mpr ht),Bool.not_false,
    Bool.true_and,if_pos hu]
  exact hx _ hu

def arcScale (w p : ℕ) := precision w (arcDegree p) (p+1) 1
def arcWidth (w p : ℕ) := 2*arcScale w p+4
def arcEval (p : ℕ) (x : BitVec w) : W (p+1+1) :=
  shorten (arcScale w p) (p+1+1) (evaluate w (arcDegree p) (p+1) 1 (arcShape p) x)

theorem arcScale_le (w p : ℕ) : p+1+1 ≤ arcScale w p := by
  unfold arcScale precision
  omega

theorem arcEval_error (p : ℕ) (x : BitVec w) (h : |ElementaryFunctions.input p x| ≤ (↑(4:ℕ):ℝ)) :
    |val (arcEval p x)-Real.arctan (ElementaryFunctions.input p x)| ≤ ((2:ℝ)^p)⁻¹ := by
  have ht : |Real.arctan (ElementaryFunctions.input p x)| ≤ 2^1 := by
    have hh := Real.arctan_mem_Ioo (ElementaryFunctions.input p x)
    rw [abs_le,pow_one]
    constructor <;> linarith [hh.1,hh.2,Real.pi_le_four]
  have hu : (arcShape p).natDegree < arcDegree p :=
    (ElementaryFunctions.rescale_degree _ _).trans_lt (degree_arc _ _)
  exact shorten_error (arcScale_le w p) ht (ElementaryPolynomial.eval_error (p+1) 1 hu x ht (by
    rw [arcShape,ElementaryFunctions.rescale_value]
    exact arc_error (p+1) 4 h))

def arcFee (w p : ℕ) := hornerFee (arcWidth w p) (arcDegree p)
def arcWord (n z w p : ℕ) :=
  beyond (arcScale w p-(p+1+1)) (hornerPrev n z (arcWidth w p) (arcDegree p))
def arcRows (n z w p : ℕ) (X : ℕ → ℕ) :=
  hornerRows n z (arcWidth w p) (signHigh w X) (arcConstant w p)

theorem arc_before (hz : z < n) (w p : ℕ) :
    Accepts (n+arcFee w p) (2*(p+1+1)+4) (arcWord n z w p) := by
  apply beyond_safe (horner_before hz _ _)
  have := arcScale_le w p
  unfold arcWidth
  omega

theorem arc_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (p : ℕ) :
    Live n (arcFee w p) (arcRows n z w p X) :=
  horner_safe hz (signHigh_safe hw hx _) _ _

theorem arc_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (arcFee w p) (arcRows n z w p X) v) :
    Stores v (arcWord n z w p) (arcEval p x) := by
  have ht := horner_run (F:=coefficientAt w (arcDegree p) (p+1) 1 (arcShape p))
    hz (signHigh_stores hw hx (arcWidth w p)) h (fun _ _ => rfl) (arcDegree p) le_rfl
  have hu := suffix_value w (arcDegree p) (p+1) 1 (arcShape p) x
  unfold arcWidth arcScale at ht
  rw [hu] at ht
  exact shorten_stores (arcScale_le w p) ht

theorem arc_bound (w p : ℕ) : arcFee w p ≤ boundedCost w p (p+1) 4 (arcDegree p) 1 := by
  have ht := horner_bound w (arcDegree p) (p+1) 1
  unfold arcFee arcWidth arcScale boundedCost
  omega

end FourierSchur.SmallUniform

end
end
