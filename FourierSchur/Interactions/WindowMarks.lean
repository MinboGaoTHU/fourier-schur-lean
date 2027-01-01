import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.Uniformity.AssemblyTM
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.PulseGeneration.Flag
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Uniformity.Program
import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.CircuitPrimitives.SmallUniformBoost
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.AlphabetCircuits.Generators

-- Interaction Layer Window Marks
section

/-! The complete marking program for a capacity layer. Sorting by key and
then by original site frames five segmented sweeps: one for the first
index, two for the exclusive positions, and two for the total counts.
All five use the same adjacent-key comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform EffectiveLibraryBits A2TM
open QueryScan (bits Input perm pair before freq here)
open QueryCapacityPack (Seq)
open QueryKey (keyBits)
open BitCircuit (code)

def pBase (n m a : ℕ) := n+edgeCount m a
def lBase (n m a : ℕ) := pBase n m a+walkCount m (bits m)
def rBase (n m a : ℕ) := lBase n m a+tallyCount m
def retBase (n m a : ℕ) := rBase n m a+tallyCount m
def sweepCount (m a : ℕ) :=
  edgeCount m a + (walkCount m (bits m) + (tallyCount m + (tallyCount m + returnCount m)))

def sweepRows (n z m a : ℕ) (K J : DataBank) (X : ℕ → ℕ) :=
  let p := pBase n m a
  let l := lBase n m a
  let r := rBase n m a
  let c := edgeCut n z a
  let d := backCut n z m a
  concatAt (edgeCount m a) (edgeRows n a K X)
    (concatAt (walkCount m (bits m)) (namesRows p z m c J)
      (concatAt (tallyCount m) (tallyRows l z m c d (flipSide n a))
        (concatAt (tallyCount m) (tallyRows r z m c d X)
          (returnRows (retBase n m a) z m J X (excl p (bits m))
            (excl l (bits m)) (excl r (bits m)) (totals l m) (totals r m)))))

def sweepBank (n z m a : ℕ) (J : DataBank) (X : ℕ → ℕ) :=
  let p := pBase n m a
  let l := lBase n m a
  let r := rBase n m a
  returnBank (retBase n m a) z m J X (excl p (bits m))
    (excl l (bits m)) (excl r (bits m)) (totals l m) (totals r m)

section
variable {n z m a : ℕ} {K J : DataBank} {X : ℕ → ℕ} {v : ℕ → Bool}

theorem sweep_correct_addresses (hz : z+2 ≤ n) (hk : Available n m a K)
    (hj : Available n m (SmallValid.bits (m+1)) J) (hx : ∀ i<m, X i < n) :
    Live n (sweepCount m a) (sweepRows n z m a K J X) ∧
    Available (n+sweepCount m a) m (markWidth m) (sweepBank n z m a J X) := by
  have hp : n ≤ pBase n m a := Nat.le_add_right _ _
  have hl : pBase n m a ≤ lBase n m a := Nat.le_add_right _ _
  have hr : lBase n m a ≤ rBase n m a := Nat.le_add_right _ _
  have ht : rBase n m a ≤ retBase n m a := Nat.le_add_right _ _
  have hpr := hl.trans hr
  have hpt := hpr.trans ht
  have hnt := hp.trans hpt
  obtain ⟨hc,hd,hf⟩ := edge_before hz m a
  have h₁ := names_safe (hz.trans hp) hc (J:=J) (fun i hi => (hj i hi).weaken hp)
  have h₂ := tally_safe (m:=m) (C:=edgeCut n z a) (D:=backCut n z m a) (B:=flipSide n a)
    (hz.trans (hp.trans hl))
    (fun i hi => (hc i hi).trans_le hl) (fun i hi => (hd i hi).trans_le hl)
    (fun i hi => (hf i hi).trans_le hl)
  have h₃ := tally_safe (m:=m) (C:=edgeCut n z a) (D:=backCut n z m a) (B:=X)
    (hz.trans (hp.trans hpr))
    (fun i hi => (hc i hi).trans_le hpr) (fun i hi => (hd i hi).trans_le hpr)
    (fun i hi => (hx i hi).trans_le (hp.trans hpr))
  have hJ : Available (retBase n m a) m (SmallValid.bits (m+1)) J :=
    fun i hi => (hj i hi).weaken hnt
  have hX (i : ℕ) (hi : i<m) := (hx i hi).trans_le hnt
  have hP : Available (retBase n m a) m (bits m) (excl (pBase n m a) (bits m)) :=
    fun i hi => ((walk_before (pBase n m a) m (bits m)).1 i hi).weaken (hr.trans ht)
  have hL : Available (retBase n m a) m (bits m) (excl (lBase n m a) (bits m)) :=
    fun i hi => ((tally_before (lBase n m a) m).1 i hi).weaken ht
  have hF : Available (retBase n m a) m (bits m) (totals (lBase n m a) m) :=
    fun i hi => ((tally_before (lBase n m a) m).2 i hi).weaken ht
  obtain ⟨hR,hG⟩ := tally_before (rBase n m a) m
  have h₄ := return_safe (hz.trans hnt) hJ hX hP hL hR hF hG
  constructor
  · exact concat_safe (edge_safe hk hx) (concat_safe h₁ (concat_safe h₂ (concat_safe h₃ h₄)))
  · have he : n+sweepCount m a = retBase n m a+returnCount m := by
      unfold sweepCount retBase rBase lBase pBase
      simp only [Nat.add_assoc]
    rw [he]
    exact return_before (hz.trans hnt) hJ hX hP hL hR hF hG

theorem sweep_run (q : Input m a) (hz : FixedPair v z)
    (hk : ∀ i : Fin m, Encodes v a (K i.val) (here q i).val)
    (hj : ∀ i : Fin m, Encodes v (SmallValid.bits (m+1)) (J i.val) (perm q i).val)
    (hx : ∀ i : Fin m, v (X i.val) = (q (perm q i)).2)
    (h : Runs n (sweepCount m a) (sweepRows n z m a K J X) v) (i : Fin m) :
    Reads v (sweepBank n z m a J X i.val) (code (QueryScan.marks q i)) := by
  obtain ⟨he,h⟩ := concat_run h
  obtain ⟨hp,h⟩ := concat_run h
  obtain ⟨hl,h⟩ := concat_run h
  obtain ⟨hr,ht⟩ := concat_run h
  obtain ⟨hc,hd,hs,hb,hf⟩ := edge_run q hz hk hx he
  have hL := tally_run q false hz hc hd hs hb (B:=flipSide n a)
    (fun j => by rw [hf j]; cases (q (perm q j)).2 <;> rfl) hl
  have hR := tally_run q true hz hc hd hs hb (B:=X)
    (fun j => by rw [hx j]; cases (q (perm q j)).2 <;> rfl) hr
  exact return_run q hz hj hx (names_run q hz hc hs hj hp)
    (fun j => (hL j).1) (fun j => (hR j).1)
    (fun j => (hL j).2) (fun j => (hR j).2) ht i

end

section
variable {n z m a : ℕ → ℕ} {K J : ℕ → DataBank} {X : ℕ → ℕ → ℕ}

theorem pBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => pBase (n q) (m q) (a q)) :=
  nplus hn (edgeCount_fast hm ha)

theorem lBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => lBase (n q) (m q) (a q)) :=
  nplus (pBase_fast hn hm ha) (walkCount_fast hm (scanBits_fast hm))

theorem rBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => rBase (n q) (m q) (a q)) :=
  nplus (lBase_fast hn hm ha) (tallyCount_fast hm)

theorem retBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => retBase (n q) (m q) (a q)) :=
  nplus (rBase_fast hn hm ha) (tallyCount_fast hm)

theorem sweepCount_fast (hm : Fast m) (ha : Fast a) :
    Fast (fun q => sweepCount (m q) (a q)) :=
  nplus (edgeCount_fast hm ha) (nplus (walkCount_fast hm (scanBits_fast hm))
    (nplus (tallyCount_fast hm) (nplus (tallyCount_fast hm) (returnCount_fast hm))))

set_option maxHeartbeats 1200000 in
theorem sweepRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (ha : Fast a)
    (hk : BinaryBank K) (hj : BinaryBank J) (hx : TableBits X) :
    TableRows (fun q => sweepRows (n q) (z q) (m q) (a q) (K q) (J q) (X q)) := by
  have hp := pBase_fast hn hm ha
  have hl := lBase_fast hn hm ha
  have hr := rBase_fast hn hm ha
  let C := fun q => edgeCut (n q) (z q) (a q)
  let D := fun q => backCut (n q) (z q) (m q) (a q)
  have hc : TableBits C := edgeCut_fast hn hz ha
  have hd : TableBits D := backCut_fast hn hz hm ha
  have hw := scanBits_fast hm
  intro i hi
  apply concat_fast (edgeCount_fast hm ha) (edgeRows_fast hn ha hk hx) _ hi
  intro j hj'
  apply concat_fast (walkCount_fast hm hw) (namesRows_fast (C:=C) (J:=J) hp hz hm hc hj) _ hj'
  intro k hk'
  apply concat_fast (tallyCount_fast hm) (tallyRows_fast (C:=C) (D:=D) hl hz hm hc hd (flipSide_fast hn ha)) _ hk'
  intro l hll
  exact concat_fast (tallyCount_fast hm) (tallyRows_fast (C:=C) (D:=D) (B:=X) hr hz hm hc hd hx)
    (returnRows_fast (retBase_fast hn hm ha) hz hm hj hx (excl_fast hp hw)
      (excl_fast hl hw) (excl_fast hr hw) (totals_fast hl hm) (totals_fast hr hm)) hll

theorem sweepBank_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (ha : Fast a)
    (hj : BinaryBank J) (hx : TableBits X) :
    BinaryBank (fun q => sweepBank (n q) (z q) (m q) (a q) (J q) (X q)) := by
  have hl := lBase_fast hn hm ha
  have hr := rBase_fast hn hm ha
  have hw := scanBits_fast hm
  intro i hi j hj'
  exact returnBank_fast (retBase_fast hn hm ha) hz hm hj hx (excl_fast (pBase_fast hn hm ha) hw)
    (excl_fast hl hw) (excl_fast hr hw) (totals_fast hl hm) (totals_fast hr hm) hi hj'

end

def marksBase (m d k : ℕ) := inputSize m d + routeCount m d k
def marksCount (m d k : ℕ) := routeCount m d k + sweepCount m (keyBits m d)
def firstSide (A : DataBank) (i : ℕ) := A i 0
def marksRows (m d k a u b : ℕ) :=
  let Y := routeBank m d k b
  concatAt (routeCount m d k) (routeRows m d k a u b)
    (sweepRows (marksBase m d k) (inputSize m d) m (keyBits m d)
      (keyBank 1 m Y) (placeBank 1 Y) (firstSide Y))
def marksBank (m d k _a _u b : ℕ) :=
  let Y := routeBank m d k b
  sweepBank (marksBase m d k) (inputSize m d) m (keyBits m d) (placeBank 1 Y) (firstSide Y)

theorem marks_positive (m d k : ℕ) : 0 < marksCount m d k := by
  unfold marksCount routeCount encodeCount
  omega

theorem marks_layout (m d k b : ℕ) :
    let n := marksBase m d k
    let Y := routeBank m d k b
    inputSize m d + 2 ≤ n ∧ Available n m (keyBits m d) (keyBank 1 m Y) ∧
    Available n m (SmallValid.bits (m+1)) (placeBank 1 Y) ∧
    ∀ i<m, firstSide Y i < n := by
  intro n Y
  have ha : Available n m (scanWidth m (keyBits m d)) Y := by
    unfold n marksBase routeCount
    rw [← Nat.add_assoc]
    exact scan_before (encode_before _ _ _ _ _)
  have hj (i : ℕ) (hi : i<m) :
      Accepts n (SmallValid.bits (m+1)+keyBits m d) (placeBank 1 Y i) :=
    beyond_safe (ha i hi) (Nat.le_succ _)
  refine ⟨by unfold n marksBase routeCount encodeCount; omega,?_,?_,?_⟩
  · exact fun i hi => (split_safe (hj i hi)).2
  · exact fun i hi => (split_safe (hj i hi)).1
  · exact fun i hi => ha i hi 0 (Nat.succ_pos _)

theorem marks_safe (m d k a u b : ℕ) :
    Live (inputSize m d) (marksCount m d k) (marksRows m d k a u b) := by
  obtain ⟨hz,hk,hj,hx⟩ := marks_layout m d k b
  exact concat_safe (route_safe _ _ _ _ _ _) (sweep_correct_addresses hz hk hj hx).1

theorem marks_before (m d k a u b : ℕ) :
    Available (inputSize m d + marksCount m d k) m (markWidth m) (marksBank m d k a u b) := by
  obtain ⟨hz,hk,hj,hx⟩ := marks_layout m d k b
  rw [marksCount,← Nat.add_assoc]
  exact (sweep_correct_addresses hz hk hj hx).2

theorem marks_read {S : Type} [Fintype S] [DecidableEq S] {m d : ℕ}
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) {v : ℕ → Bool} :
    let a := siteCode e r
    let u := boolCode e (QueryKey.live r)
    let b := boolCode e (QueryKey.side r)
    AtBits v 0 (code (LabelConversion.Packed.mk x)) →
    Runs (inputSize m d) (marksCount m d k) (marksRows m d k a u b) v →
    FixedPair v (inputSize m d) ∧
    ∀ i : Fin m, Reads v (marksBank m d k a u b i.val)
      (code (QueryScan.marks (QueryKey.encode e r k x) i)) := by
  intro a u b hp hr
  let q := QueryKey.encode e r k x
  let P := LabelConversion.Packed.mk x
  obtain ⟨ht,hu⟩ := concat_run hr
  obtain ⟨he,hs⟩ := concat_run ht
  have hz := firstPair_run (concat_run he).1
  have hq : ∀ i : Fin m, Reads v (routeInput m d k b i.val) (code (q i)) :=
    encode_run (n:=inputSize m d) (k:=k) (X:=keyWires d) (A:=siteID m a)
      (U:=siteBool u) (B:=siteBool b) e r x (siteID_eq e r) (siteBool_eq e (QueryKey.live r))
      (siteBool_eq e (QueryKey.side r)) (fun i => reads_packed_at (x:=P) hp i) he
  have hf := scan_fields q hq hs
  exact ⟨hz,sweep_run q (n:=marksBase m d k) (K:=keyBank 1 m (routeBank m d k b))
    (J:=placeBank 1 (routeBank m d k b)) (X:=firstSide (routeBank m d k b))
    hz (fun i => (hf i).2.2) (fun i => (hf i).2.1)
    (fun i => (hf i).1) hu⟩

theorem marks_run {S : Type} [Fintype S] [DecidableEq S] {m d : ℕ}
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    let a := siteCode e r
    let u := boolCode e (QueryKey.live r)
    let b := boolCode e (QueryKey.side r)
    ∃ v, (∀ i : Fin (inputSize m d), code (LabelConversion.Packed.mk x) i = v i.val) ∧
      Runs (inputSize m d) (marksCount m d k) (marksRows m d k a u b) v ∧
      v (inputSize m d) = false ∧
      ∀ i : Fin m, Reads v (marksBank m d k a u b i.val)
        (code (QueryScan.marks (QueryKey.encode e r k x) i)) := by
  intro a u b
  let P := LabelConversion.Packed.mk x
  let V (i : ℕ) := if h : i < inputSize m d then code P ⟨i,h⟩ else false
  obtain ⟨v,hv,hr⟩ := execute (marks_safe m d k a u b) V
  have hx (i : Fin (inputSize m d)) : code P i = v i.val := by
    rw [hv _ i.isLt, show V i.val = code P i from dif_pos i.isLt]
  have hp : AtBits v 0 (code P) := by
    intro j
    rw [Nat.zero_add]
    exact (hx j).symm
  obtain ⟨hz,ho⟩ := marks_read e r x k hp hr
  exact ⟨v,hx,hr,hz.1,ho⟩

section
variable {m d k a u b : ℕ → ℕ} {Y : ℕ → DataBank}

theorem marksCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => marksCount (m q) (d q) (k q)) :=
  nplus (routeCount_fast hm hd hk) (sweepCount_fast hm (keyBits_fast hm hd))

theorem routed_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    BinaryBank (fun q => routeBank (m q) (d q) (k q) (b q)) :=
  scanBank_fast (nplus (inputSize_fast hm hd) (encodeCount_fast hm hd hk)) hm
    (keyBits_fast hm hd) (routeInput_fast hm hd hk hb)

theorem placeIndex_fast (hy : BinaryBank Y) :
    BinaryBank (fun q => placeBank 1 (Y q)) :=
  fun {_} hi => beyond_fast (fast_const 1) (hy hi)

theorem firstSide_fast (hy : BinaryBank Y) :
    TableBits (fun q => firstSide (Y q)) := fun {_} hi => hy hi (fast_const 0)

theorem marksRows_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    TableRows (fun q => marksRows (m q) (d q) (k q) (a q) (u q) (b q)) := by
  have hs := routeCount_fast hm hd hk
  let Y := fun q => routeBank (m q) (d q) (k q) (b q)
  have hY : BinaryBank Y := routed_fast hm hd hk hb
  have hj : BinaryBank (fun q => placeBank 1 (routeBank (m q) (d q) (k q) (b q))) :=
    placeIndex_fast (Y:=Y) hY
  have hK : BinaryBank (fun q => keyBank 1 (m q) (routeBank (m q) (d q) (k q) (b q))) :=
    fun {_} hi => beyond_fast (clog_fast.comp (nplus hm (fast_const 1))) (hj hi)
  intro i hi
  exact concat_fast hs (routeRows_fast hm hd hk ha hu hb)
    (sweepRows_fast (K:=fun q => keyBank 1 (m q) (Y q)) (J:=fun q => placeBank 1 (Y q))
      (nplus (inputSize_fast hm hd) hs) (inputSize_fast hm hd) hm
      (keyBits_fast hm hd) hK hj (firstSide_fast (Y:=Y) hY)) hi

theorem marksBank_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (_ha : Fast a) (_hu : Fast u) (hb : Fast b) :
    BinaryBank (fun q => marksBank (m q) (d q) (k q) (a q) (u q) (b q)) := by
  let Y := fun q => routeBank (m q) (d q) (k q) (b q)
  have hY : BinaryBank Y := routed_fast hm hd hk hb
  intro i hi j hj'
  exact sweepBank_fast (nplus (inputSize_fast hm hd) (routeCount_fast hm hd hk))
    (inputSize_fast hm hd) hm (keyBits_fast hm hd) (placeIndex_fast (Y:=Y) hY) (firstSide_fast (Y:=Y) hY) hi hj'

end

theorem sweep_count (m a : ℕ) :
    sweepCount m a = m*(7*a+2 + 5*(13*bits m+1)) + returnCount m := by
  unfold sweepCount edgeCount tallyCount walkCount walkStep sumFee
  ring

theorem marks_bound {m d k : ℕ} (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    marksCount m d k ≤ m*(10000*QueryKey.size m d^3) := by
  let L := QueryKey.size m d
  have hl : 1 ≤ L := by unfold L QueryKey.size; omega
  have hl₃ : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have hx := QueryKey.keyBits_le m d
  have hb : SmallValid.bits m ≤ L :=
    (Nat.clog_mono_right 2 (show m ≤ m+1 by omega)).trans (by unfold L QueryKey.size; omega)
  have hw : scanWidth m (keyBits m d) ≤ 5*L := by
    unfold scanWidth packedSize SmallValid.bits L QueryKey.size
    unfold QueryKey.size at hx
    omega
  have ha : bits m+1 ≤ L := by
    have h : Nat.clog 2 (2*m+1) ≤ Nat.clog 2 (m+1) + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have := Nat.le_pow_clog (by decide : 1 < 2) (m+1)
      omega
    unfold bits L QueryKey.size
    omega
  have h₁ := encode_near_linear (by omega : 0<m) hk
  have h₂ : scanCount m (keyBits m d) ≤ 2 + m*(112*L^3) := by
    refine (scan_bound hm (keyBits m d)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
    exact (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (show 1 + 11*scanWidth m (keyBits m d) ≤ 56*L by omega))
      (Nat.pow_le_pow_left hb 2)).trans_eq (by ring)
  have h₃ : sweepCount m (keyBits m d) ≤ m*(93*L^3) + (2 + m*(127*L^3)) := by
    rw [sweep_count]
    change keyBits m d ≤ 3*L at hx
    exact Nat.add_le_add (Nat.mul_le_mul_left m (by omega)) ((return_bound m).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.mul_le_mul_left 127
        (Nat.pow_le_pow_left ha 3))) _))
  change encodeCount m d k + scanCount m (keyBits m d) + sweepCount m (keyBits m d) ≤ m*(10000*L^3)
  change encodeCount m d k ≤ m*(100*L^3) at h₁
  refine (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans ?_
  have h₄ : 0 < m * L^3 := Nat.mul_pos (by omega) (by omega)
  ring_nf at h₄ ⊢
  omega

end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Rank
section

/-! Rank the two classes in site order. The zero-width key has identity
stable sort. The two exclusive prefix sums also give the right output for
an ineligible site, whose rank counts earlier ineligible sites. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open QueryScan (bits Input perm marks)
open BitCircuit (code)

def rankL (n m : ℕ) := n+edgeCount m 0
def rankR (n m : ℕ) := rankL n m + walkCount m (bits m)
def rankEnd (n m : ℕ) := rankR n m + walkCount m (bits m)
def rankStep (n m i : ℕ) := rankEnd n m + (4*bits m)*i
def rankCost (m : ℕ) := edgeCount m 0 +
  (walkCount m (bits m) + (walkCount m (bits m) + (4*bits m)*m))

def rankRows (n z m : ℕ) (X : ℕ → ℕ) :=
  let a := rankL n m
  let b := rankR n m
  let c := edgeCut n z 0
  let w := bits m
  let f := fun _ : ℕ => fixedWord z 0
  concatAt (edgeCount m 0) (edgeRows n 0 f X)
    (concatAt (walkCount m w) (walkRows a z w c (flipSide n 0) f)
      (concatAt (walkCount m w) (walkRows b z w c X f)
        (tile (4*w) (fun i => moveRows (rankStep n m i) (X i)
          (excl b w i) (excl a w i)))))

def rankWord (n m : ℕ) (X : ℕ → ℕ) (i : ℕ) :=
  joinAt 1 (fun _ => X i) (moved (rankStep n m i))

theorem rank_cost (m : ℕ) : rankCost m = (30*bits m+4)*m := by
  unfold rankCost edgeCount walkCount walkStep sumFee
  ring

section
variable {n z m : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool}

theorem rank_safe (hz : z+2 ≤ n) (hx : ∀ i<m, X i<n) :
    Live n (rankCost m) (rankRows n z m X) := by
  have hl : n ≤ rankL n m := Nat.le_add_right _ _
  have hr : rankL n m ≤ rankR n m := Nat.le_add_right _ _
  have ht : rankR n m ≤ rankEnd n m := Nat.le_add_right _ _
  obtain ⟨hc,_,hf⟩ := edge_before hz m 0
  have h₀ : Available n m 0 (fun _ => fixedWord z 0) := fun _ _ => (fixedWord_safe z 0 _).weaken hz
  have h₁ : Available (rankL n m) m (bits m) (fun _ => fixedWord z 0) :=
    fun _ _ => (fixedWord_safe z 0 _).weaken (hz.trans hl)
  have h₂ : Available (rankR n m) m (bits m) (fun _ => fixedWord z 0) :=
    fun i hi => (h₁ i hi).weaken hr
  refine concat_safe (edge_safe h₀ hx) (concat_safe (walk_safe (hz.trans hl) hc hf h₁)
    (concat_safe (walk_safe ((hz.trans hl).trans hr) (fun i hi => (hc i hi).trans_le hr)
      (fun i hi => (hx i hi).trans_le (hl.trans hr)) h₂) ?_))
  apply tile_safe
  intro i hi
  have hi' : rankEnd n m ≤ rankStep n m i := Nat.le_add_right _ _
  exact move_safe (((walk_before (rankR n m) m (bits m)).1 i hi).weaken hi')
    (((walk_before (rankL n m) m (bits m)).1 i hi).weaken (ht.trans hi'))
    ((hx i hi).trans_le (hl.trans (hr.trans (ht.trans hi'))))

theorem rank_before (hx : ∀ i<m, X i<n) :
    Available (n+rankCost m) m (1+bits m) (rankWord n m X) := by
  intro i hi
  have h₁ : Accepts (n+rankCost m) 1 (fun _ => X i) :=
    fun _ _ => (hx i hi).trans_le (Nat.le_add_right _ _)
  have he := Nat.mul_le_mul_left (4*bits m) hi
  rw [Nat.mul_succ] at he
  exact join_safe h₁ ((moved_before (rankStep n m i) (bits m)).weaken
    (by unfold rankStep rankEnd rankR rankL rankCost; omega))

def rankResult (q : Input m 0) (i : Fin m) := ((q i).2,(marks q i).2.2.1)

theorem rank_run (q : Input m 0) (hz : FixedPair v z)
    (hx : ∀ i : Fin m, v (X i.val) = (q i).2)
    (h : Runs n (rankCost m) (rankRows n z m X) v) (i : Fin m) :
    Reads v (rankWord n m X i.val) (code (rankResult q i)) := by
  obtain ⟨he,h⟩ := concat_run h
  obtain ⟨hl,h⟩ := concat_run h
  obtain ⟨hr,hm⟩ := concat_run h
  have hp (j : Fin m) : perm q j = j := by
    rw [QueryScan.perm_id q (.inr rfl)]; rfl
  have hk (j : Fin m) : Encodes v 0 (fixedWord z 0) (QueryScan.here q j).val :=
    fun _ h => by omega
  have hb (j : Fin m) : v (X j.val) = (q (perm q j)).2 := by rw [hp,hx]
  obtain ⟨hc,_,hs,_,hf⟩ := edge_run q hz (K:=fun _ => fixedWord z 0) hk hb he
  have hL := (tally_forward q false hz hc hs (B:=flipSide n 0)
    (fun j => by rw [hf j]; cases (q (perm q j)).2 <;> rfl) hl i).1
  have hR := (tally_forward q true hz hc hs (B:=X)
    (fun j => by rw [hb j]; cases (q (perm q j)).2 <;> rfl) hr i).1
  have hv := move_result (tile_run hm i.val i.isLt) hR hL
  rw [hp,hx] at hv
  have hv' : Encodes v (bits m) (moved (rankStep n m i.val)) (QueryScan.pos q i) := by
    change Encodes v _ _ (QueryScan.before q i (q i).2)
    cases hh : (q i).2 <;> rw [hh] at hv <;> exact hv
  have hy : Reads v (fun _ => X i.val) (code (q i).2) := fun _ => hx i
  have hpos : QueryScan.pos q i ≤ 2*m := by
    change QueryScan.before q i (q i).2 ≤ 2*m
    have hd := QueryScan.through_le q i (q i).2
    rw [QueryScan.add] at hd
    omega
  have hd : Reads v (moved (rankStep n m i.val)) (code (Capacity.idx m (QueryScan.pos q i))) := by
    apply (reads_word (fin_numbered _)).mpr
    rw [Capacity.idx_val _ hpos]
    exact hv'
  exact hy.paired hd

end

section
variable {n z m i : ℕ → ℕ} {X : ℕ → ℕ → ℕ}

theorem rankL_fast (hn : Fast n) (hm : Fast m) :
    Fast (fun q => rankL (n q) (m q)) := nplus hn (edgeCount_fast hm (fast_const 0))

theorem rankR_fast (hn : Fast n) (hm : Fast m) :
    Fast (fun q => rankR (n q) (m q)) :=
  nplus (rankL_fast hn hm) (walkCount_fast hm (scanBits_fast hm))

theorem rankStep_fast (hn : Fast n) (hm : Fast m) (hi : Fast i) :
    Fast (fun q => rankStep (n q) (m q) (i q)) :=
  nplus (nplus (rankR_fast hn hm) (walkCount_fast hm (scanBits_fast hm)))
    (nprod (nprod (fast_const 4) (scanBits_fast hm)) hi)

theorem rankCost_fast (hm : Fast m) : Fast (fun q => rankCost (m q)) := by
  have hw := scanBits_fast hm
  have hc := walkCount_fast hm hw
  exact nplus (edgeCount_fast hm (fast_const 0))
    (nplus hc (nplus hc (nprod (nprod (fast_const 4) hw) hm)))

set_option maxHeartbeats 1200000 in
theorem rankRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hx : TableBits X) :
    TableRows (fun q => rankRows (n q) (z q) (m q) (X q)) := by
  have hw := scanBits_fast hm
  have hc := walkCount_fast hm hw
  have hl := rankL_fast hn hm
  have hr := rankR_fast hn hm
  let C := fun q => edgeCut (n q) (z q) 0
  let F := fun q (_ : ℕ) => fixedWord (z q) 0
  have hb : TableBits C := edgeCut_fast hn hz (fast_const 0)
  have hf : BinaryBank F :=
    fun {_} _ => fixedWord_fast hz (fast_const 0)
  intro t ht
  apply concat_fast (edgeCount_fast hm (fast_const 0)) (edgeRows_fast (K:=F) (X:=X) hn (fast_const 0) hf hx) _ ht
  intro r hrr
  apply concat_fast hc (walkRows_fast (C:=C) (S:=F) hl hz hw hb (flipSide_fast hn (fast_const 0)) hf) _ hrr
  intro s hs
  apply concat_fast hc (walkRows_fast (C:=C) (S:=F) (B:=X) hr hz hw hb hx hf) _ hs
  intro j hj
  apply tile_fast (nprod (fast_const 4) hw) hj
  intro i k hi hk
  exact move_fast (rankStep_fast hn hm hi) (hx hi) (excl_fast hr hw hi) (excl_fast hl hw hi) hk

theorem rankWord_fast (hn : Fast n) (hm : Fast m) (hx : TableBits X) :
    BinaryBank (fun q => rankWord (n q) (m q) (X q)) := by
  intro i hi
  have h₁ : TableBits (fun q => fun _ => X q (i q)) := fun {_} _ => hx hi
  have h₂ : TableBits (fun q => moved (rankStep (n q) (m q) (i q))) :=
    fun {_} hj => moved_fast (rankStep_fast hn hm hi) hj
  intro j hj
  exact joinAt_fast (A:=fun q _ => X q (i q)) (B:=fun q => moved (rankStep (n q) (m q) (i q)))
    (fast_const 1) h₁ h₂ hj

end
end FourierSchur.InteractionLayerWindow

end
end

-- Row Halving Print Load
section

/-! Definition 2.1 generation of both the load and erase gates for a signed
deformation register. The binary request is computed from the exact rational
token and the selected precision. At most four spare wires are used. -/
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowHalvingPrint
open Model Model.Generation EffectiveLibraryBits SmallUniform SmallEraseTM A2TM
open ElementaryFixed (quant)
open NandCompiler (ket zeros)
variable {α : Type} [Data α]

def clockKey (p : ℕ) (a : Token) := Nat.pair p (clock p a)

theorem binaryPair_fast {u v : α → ℕ} (hu : Fast u) (hv : Fast v) :
    Fast (fun i => Nat.pair (u i) (v i)) :=
  TMPair.pair.comp (hu.pair hv)

theorem clockKey_fast {p : α → ℕ} {a : α → Token} (hp : Small p) (ha : Fast a) :
    Fast (fun i => clockKey (p i) (a i)) := by
  unfold clockKey
  exact binaryPair_fast hp.binary (clock_fast ha hp)

def loadRoom (p : ℕ) := 1+(2*p+4)+3

def insert (p b : ℕ) : WireRule 1 (2*p+4) 2 :=
  tapRule (fixedWord_safe 1 b (2*p+4))

def clear (p : ℕ) : WireRule (2*p+4) 1 2 :=
  tapRule (fixedWord_safe (2*p+4) 0 1)

theorem data_pos (p : ℕ) : 0 < 2*p+4 := by omega
theorem load_width (p : ℕ) : 1+(2*p+4)+2 < loadRoom p := Nat.lt_succ_self _

def loadClock (p b : ℕ) :=
  wireBridge (insert p b) (clear p) (by decide) (data_pos p) (load_width p)

theorem loadClock_fee (p b : ℕ) : (loadClock p b).length ≤ 49+2*(2*p+4) :=
  (wireBridge_fee (insert p b) (clear p) (by decide) (data_pos p) (load_width p)).2

theorem loadClock_run (p : ℕ) (x : ElementaryFixed.W p)
    (hi : 1 ≤ loadRoom p) (ho : 2*p+4 ≤ loadRoom p) :
    run (loadClock p x.toNat) (ReachPad hi (ket (zeros 1))) =
      ReachPad ho (ket (BitCircuit.code x)) := by
  refine wireBridge_run (r:=insert p x.toNat) (s:=clear p)
    (by decide) (data_pos p) (load_width p) hi ho ?_ ?_
  · intro v _ h i
    change v (fixedWord 1 x.toNat i.val) = x.getLsbD i.val
    rw [fixedWord,bitAddr_run (firstPair_run h),BitVec.testBit_toNat]
  intro v _ h i
  change v (fixedWord (2*p+4) 0 i.val) = false
  rw [fixedWord,bitAddr_run (firstPair_run h),Nat.zero_testBit]

def loadSpan (q : ℕ) := loadRoom q.unpair.1

def loadProgram (q : ℕ) : Circuit (loadSpan q) := loadClock q.unpair.1 q.unpair.2

theorem load_print : Uniform parameters loadSpan loadProgram := by
  have hp := TMPair.unpair.fst
  have hv := nplus (nprod (fast_const 2) hp) (fast_const 4)
  have hs := nplus (nplus (fast_const 1) hv) (fast_const 3)
  exact wireBridge_print (r:=fun q => insert q.unpair.1 q.unpair.2)
    (s:=fun q => clear q.unpair.1)
    (fast_const 1) hv (fast_const 2) hs
    (tapRule_print _ (fixedWord_fast (fast_const 1) (TMPair.unpair.snd.comp hp)))
    (tapRule_print _ (fixedWord_fast (hv.comp hp) (fast_const 0)))
    (fun _ => by decide) (fun q => data_pos q.unpair.1) (fun q => load_width q.unpair.1)

theorem erase_print : Uniform parameters loadSpan (fun q => dagger (loadProgram q)) :=
  TMAdjoint.uniform_dagger load_print

theorem loadProgram_eq (p : ℕ) (a : Token) :
    (⟨loadSpan (clockKey p a),loadProgram (clockKey p a)⟩ : Σ k, Circuit k) =
      ⟨loadRoom p,loadClock p (quant p (decode a).z).toNat⟩ := by
  let f := fun x y => (⟨loadRoom x,loadClock x y⟩ : Σ k, Circuit k)
  change f (clockKey p a).unpair.1 (clockKey p a).unpair.2 = _
  exact congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair p (clock p a))

end FourierSchur.RowHalvingPrint

end
end

-- Row Halving Print Shrink
section

/-! Algorithm 5.3. A Definition 2.1 printer for the actual unitary which
changes the alphabet on both packed words. The inverse is uniformly printed
as the dagger. There is no readout, postselection or classical length input. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RowHalvingPrint
open Model Model.Generation EffectiveLibraryBits SmallUniform SmallEraseTM
open LabelConversion (Packed)
open NandCompiler (ket)
variable {M d j z a : ℕ → ℕ}

theorem headBits_fast (hM : Fast M) : Fast (fun q => headBits (M q)) :=
  small_clog.binary.comp (nplus hM (fast_const 1))

theorem sideBits_fast (hM : Fast M) (hd : Fast d) :
    Fast (fun q => sideBits (M q) (d q)) :=
  nplus (headBits_fast hM) (nprod hM (small_clog.binary.comp hd))

theorem pairBits_fast (hM : Fast M) (hd : Fast d) :
    Fast (fun q => pairBits (M q) (d q)) :=
  nplus (sideBits_fast hM hd) (sideBits_fast hM hd)

theorem sideTaps_fast (hM : Fast M) (hd : Fast d) (hj : Fast j) (hz : Fast z) (ha : Fast a) :
    TableBits (fun q => sideTaps (M q) (d q) (j q) (z q) (a q)) := by
  have hb := headBits_fast hM
  have hw := small_clog.binary.comp hd
  apply joinAt_fast hb (A:=fun q i => a q+i) (fun {_} hi => nplus ha hi)
  apply interleave_fast (small_clog.binary.comp hj)
  intro i hi
  exact zeroHigh_fast hz hw (wordAt_fast (nplus ha hb) hw hi)

theorem pairTaps_fast (hM : Fast M) (hd : Fast d) (hj : Fast j) :
    TableBits (fun q => pairTaps (M q) (d q) (j q)) :=
  joinAt_fast (sideBits_fast hM hj)
    (sideTaps_fast hM hd hj (pairBits_fast hM hd) (fast_const 0))
    (sideTaps_fast hM hd hj (pairBits_fast hM hd) (sideBits_fast hM hd))

theorem rule_fast (hM : Fast M) (hd : Fast d) (hj : Fast j) :
    WireRule.Printed (fun q => rule (M q) (d q) (j q)) :=
  tapRule_print (fun q => pair_safe (M q) (d q) (j q))
    (pairTaps_fast (hM.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
      (hj.comp TMPair.unpair.fst))

section
variable {m D J : ℕ}

def room (m D J : ℕ) := pairBits m D + pairBits m J + 3

theorem pair_pos (hm : 1 ≤ m) (D : ℕ) : 0 < pairBits m D := by
  have ht : 0 < headBits m := by
    by_contra! h
    have he : m+1 ≤ 2^headBits m := Nat.le_pow_clog (by decide : 1 < 2) _
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at he
    omega
  unfold pairBits sideBits
  omega

theorem space (m D J : ℕ) : pairBits m D + pairBits m J + 2 < room m D J :=
  Nat.lt_succ_self _

def shrink (hm : 1 ≤ m) (D J : ℕ) : Circuit (room m D J) :=
  wireBridge (rule m D J) (rule m J D) (pair_pos hm _) (pair_pos hm _) (space m D J)

theorem shrink_run (hm : 1 ≤ m) (h : J ≤ D) (x : HalfRoute.Layout m J)
    (hi : pairBits m D ≤ room m D J) (ho : pairBits m J ≤ room m D J) :
    run (shrink hm D J) (ReachPad hi (ket (BitCircuit.code (packed (HalfRoute.widen h x))))) =
      ReachPad ho (ket (BitCircuit.code (packed x))) :=
  wireBridge_run _ _ _ _ _
    (read_pair (x:=HalfRoute.widen h x) (y:=x) rfl (fun _ => rfl) rfl (fun _ => rfl))
    (read_pair (x:=x) (y:=HalfRoute.widen h x) rfl (fun _ => rfl) rfl (fun _ => rfl))

theorem shrink_fee (hm : 1 ≤ m) (D J : ℕ) :
    1 ≤ (shrink hm D J).length ∧
      (shrink hm D J).length ≤ 48 + pairBits m D + 2*pairBits m J :=
  wireBridge_fee (rule m D J) (rule m J D) (pair_pos hm _) (pair_pos hm _) (space m D J)
end

theorem shrink_print (hM : Fast M) (hd : Fast d) (hj : Fast j) (hm : ∀ q, 1 ≤ M q) :
    Uniform parameters (fun q => room (M q) (d q) (j q)) (fun q => shrink (hm q) (d q) (j q)) :=
  wireBridge_print (r:=fun q => rule (M q) (d q) (j q)) (s:=fun q => rule (M q) (j q) (d q))
    (pairBits_fast hM hd) (pairBits_fast hM hj) (fast_const 2)
    (nplus (nplus (pairBits_fast hM hd) (pairBits_fast hM hj)) (fast_const 3))
    (rule_fast hM hd hj) (rule_fast hM hj hd)
    (fun q => pair_pos (hm q) _) (fun q => pair_pos (hm q) _) (fun _ => space _ _ _)

def bridgeKey (m J : ℕ) := Nat.pair (m-1) J

def bridgeRoom (q : ℕ) := room (q.unpair.1+1) (2*q.unpair.2) q.unpair.2

def bridge (q : ℕ) : Circuit (bridgeRoom q) :=
  shrink (Nat.succ_pos q.unpair.1) (2*q.unpair.2) q.unpair.2

theorem print_forward : Uniform parameters bridgeRoom bridge :=
  shrink_print (nplus TMPair.unpair.fst (fast_const 1))
    (nprod (fast_const 2) TMPair.unpair.snd) TMPair.unpair.snd (fun _ => Nat.succ_pos _)

theorem print_reverse : Uniform parameters bridgeRoom (fun q => dagger (bridge q)) :=
  TMAdjoint.uniform_dagger print_forward

theorem bridge_eq {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    (⟨bridgeRoom (bridgeKey m J),bridge (bridgeKey m J)⟩ : Σ k, Circuit k) =
      ⟨room m (2*J) J,shrink hm (2*J) J⟩ := by
  let f (x y : ℕ) : Σ k, Circuit k :=
    ⟨room (x+1) (2*y) y,shrink (Nat.succ_pos x) (2*y) y⟩
  change f (bridgeKey m J).unpair.1 (bridgeKey m J).unpair.2 = _
  rw [bridgeKey,Nat.unpair_pair]
  cases m with
  | zero => omega
  | succ m => rfl

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Chronology Frame Tableau
section

/-! # Writing tableau coordinates in chronological order and clearing every unused field -/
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

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

def labelStart (k j : ℕ) := if j<2 then 0 else pathSpan k
def labelCoord (k i j : ℕ) :=
  let r := wordAt (labelStart k j) (rawStride k) i
  if j%2=0 then r else beyond (SmallValid.bits k) r
def emitCoord (k i j : ℕ) :=
  zeroHigh (labelBits k) (SmallValid.bits k) (labelCoord k i j)
def emitTableau (n k : ℕ) := recordTaps n k (labelBits k) (emitCoord k)

theorem labelStart_bound (k j : ℕ) : labelStart k j + pathSpan k ≤ labelBits k := by
  change labelStart k j + pathSpan k ≤ pathSpan k + pathSpan k
  unfold labelStart
  split <;> omega

theorem labelCoord_safe {i : ℕ} (hi : i<k) (j : ℕ) :
    Accepts (labelBits k) (SmallValid.bits k) (labelCoord k i j) := by
  have hb := ((wordAt_before (labelStart k j) k (rawStride k)) i hi).weaken (labelStart_bound k j)
  obtain ⟨hx,hy⟩ := split_safe (w:=SmallValid.bits k) (d:=SmallValid.bits k) hb
  unfold labelCoord
  dsimp only
  split
  · exact hx
  · exact hy

theorem emitTableau_safe (n k : ℕ) : Accepts (labelBits k+2) (W n) (emitTableau n k) := by
  apply recordTaps_safe
  intro i hi j hj
  exact zeroHigh_safe (by omega) ((labelCoord_safe hi j).weaken (Nat.le_add_right _ _)) _

theorem labelCoord_read {L : FourierLabel k} (hx : AtBits v 0 (code (label L)))
    (i : Fin k) (j : Fin 4) :
    Reads v (labelCoord k i.val j.val) (code (FourierCode.coords L i j)) := by
  obtain ⟨hf,hg⟩ := at_pair.mp hx
  rw [Nat.zero_add] at hg
  have ha := (reads_packed_at (x:=(label L).1) hf i).parts
  have hb := (reads_packed_at (x:=(label L).2) hg i).parts
  fin_cases j
  · exact ha.1
  · exact ha.2
  · exact hb.1
  · exact hb.2

theorem emitTableau_run (h : k≤n) (L : FourierLabel k) :
    (tapRule (emitTableau_safe n k)).Maps (code (label L)) (records h (FourierCode.coords L)) := by
  intro v hx hr
  have hz := firstPair_run hr
  apply recordTaps_run h hz
  intro i j
  exact zeroHigh_nat ((FourierCode.coords L i j).isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) k))
    hz ((reads_word (fin_numbered _)).mp (labelCoord_read hx i j)) _

theorem labelStart_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => labelStart (l q) (e q)) :=
  A2TM.choose (p:=fun q => e q < 2) (nat_lt.comp (he.pair (fast_const 2)))
    (fast_const 0) (pathSpan_fast.comp hl)

theorem labelCoord_fast (hl : Fast l) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => labelCoord (l q) (e q) (f q)) := by
  intro j hj
  have hr : TableBits (fun q => wordAt (labelStart (l q) (f q)) (rawStride (l q)) (e q)) := wordAt_fast (labelStart_fast hl hf) (rawStride_fast.comp hl) he
  have ht := TMDiv.nat_mod.comp (hf.pair (fast_const 2))
  simp only [labelCoord,ite_apply]
  exact A2TM.choose (p:=fun q => f q%2 = 0) (nat_eq.comp (ht.pair (fast_const 0)))
    (hr hj) (beyond_fast (index_fast.comp hl) hr hj)

theorem emitTableau_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => emitTableau (l q) (e q)) := by
  have hs := labelBits_fast.comp he
  apply recordTaps_fast hl he hs
  intro i j hi hj
  exact zeroHigh_fast hs (index_fast.comp he) (labelCoord_fast he hi hj)

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window Emit
section

/-! A physical encoder for the complete mark at every original site.
Its input is the packed alphabet register and clean work space. The
request records only dimensions, depth and the static site fields. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits Model Model.Generation
open BitCircuit (code)
open SmallEraseTM (parameters)
open NandCompiler (Frame ket join join_left join_right left right zeros)
open QueryCapacityPack (Seq)

def marksSpace (m d k : ℕ) := flatWidth (inputSize m d) (marksSpan m) (marksCount m d k)
def marksTarget (m d k : ℕ) := flatOut (inputSize m d) (marksSpan m) (marksCount m d k)
def marksOutputs (m d k a u b : ℕ) :=
  outputPort m (markWidth m) (inputSize m d) (marksBank m d k a u b)

theorem marksOutputs_safe (m d k a u b : ℕ) :
    Results (inputSize m d) (marksSpan m) (marksCount m d k) (marksOutputs m d k a u b) :=
  outputPort_safe (marks_before m d k a u b) (marks_positive m d k)

def marksCircuit (m d k a u b : ℕ) : Circuit (marksSpace m d k) :=
  emitFlat (marks_safe m d k a u b) (marksOutputs_safe m d k a u b)

theorem marksCircuit_length (m d k a u b : ℕ) :
    marksSpan m+1 ≤ (marksCircuit m d k a u b).length ∧
    (marksCircuit m d k a u b).length ≤ 12*marksCount m d k+(marksSpan m+1) :=
  flat_cost _ _

section
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def layerMarks (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :=
  marksCircuit m d k (siteCode e r) (boolCode e (QueryKey.live r)) (boolCode e (QueryKey.side r))

def marksBlank (x : Seq m d) (k : ℕ) : Bits (marksSpace m d k) :=
  join (code (LabelConversion.Packed.mk x))
    (zeros (1+scratchSize (marksSpan m) (marksCount m d k)))

theorem marks_zero (x : Seq m d) (i : Fin (marksSpace m d k)) (hi : inputSize m d ≤ i.val) :
    marksBlank x k i = false := by
  let j : Fin (1+scratchSize (marksSpan m) (marksCount m d k)) :=
    ⟨i.val-inputSize m d, by have := i.isLt; unfold marksSpace flatWidth at this; omega⟩
  have he : i = right (inputSize m d) _ j := by
    apply Fin.ext
    change i.val = inputSize m d + (i.val - inputSize m d)
    omega
  rw [he]
  exact join_right _ _ _

/-- Only the temporary NAND rows have to be clean. Existing mark data
is updated by XOR, and the sentinel is unchanged even if initially set. -/
theorem marksCircuit_xor (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ)
    (s : Bits (marksSpace m d k))
    (hx : ∀ i : Fin (inputSize m d),
      s ((straightBank (inputSize m d) (marksSpan m) (marksCount m d k)).input i) =
        code (LabelConversion.Packed.mk x) i)
    (hclean : NandCompiler.ZeroOn (flatTemp (inputSize m d) (marksSpan m) (marksCount m d k)) s) :
    ∃ y, run (layerMarks e r k) (ket s) = ket y ∧
      run (dagger (layerMarks e r k)) (ket y) = ket s ∧
      Frame (marksTarget m d k) s y ∧
      y (marksTarget m d k (Fin.last _)) = s (marksTarget m d k (Fin.last _)) ∧
      ∀ (i : Fin m) (j : Fin (markWidth m)),
        y (marksTarget m d k (marksIndex i j)) =
          (s (marksTarget m d k (marksIndex i j)) ^^ code (QueryScan.marks (QueryKey.encode e r k x) i) j) := by
  let a := siteCode e r
  let u := boolCode e (QueryKey.live r)
  let b := boolCode e (QueryKey.side r)
  obtain ⟨v,hv,hr,hz,ho⟩ := marks_run e r x k
  obtain ⟨y,hy,hw,hf⟩ := flat_run (marks_safe m d k a u b) (marksOutputs_safe m d k a u b)
    s v (fun i => (hx i).trans (hv i)) hclean hr
  have hrun : run (layerMarks e r k) (ket s) = ket y := hy
  refine ⟨y,hrun,reverse_exact hrun,hf,?_,?_⟩
  · have he := hw (Fin.last _)
    have hl : marksOutputs m d k a u b (Fin.last (marksSpan m)).val = inputSize m d :=
      if_neg (Nat.lt_irrefl _)
    rw [hl,hz,Bool.xor_false] at he
    exact he
  · intro i j
    let p := marksIndex i j
    have hp : marksOutputs m d k a u b p.val = marksBank m d k a u b i.val j.val :=
      outputPort_result (w:=markWidth m) i.isLt j.isLt _ _
    refine (hw p).trans ?_
    change (s (marksTarget m d k p) ^^ v (marksOutputs m d k a u b p.val)) = _
    rw [hp]
    exact congrArg (fun digit => s (marksTarget m d k p) ^^ digit) (ho i j)

theorem marksCircuit_run (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    ∃ y, run (layerMarks e r k) (ket (marksBlank x k)) = ket y ∧
      run (dagger (layerMarks e r k)) (ket y) = ket (marksBlank x k) ∧
      Frame (marksTarget m d k) (marksBlank x k) y ∧
      y (marksTarget m d k (Fin.last _)) = false ∧
      ∀ (i : Fin m) (j : Fin (markWidth m)),
        y (marksTarget m d k (marksIndex i j)) = code (QueryScan.marks (QueryKey.encode e r k x) i) j := by
  have ht (i : Fin (marksSpan m+1)) : marksBlank x k (marksTarget m d k i) = false :=
    marks_zero x _ (by unfold marksTarget flatOut; dsimp; omega)
  obtain ⟨y,hy,he,hf,hl,ho⟩ := marksCircuit_xor e r x k (marksBlank x k)
    (fun i => join_left (n:=inputSize m d) (code (LabelConversion.Packed.mk x))
      (zeros (1+scratchSize (marksSpan m) (marksCount m d k))) i)
    (fun i => marks_zero x _ (by unfold flatTemp; dsimp; omega))
  refine ⟨y,hy,he,hf,hl.trans (ht _),?_⟩
  intro i j
  rw [ho i j,ht,Bool.false_xor]

def markedInput (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    Bits (marksSpace m d k) :=
  marksPacket (n:=inputSize m d) (t:=marksCount m d k) (marksBlank x k)
    (QueryScan.marks (QueryKey.encode e r k x))

theorem markedInput_decodes (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    markedInput e r x k ∘ marksAccessor (inputSize m d) m (marksCount m d k) =
      code (QueryScan.marks (QueryKey.encode e r k x)) :=
  marksPacket_decodes (n:=inputSize m d) (t:=marksCount m d k) (marksBlank x k) _

theorem markedInput_frame (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    Frame (marksAccessor (inputSize m d) m (marksCount m d k))
      (marksBlank x k) (markedInput e r x k) :=
  marksPacket_frame (n:=inputSize m d) (t:=marksCount m d k) (marksBlank x k) _

theorem marksCircuit_exact (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    run (layerMarks e r k) (ket (marksBlank x k)) = ket (markedInput e r x k) ∧
    run (dagger (layerMarks e r k)) (ket (markedInput e r x k)) = ket (marksBlank x k) := by
  obtain ⟨y,hy,he,hf,hl,ho⟩ := marksCircuit_run e r x k
  have hz : marksBlank x k (marksTarget m d k (Fin.last _)) = false :=
    marks_zero x _ (by unfold marksTarget flatOut; dsimp; omega)
  have hs : y = markedInput e r x k :=
    marksPacket_unique (n:=inputSize m d) (t:=marksCount m d k)
      (s:=marksBlank x k) (y:=y) (QueryScan.marks (QueryKey.encode e r k x))
      hf (hl.trans hz.symm) ho
  rw [← hs]
  exact ⟨hy,he⟩

theorem marks_superposition {I : Type} [Fintype I] (e : Fin m ≃ S)
    (r : QueryKey.Layer S d) (k : ℕ) (x : I → Seq m d) (μ : I → ℂ) :
    run (layerMarks e r k) (∑ t, μ t • ket (marksBlank (x t) k)) =
      ∑ t, μ t • ket (markedInput e r (x t) k) ∧
    run (dagger (layerMarks e r k)) (∑ t, μ t • ket (markedInput e r (x t) k)) =
      ∑ t, μ t • ket (marksBlank (x t) k) := by
  have he : run (layerMarks e r k) (∑ t, μ t • ket (marksBlank (x t) k)) =
      ∑ t, μ t • ket (markedInput e r (x t) k) := by
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl (fun t _ =>
      congrArg (fun z => μ t • z) (marksCircuit_exact e r (x t) k).1)
  exact ⟨he,reverse_exact he⟩

theorem marksSpan_bound (hm : 1 < m) (d : ℕ) :
    marksSpan m+1 ≤ m*(4*QueryKey.size m d^3) := by
  have hc : QueryScan.bits m ≤ Nat.clog 2 (m+1)+1 := by
    unfold QueryScan.bits
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) (m+1)
    omega
  have hw : markWidth m ≤ 3*QueryKey.size m d := by
    unfold markWidth QueryKey.size
    omega
  have ht : QueryKey.size m d ≤ QueryKey.size m d^3 := Nat.le_self_pow (by decide) _
  have hu : 1 ≤ m*QueryKey.size m d^3 :=
    Nat.mul_pos (by omega) ((show 1 ≤ QueryKey.size m d by unfold QueryKey.size; omega).trans ht)
  rw [marksSpan, Nat.mul_comm (markWidth m) m]
  exact (Nat.add_le_add (Nat.mul_le_mul_left m (show markWidth m ≤ 3*QueryKey.size m d^3 by omega)) hu).trans_eq
    (by ring)

theorem marksSpace_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    marksSpace m d k ≤ inputSize m d + m*(10006*QueryKey.size m d^3) := by
  have hs := marksSpan_bound hm d
  have ht := marks_bound hm hk
  have hu : 1 ≤ m*QueryKey.size m d^3 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by unfold QueryKey.size; omega))
  unfold marksSpace flatWidth scratchSize
  ring_nf at hs ht hu ⊢
  omega

theorem marksCircuit_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    (marksCircuit m d k a u b).length ≤ m*(120004*QueryKey.size m d^3) := by
  refine (marksCircuit_length m d k a u b).2.trans ?_
  exact (Nat.add_le_add (Nat.mul_le_mul_left 12 (marks_bound hm hk))
    (marksSpan_bound hm d)).trans_eq (by ring)

theorem marks_bill (lib : QueryPhysical.Library) (e : Fin m ≃ S) (r : QueryKey.Layer S d)
    (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    ∃ g ≤ m*(120004*QueryKey.size m d^3),
      QueryPhysical.Billed lib (layerMarks e r k) g [] ∧
      QueryPhysical.Billed lib (dagger (layerMarks e r k)) g [] := by
  refine ⟨(layerMarks e r k).length, marksCircuit_bound hm hk _ _ _, .gates _, ?_⟩
  have h := QueryPhysical.Billed.gates (lib:=lib) (dagger (layerMarks e r k))
  rw [dagger_cost] at h
  exact h

end

section
variable {m d k a u b : ℕ → ℕ}

theorem marksSpan_fast (hm : Fast m) : Fast (fun q => marksSpan (m q)) :=
  nprod (markWidth_fast hm) hm

theorem marksOutputs_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    TableBits (fun q => marksOutputs (m q) (d q) (k q) (a q) (u q) (b q)) :=
  outputPort_fast hm (markWidth_fast hm) (inputSize_fast hm hd) (marksBank_fast hm hd hk ha hu hb)

theorem marksCircuit_print (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Uniform parameters (fun q => marksSpace (m q) (d q) (k q))
      (fun q => marksCircuit (m q) (d q) (k q) (a q) (u q) (b q)) := by
  have h₁ := hm.comp TMPair.unpair.fst
  have h₂ := hd.comp TMPair.unpair.fst
  have h₃ := hk.comp TMPair.unpair.fst
  have ha' := ha.comp TMPair.unpair.fst
  have hu' := hu.comp TMPair.unpair.fst
  have hb' := hb.comp TMPair.unpair.fst
  have hs := marksSpan_fast hm
  exact flat_print (R:=fun q => marksRows (m q) (d q) (k q) (a q) (u q) (b q))
    (O:=fun q => marksOutputs (m q) (d q) (k q) (a q) (u q) (b q))
    (inputSize_fast hm hd) hs (marksCount_fast hm hd hk)
    (marksRows_fast h₁ h₂ h₃ ha' hu' hb' TMPair.unpair.snd)
    (marksOutputs_fast h₁ h₂ h₃ ha' hu' hb' (min_binary TMPair.unpair.snd (hs.comp TMPair.unpair.fst)))
    (fun q => marks_safe _ _ _ _ _ _) (fun q => marksOutputs_safe _ _ _ _ _ _)

end

def marksRequestSpace (q : ℕ) := marksSpace q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
def marksRequest (q : ℕ) :=
  marksCircuit q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

theorem marksRequest_print : Uniform parameters marksRequestSpace marksRequest ∧
    Uniform parameters marksRequestSpace (fun q => dagger (marksRequest q)) := by
  have h₁ := TMPair.unpair.snd
  have h₂ := TMPair.unpair.snd.comp h₁
  have h₃ := TMPair.unpair.snd.comp h₂
  have h₄ := TMPair.unpair.snd.comp h₃
  have he := marksCircuit_print TMPair.unpair.fst (TMPair.unpair.fst.comp h₁)
    (TMPair.unpair.fst.comp h₂) (TMPair.unpair.fst.comp h₃) (TMPair.unpair.fst.comp h₄)
    (TMPair.unpair.snd.comp h₄)
  exact ⟨he, TMAdjoint.uniform_dagger he⟩

theorem marksRequest_eq {m d : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :
    (⟨marksRequestSpace (requestCode e r k), marksRequest (requestCode e r k)⟩ : Σ n, Circuit n) =
      ⟨marksSpace m d k, layerMarks e r k⟩ := by
  let f (m d k a u b : ℕ) : Σ n, Circuit n := ⟨marksSpace m d k,marksCircuit m d k a u b⟩
  have he (q : ℕ) : (⟨marksRequestSpace q, marksRequest q⟩ : Σ n, Circuit n) =
      f q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
        q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
        q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 := rfl
  rw [he, requestCode]
  simp only [Nat.unpair_pair]
  rfl

end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Ticket
section

/-! Compose the bin predicate and the two prefix counts. The stride
uses the dyadic ceiling of K, including at the truncated last bucket. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (bits_small)
open QueryScan (bits Input Mark)
open QueryCapacity (stride)
open BitCircuit (code)

def testBase (n m i : ℕ) := n + testCount (bits m)*i
def testBatch (n z m K : ℕ) (A : DataBank) :=
  tile (testCount (bits m))
    (fun i => testRows (testBase n m i) z (bits m) i (stride K) (A i))
def pickBit (n m i : ℕ) := testAddr (testBase n m i) (bits m)
def ticketCost (m : ℕ) := testCount (bits m)*m + rankCost m
def ticketRows (n z m K : ℕ) (A : DataBank) :=
  concatAt (testCount (bits m)*m) (testBatch n z m K A)
    (rankRows (testBase n m m) z m (pickBit n m))
def ticketBank (n m : ℕ) := rankWord (testBase n m m) m (pickBit n m)
def picked {m : ℕ} (K : ℕ) (x : Fin m → Mark m) : Input m 0 :=
  fun i => (0,qualifying i.val (stride K) (x i))

theorem ticket_cost (m : ℕ) : ticketCost m = (51*bits m+15)*m := by
  rw [ticketCost,rank_cost,testCount]
  ring

section
variable {n z m : ℕ} {A : DataBank} {v : ℕ → Bool}

theorem pickBit_before (n m : ℕ) : ∀ i<m, pickBit n m i < testBase n m m := by
  intro i hi
  have h := Nat.mul_le_mul_left (testCount (bits m)) hi
  rw [Nat.mul_succ] at h
  exact (test_before (testBase n m i) (bits m)).trans_le (by unfold testBase; omega)

theorem ticket_safe (hz : z+2 ≤ n) (ha : Available n m (markWidth m) A) (K : ℕ) :
    Live n (ticketCost m) (ticketRows n z m K A) := by
  refine concat_safe ?_ (rank_safe (hz.trans (Nat.le_add_right n _)) (pickBit_before n m))
  apply tile_safe
  intro i hi
  have h : n ≤ testBase n m i := Nat.le_add_right _ _
  exact test_safe (hz.trans h) ((ha i hi).weaken h) i (stride K)

theorem ticket_before (n m : ℕ) :
    Available (n+ticketCost m) m (1+bits m) (ticketBank n m) := by
  rw [ticketCost,← Nat.add_assoc]
  exact rank_before (pickBit_before n m)

theorem ticket_run (x : Fin m → Mark m) (K : ℕ) (hu : ∀ _ : Fin m, stride K ≤ 2*m)
    (hz : FixedPair v z) (ha : ∀ i : Fin m, Reads v (A i.val) (code (x i)))
    (hr : Runs n (ticketCost m) (ticketRows n z m K A) v) (i : Fin m) :
    Reads v (ticketBank n m i.val) (code (rankResult (picked K x) i)) := by
  obtain ⟨ht,hs⟩ := concat_run hr
  have hf (j : Fin m) : v (pickBit n m j.val) = (picked K x j).2 :=
    test_run hz (x j) j.isLt (hu j) (ha j) (tile_run ht j.val j.isLt)
  exact rank_run (picked K x) hz hf hs i

theorem picked_eq {M w : ℕ} (q : Input (2*M) w) (K : ℕ) :
    picked K (QueryScan.marks q) = InteractionLayerRoute.classKey q K := by
  funext i
  exact Prod.ext rfl (InteractionLayerRoute.bit_formula q K i)

theorem ticket_scan {M w K : ℕ} (q : Input (2*M) w) (hk : K ∈ QueryCapacity.buckets M)
    (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (QueryScan.marks q i)))
    (hr : Runs n (ticketCost (2*M)) (ticketRows n z (2*M) K A) v) (i : Fin (2*M)) :
    Reads v (ticketBank n (2*M) i.val) (code (InteractionLayerRoute.ticket q K i)) := by
  have hu (j : Fin (2*M)) : stride K ≤ 2*(2*M) :=
    CapacityRouting.scale_bound (Nat.zero_lt_of_lt j.isLt) (QueryCapacity.bank hk)
  have h := ticket_run (QueryScan.marks q) K hu hz ha hr i
  rw [picked_eq q K] at h
  exact h

end

section
variable {n z m K i : ℕ → ℕ} {A : ℕ → DataBank}

theorem stride_fast (hk : Fast K) : Fast (fun q => stride (K q)) :=
  A2TMSqrt.power (small_of_cap (clog_fast.comp hk) (bits_small.comp hk)
    (fun q => Nat.clog_mono_right _ (Nat.le_succ (K q))))

theorem testBase_fast (hn : Fast n) (hm : Fast m) (hi : Fast i) :
    Fast (fun q => testBase (n q) (m q) (i q)) :=
  nplus hn (nprod (testCount_fast (scanBits_fast hm)) hi)

theorem pickBit_fast (hn : Fast n) (hm : Fast m) :
    TableBits (fun q => pickBit (n q) (m q)) :=
  fun {_} hi => testAddr_fast (testBase_fast hn hm hi) (scanBits_fast hm)

theorem ticketCost_fast (hm : Fast m) : Fast (fun q => ticketCost (m q)) :=
  nplus (nprod (testCount_fast (scanBits_fast hm)) hm) (rankCost_fast hm)

theorem testBatch_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hk : Fast K)
    (ha : BinaryBank A) :
    TableRows (fun q => testBatch (n q) (z q) (m q) (K q) (A q)) := by
  intro t ht
  apply tile_fast (testCount_fast (scanBits_fast hm)) ht
  intro i j hi hj
  exact testRows_fast (testBase_fast hn hm hi) hz (scanBits_fast hm) hi (stride_fast hk) (ha hi) hj

theorem ticketRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hk : Fast K)
    (ha : BinaryBank A) :
    TableRows (fun q => ticketRows (n q) (z q) (m q) (K q) (A q)) := by
  intro t ht
  exact concat_fast (nprod (testCount_fast (scanBits_fast hm)) hm)
    (testBatch_fast hn hz hm hk ha)
    (rankRows_fast (testBase_fast hn hm hm) hz hm (pickBit_fast hn hm)) ht

theorem ticketBank_fast (hn : Fast n) (hm : Fast m) :
    BinaryBank (fun q => ticketBank (n q) (m q)) :=
  rankWord_fast (testBase_fast hn hm hm) hm (pickBit_fast hn hm)

end
end FourierSchur.InteractionLayerWindow

end
end

-- Row Halving Print Index
section

/-! Pair each two consecutive requests of the dyadic loop with the actual
printed register conversion between them. No bridge occurs in the final
four rows. At either end of a bridge we use the same exact rational z. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowHalvingPrint
open Model Model.Generation EffectiveLibraryBits A2TM SmallEraseTM
open SmallUniform (nprod)
open RowHalvingScale (Input base calls high low scale)
open InitDecay (parameter)
open InitLaunch (Domain)
open InitSchedule (size)
open InitCapacity (factor)
variable {L M r v A i J : ℕ} {C : ℝ}

def level (L r J i : ℕ) := InitSchedule.size (base L r) (J-(i+1))

def bridges (L M r J : ℕ) :=
  (List.range J).map fun i => bridgeKey M (level L r J i)

theorem level_fast {α : Type} [Data α] {l u j t : α → ℕ}
    (hl : Fast l) (hu : Fast u) (hj : Small j) (ht : Small t) :
    Fast (fun x => level (l x) (u x) (j x) (t x)) := by
  unfold level InitSchedule.size
  exact nprod (A2TMSqrt.power (hj.sub (ht.add (Small.const 1)))) (base_fast hl hu)

theorem bridgeKey_fast {α : Type} [Data α] {m j : α → ℕ}
    (hm : Fast m) (hj : Fast j) : Fast (fun x => bridgeKey (m x) (j x)) := by
  unfold bridgeKey
  exact TMPair.pair.comp ((EffectiveLibraryBinary.nat_sub.comp (hm.pair (fast_const 1))).pair hj)

theorem bridges_fast {α : Type} [Data α] {l m u j : α → ℕ}
    (hl : Fast l) (hm : Fast m) (hu : Fast u) (hj : Small j) :
    Fast (fun x => TMList.Rows.mk (bridges (l x) (m x) (u x) (j x))) := by
  have x := fast_id (α:=α × Ix)
  have hs := level_fast (hl.comp x.fst) (hu.comp x.fst) (hj.comp x.fst) (Small.of_fast x.snd)
  unfold bridges
  exact hj.tabulate (f:=fun x i => bridgeKey (m x) (level (l x) (u x) (j x) i))
    (bridgeKey_fast (hm.comp x.fst) hs)

theorem paired (L M r v : ℕ) (hi : i < J) :
    let j := level L r J i
    (bridges L M r J)[i]? = some (bridgeKey M j) ∧
    (calls L M r v J)[2*i]? = some (high M v L j) ∧
    (calls L M r v J)[2*i+1]? = some (low M v L j) ∧
    (high M v L j).z = (low M v L j).z := by
  refine ⟨?_,?_,?_,rfl⟩
  · rw [bridges,List.getElem?_map,List.getElem?_eq_getElem (by simpa),List.getElem_range]
    rfl
  · rw [request_eq _ _ _ _ _ _ (by omega),requestAt,if_pos (by omega)]
    simp only [show 2*i/2 = i by omega,show 2*i%2 = 0 by omega,
      if_true,decode_high,level]
  · rw [request_eq _ _ _ _ _ _ (by omega),requestAt,if_pos (by omega)]
    simp only [show (2*i+1)/2 = i by omega,if_neg (show (2*i+1)%2 ≠ 0 by omega),
      decode_low,level]

theorem level_bounds (h : Input L M r v) (hi : i < explicitJ L M r A) :
    let j := level L r (explicitJ L M r A) i
    2 ≤ j ∧ base L r ≤ j ∧ 2*j+M ≤ 2^initialWidth L M r A := by
  obtain ⟨_,_,hr,_⟩ := RowHalvingScale.data h
  let k := explicitJ L M r A-(i+1)
  have hd := RowHalving.base_le (base L r) k
  have hk : k+1 ≤ explicitJ L M r A := by unfold k; omega
  have hs : InitSchedule.size (base L r) (k+1) ≤
      InitSchedule.size (base L r) (explicitJ L M r A) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [RowHalving.size_next] at hs
  have ht := (schedule L M r A (by omega)).2.2.2.2
  exact ⟨hr.trans ((Nat.le_add_right _ _).trans hd),hd,(Nat.add_le_add_right hs M).trans ht⟩

theorem level_parameter (h : Input L M r v) (hl : 4 ≤ L)
    (hi : i < explicitJ L M r A) :
    let j := level L r (explicitJ L M r A) i
    Real.exp (-Real.pi*(high M v L j).z) = parameter (L^5) j L ∧
      Real.exp (-Real.pi*(low M v L j).z) = parameter (L^5) j L := by
  let J := explicitJ L M r A
  let k := J-(i+1)
  have hk : k < J := by change i < J at hi; unfold k; omega
  have hr := (RowHalvingScale.data h).2.2.1
  have hs := (schedule L M r A (by omega)).2.2.2.2
  have he := (RowHalving.parameters hl h.large h.narrow h.area k hk hs).2.1
  exact ⟨he,he⟩

end FourierSchur.RowHalvingPrint

end
end

-- Row Halving Print Physical
section

/-! The physical shrink acts on the packed encoding with the same coefficients
as HalfPhysical. We relate the original and packed registers by zero-DAG-cost
rewirings in both directions. The printed gate sequence, with its own space,
gate and error bounds, uses the fixed packed order throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5600
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.RowHalvingPrint
open Model NandCompiler
open HalfRoute (Layout Ix data extend)
open HalfOverlap (image expanded expanded_sum)
open InitLaunch (Domain)
open InitPromise (coeff)
open InitDecay (parameter)
open GateBounds (load)
open BitCircuit (HasCost code)
variable {M d j r v b B : ℕ} {A C L : ℝ}

def unpack (x : PairBlock M d) : HalfRoute.Layout M d :=
  ((x.1.1,x.1.2.data),(x.2.1,x.2.2.data))

theorem unpack_packed (x : HalfRoute.Layout M d) : unpack (packed x) = x := rfl

theorem repack (M d : ℕ) :
    HasCost (@packed M d) 0 ∧ HasCost (@unpack M d) 0 := by
  have h : HasCost (@packedSide M d) 0 :=
    (HasCost.fst _ _).pair ((LabelConversion.pack_cost_zero M (Fin d)).comp (HasCost.snd _ _))
  have g : HasCost (fun x : Block M d => (x.1,x.2.data)) 0 :=
    (HasCost.fst _ _).pair ((LabelConversion.unpack_cost_zero M (Fin d)).comp (HasCost.snd _ _))
  exact ⟨(h.comp (HasCost.fst _ _)).pair (h.comp (HasCost.snd _ _)),
    (g.comp (HasCost.fst _ _)).pair (g.comp (HasCost.snd _ _))⟩

def enc (M : ℕ) (hd : 2 ≤ d) : Ix M d ↪ Bits (pairBits M d) :=
  ⟨fun x => code (packed (data hd x)),
    BitCircuit.Encoding.inj.comp ((Function.LeftInverse.injective
      (show Function.LeftInverse unpack (@packed M d) from unpack_packed)).comp
      (HalfRoute.data_injective hd))⟩

def state (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r v) :=
  load (enc M hd) (image M hr t *ᵥ coeff r x.val)

def wide (hj : 2 ≤ j) (hr : r ≤ j) (h : j ≤ d) (t : ℝ) (x : Domain M r v) :=
  load (enc M (hj.trans h)) (expanded M hr h t *ᵥ coeff r x.val)

theorem exact_on_image (hm : 1 ≤ M) (hj : 2 ≤ j) (hr : r ≤ j) (h : j ≤ d)
    (t : ℝ) (x : Domain M r v)
    (hi : pairBits M d ≤ room M d j) (ho : pairBits M j ≤ room M d j) :
    run (shrink hm d j) (ReachPad hi (wide hj hr h t x)) = ReachPad ho (state hj hr t x) := by
  simp only [wide,state,SignPost.load_eq,expanded_sum,map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : enc M (hj.trans h) (extend h z) =
      code (packed (HalfRoute.widen h (data hj z))) :=
    congrArg (fun y => code (packed y)) (HalfRoute.widened hj h z)
  rw [he]
  exact congrArg (fun y => (image M hr t *ᵥ coeff r x.val) z • y)
    (shrink_run hm h (data hj z) hi ho)

theorem shrink_error (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (x : Domain M r v)
    (hi : pairBits M (2*j) ≤ room M (2*j) j) (ho : pairBits M j ≤ room M (2*j) j) :
    ‖run (shrink hm (2*j) j)
        (ReachPad hi (state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)) -
      ReachPad ho (state hj (by omega) (parameter B j L) x)‖ ≤ Real.exp (-A*L) := by
  rw [← exact_on_image hm hj (by omega : r ≤ j) (by omega : j ≤ 2*j)
    (parameter B j L) x hi ho,← map_sub,← map_sub,
    (run _).norm_map,LinearIsometry.norm_map]
  have h := (HalfPhysical.loss_norm hj hb hr (show 0 < L by linarith) x).trans
    (HalfParams.loss ha hc hl hM)
  rw [state,wide,HalfPhysical.difference,Coherent.load_norm]
  rwa [HalfPhysical.state,HalfPhysical.wide,HalfPhysical.difference,Coherent.load_norm] at h

theorem shrink_cost (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 2*j+M ≤ 2^b) :
    room M (2*j) j ≤ 12*M*(b+1) ∧
      (shrink hm (2*j) j).length ≤ 48*M*(b+1) := by
  have half (d : ℕ) (h : d ≤ 2*j) : pairBits M d ≤ 4*M*b := by
    have h₁ : headBits M ≤ b := Nat.clog_le_of_le_pow (by omega)
    have h₂ : Nat.clog 2 d ≤ b := Nat.clog_le_of_le_pow (by omega)
    unfold pairBits sideBits
    nlinarith only [h₁,Nat.le_mul_of_pos_left b hm,Nat.mul_le_mul_left M h₂]
  have ht := (shrink_fee hm (2*j) j).2
  unfold room
  have ha := half j (by omega)
  have hb' := half (2*j) le_rfl
  refine ⟨?_,ht.trans ?_⟩
  · rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_assoc] at ha hb'
    omega
  · rw [Nat.mul_assoc 48,Nat.mul_add M,Nat.mul_one]
    rw [Nat.mul_assoc] at ha hb'
    omega

end FourierSchur.RowHalvingPrint

/-! Explicit cost of interfacing the packed uniform circuit with the older
BitCircuit.loc wire convention. These two changes of wire order are charged
separately. Their existence does not assume any particular enumeration
chosen by Fintype.equivFinOfCardEq. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 5600
namespace FourierSchur.RowHalvingPrint
open Model NandCompiler
open HalfRoute (Ix data)
open RoutingCircuit (From)
open HalfOverlap (image)
open InitLaunch (Domain)
open InitPromise (coeff)
open InitDecay (parameter)
open BitCircuit (width code)
variable {M d j r v b B : ℕ} {A C L : ℝ}

theorem reindex_cost (hm : 1 ≤ M) (hd : 2 ≤ d) (hw : d+M ≤ 2^b) :
    192*(0+0)+3*(width (HalfRoute.Layout M d)+width (PairBlock M d)) ≤ 24*M*b := by
  have hs : width (HalfRoute.Side M d) = sideBits M d := HalfRoute.width_side M d
  have h₁ : headBits M ≤ b := Nat.clog_le_of_le_pow (by omega)
  have h₂ : Nat.clog 2 d ≤ b := Nat.clog_le_of_le_pow (by omega)
  change 192*(0+0)+3*(width (HalfRoute.Side M d)+width (HalfRoute.Side M d)+
    (sideBits M d+sideBits M d)) ≤ _
  rw [hs]
  unfold sideBits
  nlinarith only [h₁,Nat.le_mul_of_pos_left b hm,Nat.mul_le_mul_left M h₂]

theorem by_label (hm : 1 ≤ M) (hd : 2 ≤ d) (hw : d+M ≤ 2^b) :
    Reach (fun x : Ix M d => ket (HalfRoute.enc M d hd x))
      (fun x => ket (enc M hd x)) (24*M*b) := by
  have f : From (@data M d hd) (fun z => packed (data hd z)) 0 :=
    ⟨packed,(repack M d).1,fun _ => rfl⟩
  have g : From (fun z : Ix M d => packed (data hd z)) (data hd) 0 :=
    ⟨unpack,(repack M d).2,fun z => unpack_packed (data hd z)⟩
  exact (Reach.of_from f g).mono (reindex_cost hm hd hw)

theorem by_state (hm : 1 ≤ M) (hd : 2 ≤ d) (hr : r ≤ d) (hw : d+M ≤ 2^b) (t : ℝ) :
    Reach (fun x : Domain M r v => HalfPhysical.state hd hr t x)
      (state hd hr t) (24*M*b) := by
  have f := (by_label hm hd hw).reindex (fun z : Σ _ : Domain M r v, Ix M d => z.2)
  have h := @Reach.sum (Domain M r v) _ _ _ (fun _ => Ix M d) (fun _ => inferInstance)
    _ _ f (fun x z => (image M hr t *ᵥ coeff r x.val) z)
  unfold state HalfPhysical.state
  simp only [SignPost.load_eq]
  exact h

theorem packed_step (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Close (fun x : Domain M r v =>
        state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)
      (state hj (by omega) (parameter B j L)) (48*M*(b+1)) (Real.exp (-A*L)) := by
  obtain ⟨hu,hf⟩ := shrink_cost hm hj hw
  have h₁ : pairBits M (2*j) ≤ room M (2*j) j := by unfold room; omega
  have h₂ : pairBits M j ≤ room M (2*j) j := by unfold room; omega
  have he : room M (2*j) j ≤ 48*M*(b+1) :=
    hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  exact ⟨_,h₁,h₂,he.trans (Nat.le_add_left _ _),he.trans (Nat.le_add_left _ _),
    shrink hm (2*j) j,hf,fun x => shrink_error hm hj hb hr ha hc hl hM x h₁ h₂⟩

theorem original_step (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Close (fun x : Domain M r v =>
        HalfPhysical.state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)
      (HalfPhysical.state hj (by omega) (parameter B j L))
      (96*M*(b+1)) (Real.exp (-A*L)) := by
  have h₁ := by_state (v:=v) hm (by omega : 2 ≤ 2*j) (by omega : r ≤ 2*j)
    hw (parameter B j L)
  have h₂ := by_state (v:=v) hm hj (by omega : r ≤ j) (by omega : j+M ≤ 2^b)
    (parameter B j L)
  have hs := packed_step (v:=v) hm hj hb hr hw ha hc hl hM
  have h := (h₁.close.trans hs).trans h₂.symm.close
  rw [zero_add,add_zero] at h
  exact h.mono (by nlinarith only [Nat.zero_le M]) le_rfl

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Chronology Frame Bank
section

/-! # Two exact reversible encoders sharing one work register -/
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

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

def frameRoom (n : ℕ) := W n + W n + 3
theorem frameRoom_fast : Fast frameRoom :=
  nplus (nplus recordSize_fast recordSize_fast) (fast_const 3)

theorem imagePos (hk : 2≤k) : 0<k*bits k :=
  Nat.mul_pos (by omega) (digits_pos (by omega))
theorem labelPos (hk : 2≤k) : 0<labelBits k := by
  have he : 0<SmallValid.bits k := by
    by_contra! h
    have h₁ : k ≤ 2^SmallValid.bits k := Nat.le_pow_clog (by decide) k
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at h₁
    omega
  change 0<pathSpan k + pathSpan k
  unfold pathSpan rawStride
  have hp : 0<k := by omega
  positivity
theorem framePos (hk : 2≤k) (h : k≤n) : 0<W n :=
  Nat.mul_pos (Nat.succ_pos _) (digits_pos (by omega))

theorem imageFits (h : k≤n) : k*bits k ≤ W n :=
  Nat.mul_le_mul (show k≤n*4+1 by omega) (split_mono h)
theorem labelFits (h : k≤n) : labelBits k ≤ W n := by
  have ha := coordBits_le h
  have hb := Nat.mul_le_mul h ha
  change k*(SmallValid.bits k+SmallValid.bits k)+k*(SmallValid.bits k+SmallValid.bits k)
    ≤ (n*4+1)*bits n
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_right_comm n 4,Nat.one_mul]
  omega

theorem frameBound : W n ≤ frameRoom n := by unfold frameRoom; omega
theorem imageBound (h : k≤n) : W n+k*bits k+2 < frameRoom n := by
  have := imageFits h
  unfold frameRoom; omega
theorem labelBound (h : k≤n) : W n+labelBits k+2 < frameRoom n := by
  have := labelFits h
  unfold frameRoom; omega

def inputCodec (hk : 2≤k) (h : k≤n) :=
  wireBridge (tapRule (readImages_safe h)) (tapRule (emitImages_safe n k))
    (framePos hk h) (imagePos hk) (imageBound h)
def labelCodec (hk : 2≤k) (h : k≤n) :=
  wireBridge (tapRule (gatherLabel_safe h)) (tapRule (emitTableau_safe n k))
    (framePos hk h) (labelPos hk) (labelBound h)

theorem frame_fee (n : ℕ) : 24*2+W n+2*W n ≤ SmallConvert.rowCost n := by
  change 24*2+(n*4+1)*bits n+2*((n*4+1)*bits n) ≤ 100000*(n+1)*(bits n+1)^3
  ring_nf
  omega

theorem inputCodec_fee (hk : 2≤k) (h : k≤n) : (inputCodec hk h).length ≤ SmallConvert.rowCost n :=
  (wireBridge_fee (tapRule (readImages_safe h)) (tapRule (emitImages_safe n k)) (framePos hk h) (imagePos hk) (imageBound h)).2.trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (imageFits h)) _).trans (frame_fee n))
theorem labelCodec_fee (hk : 2≤k) (h : k≤n) : (labelCodec hk h).length ≤ SmallConvert.rowCost n :=
  (wireBridge_fee (tapRule (gatherLabel_safe h)) (tapRule (emitTableau_safe n k)) (framePos hk h) (labelPos hk) (labelBound h)).2.trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (labelFits h)) _).trans (frame_fee n))

theorem inputCodec_run (hk : 2≤k) (h : k≤n) (g : Perm k) :
    run (inputCodec hk h) (ReachPad frameBound (ket (records h (imageCols g)))) =
      ReachPad ((imageFits h).trans frameBound) (ket (imageBits (bits k) g)) :=
  wireBridge_run _ _ _ _ _ (readImages_run h g) (emitImages_run h g)
theorem labelCodec_run (hk : 2≤k) (h : k≤n) (L : FourierLabel k) :
    run (labelCodec hk h) (ReachPad frameBound (ket (records h (FourierCode.coords L)))) =
      ReachPad ((labelFits h).trans frameBound) (ket (code (label L))) :=
  wireBridge_run _ _ _ _ _ (gatherLabel_run h L) (emitTableau_run h L)

end FourierSchur.SmallUniform

end
end

-- Permutation Network
section

/-! The machine address of every T gate used by Algorithm 5.3. The
dagger is an instruction on a circuit and is deliberately not part of
its address. Both occurrences at a level use one rational parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PermutationNetwork
open EffectiveLibraryBits A2TM
open RowHalvingPrint (Token levelToken rowToken decode callCode binaryPair_fast requestAt)
open RowHalvingScale (Input Valid base calls)

def key (N : ℕ) (a : Token) :=
  Nat.pair (Nat.pair N a.1.1)
    (Nat.pair (Nat.pair a.1.2.1 a.1.2.2.1)
      (Nat.pair a.2.1 (Nat.pair a.2.2.1 a.2.2.2)))

theorem key_fast {α : Type} [Data α] {N : α → ℕ} {a : α → Token}
    (hN : Fast N) (ha : Fast a) : Fast (fun i => key (N i) (a i)) := by
  unfold key
  exact binaryPair_fast (binaryPair_fast hN ha.fst.fst)
    (binaryPair_fast (binaryPair_fast ha.fst.snd.fst ha.fst.snd.snd.fst)
      (binaryPair_fast ha.snd.fst (binaryPair_fast ha.snd.snd.fst ha.snd.snd.snd)))

variable {L M r v J N : ℕ} {x : Token}

theorem fraction (h : Input L M r v) (hx : x ∈ callCode L M r v J) :
    0 < x.2.2.2 ∧ x.2.2.2 ≤ (decode x).D := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,hr,_,_,hd,_⟩ := RowHalvingScale.data h
  by_cases hi : i < 2*J
  · let j := InitSchedule.size (base L r) (J-(i/2+1))
    have hj : r ≤ j := (Nat.le_add_right _ _).trans (RowHalving.base_le _ _)
    have hh : 0 < 2*j ∧ 2*j ≤ 3*(2*j) := by omega
    simp only [requestAt,if_pos hi]
    split <;> exact hh
  · rw [requestAt,if_neg hi]
    change 0 < RowRecursionPrice.delta L r ∧ RowRecursionPrice.delta L r ≤ base L r + v
    unfold base
    omega

theorem denominator (h : Input L M r v) (hx : x ∈ callCode L M r v J)
    (hv : Valid M r N (decode x)) :
    0 < x.2.2.2 ∧ (x.2.2.2:ℝ) ≤ 2*Real.exp N := by
  obtain ⟨hp,hs⟩ := fraction h hx
  obtain ⟨_,_,_,_,_,_,_,_,_,hD,_⟩ := hv
  exact ⟨hp,(Nat.cast_le.mpr hs).trans (hD.trans (by linarith [Real.exp_pos (N:ℝ)]))⟩

theorem exists_key (h : Input L M r v) {c : RowHalvingScale.Call} (hc : c ∈ calls L M r v J)
    (hv : Valid M r N c) :
    ∃ a : Token, a ∈ callCode L M r v J ∧ decode a = c ∧
      c.z = -((a.2.2.1:ℝ)/a.2.2.2) ∧ 0 < a.2.2.2 ∧ (a.2.2.2:ℝ) ≤ 2*Real.exp N := by
  rw [← RowHalvingPrint.callCode_eq] at hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact ⟨a,ha,rfl,rfl,denominator h ha hv⟩

end FourierSchur.PermutationNetwork

end
end

-- Row Halving Print Complete
section

/-! The schedule, all signed requests and the intervening shrink programs
for Algorithm 5.3 are generated on the same job input. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowHalvingPrint
open Model Model.Generation EffectiveLibraryBits A2TM SmallEraseTM
open SmallUniform (nprod)
open RowHalvingScale (Input base calls high low scale)
open InitDecay (parameter)
open InitLaunch (Domain)
open InitSchedule (size)
open InitCapacity (factor)
variable {L M r v A i J : ℕ} {C : ℝ}

def program (A : ℕ) (C : ℝ) (q : Job) :=
  (produce A C q,TMList.Rows.mk (bridges q.1.val q.2.1 q.2.2.1
    (explicitJ q.1.val q.2.1 q.2.2.1 A)))

theorem program_fast (A : ℕ) (C : ℝ) : Fast (program A C) := by
  have q := fast_id (α:=Job)
  have hL := Small.of_fast q.fst
  have hM := q.snd.fst
  have hr := q.snd.snd.fst
  exact (produce_fast A C).pair (bridges_fast hL.binary hM hr
    (explicitJ_small hL hM hr (Small.const A)))

def loadKeys (A : ℕ) (C : ℝ) (q : Job) :=
  ((produce A C q).2.vals.map fun y => Nat.pair (RowHalvingScale.digits A C q.1.val) y.2)

theorem loadKeys_fast (A : ℕ) (C : ℝ) :
    Fast (fun q => TMList.Rows.mk (loadKeys A C q)) := by
  have h := fast_id (α:=Job × Digital)
  have hp := (digits_small A C (Small.of_fast h.fst.fst)).binary
  exact mapped_fast (α:=Job) (β:=Digital) (γ:=ℕ) (l:=fun q => (produce A C q).2.vals)
    (f:=fun q y => Nat.pair (RowHalvingScale.digits A C q.1.val) y.2)
    (produce_fast A C).snd (binaryPair_fast hp h.snd.snd)

theorem loadKeys_eq (A : ℕ) (C : ℝ) (L M r v : ℕ) :
    loadKeys A C (⟨L⟩,M,r,v) =
      (callCode L M r v (explicitJ L M r A)).map (clockKey (RowHalvingScale.digits A C L)) := by
  have he (p : ℕ) : (fun y : Digital => Nat.pair p y.2) ∘ digitize p = clockKey p := by
    funext b
    simp only [Function.comp_apply,digitize,clockKey]
  simp only [loadKeys,produce,tape,List.map_map,he]

theorem bridge_round (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hc : 0 ≤ C) (hl : (A:ℝ)+C+2 ≤ L)
    (hi : i < explicitJ L M r A) :
    let j := level L r (explicitJ L M r A) i
    let b := initialWidth L M r A
    let t := parameter (L^5) j L
    ∃ (hm : 1 ≤ M) (hj : 2 ≤ j) (hr : r ≤ j)
      (hx : pairBits M (2*j) ≤ room M (2*j) j) (hy : pairBits M j ≤ room M (2*j) j),
      (⟨bridgeRoom (bridgeKey M j),bridge (bridgeKey M j)⟩ : Σ n, Circuit n) =
        ⟨room M (2*j) j,shrink hm (2*j) j⟩ ∧
      room M (2*j) j ≤ 12*M*(b+1) ∧ (shrink hm (2*j) j).length ≤ 48*M*(b+1) ∧
      ∀ x : Domain M r v, ‖run (shrink hm (2*j) j)
        (ReachPad hx (state (by omega : 2 ≤ 2*j) (by omega) t x)) -
        ReachPad hy (state hj hr t x)‖ ≤ Real.exp (-(A:ℝ)*L) := by
  intro j b t
  obtain ⟨hs,_,_,hm,_⟩ := RowHalvingScale.data h
  obtain ⟨hj,hr,hw⟩ := level_bounds h hi
  have hp := le_trans (by decide : 1 ≤ 2) hm
  have hb := shrink_cost hp hj hw
  have hx : pairBits M (2*j) ≤ room M (2*j) j := by unfold room; omega
  have hy : pairBits M j ≤ room M (2*j) j := by unfold room; omega
  refine ⟨hp,hj,(Nat.le_add_right _ _).trans hr,hx,hy,
    bridge_eq hp j,hb.1,hb.2,fun x => ?_⟩
  exact shrink_error hp hj (by omega : 1 ≤ L^5) hr (Nat.cast_nonneg (α:=ℝ) A)
    hc hl (RowHalvingScale.terminal_scale h ha).1 x hx hy

end FourierSchur.RowHalvingPrint

end
end

-- Permutation Network Loop
section

/-! The halving loop uses the packed shrink gate list between the two
transformations. Its two reindexing gates are billed separately. If
the shrink is installed as a device, its tag may be tracked as well.
The ordinary budget covers both modes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PermutationNetwork
open RowHalvingScale
open RowHalving (loss stepFee base_le size_next price)
open QueryPhysical (Library Billed Extended)
open InitSchedule (size)
open InitLaunch (Domain)
open InitDecay (parameter)
open HalfPhysical (state)
open RowHalvingPrint (shrink shrink_cost pairBits room)
variable {M v r d B j b J : ℕ} {A C L g g' : ℝ} {lib : Library} {a u l : List ℕ}

def ShrinkBill (lib : Library) (M j : ℕ) (l : List ℕ) :=
  ∀ hm : 1 ≤ M, ∃ k ≤ (shrink hm (2*j) j).length,
    Billed (Extended lib) (shrink hm (2*j) j) k l

theorem regular (lib : Library) (M j : ℕ) : ShrinkBill lib M j [] :=
  fun _ => ⟨_,le_rfl,.gates _⟩

theorem packed (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (bill : ShrinkBill lib M j l) :
    Trace lib (fun x : Domain M r v =>
        state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)
      (state hj (by omega) (parameter B j L))
      ((200000*M*(b+1):ℕ):ℝ) (loss A L) l := by
  have h₁ := RowHalvingPrint.by_state (v:=v) hm (by omega : 2 ≤ 2*j)
    (by omega : r ≤ 2*j) hw (parameter B j L)
  have h₂ := RowHalvingPrint.by_state (v:=v) hm hj (by omega : r ≤ j)
    (by omega : j+M ≤ 2^b) (parameter B j L)
  have hmid : Trace lib (fun x : Domain M r v =>
      RowHalvingPrint.state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)
      (RowHalvingPrint.state hj (by omega) (parameter B j L))
      ((48*M*(b+1):ℕ):ℝ) (loss A L) l := by
    obtain ⟨k,hk,hpaid⟩ := bill hm
    have hi : pairBits M (2*j) ≤ room M (2*j) j := by unfold room; omega
    have ho : pairBits M j ≤ room M (2*j) j := by unfold room; omega
    exact ⟨_,hi,ho,shrink hm (2*j) j,k,Nat.cast_le.mpr (hk.trans (shrink_cost hm hj hw).2),
      hpaid,fun x => RowHalvingPrint.shrink_error hm hj hb hr ha hc hl hM x hi ho⟩
  have all := ((Trace.local_gates lib h₁.close.routed).trans hmid).trans
    (Trace.local_gates lib h₂.symm.close.routed)
  rw [zero_add,add_zero,List.nil_append,List.append_nil] at all
  refine all.mono ?_ le_rfl
  push_cast
  have hM' := Nat.cast_nonneg (α:=ℝ) M
  nlinarith only [hM',mul_nonneg hM' (Nat.cast_nonneg (α:=ℝ) b)]

theorem packed_pair (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (high : Shift lib M (2*j) v (by omega) (parameter B j L) g (loss A L) a)
    (bill : ShrinkBill lib M j l)
    (low : Shift lib M j v (by omega) (parameter B j L) g' (loss A L) u) :
    Trace lib (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
      (state hj (by omega) 1) (stepFee M b g g') (loss A L + loss A L + loss A L) (a ++ l ++ u.reverse) := by
  have top := transform (by omega : 2 ≤ 2*j) (by omega : r ≤ 2*j) high
  have bot := transform hj (by omega : r ≤ j) low
  exact (top.trans (packed (by omega) hj hb hr hw ha hc hl hM bill)).trans bot.symm

theorem packed_loop (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ d) (hw : size d J + M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (G H : ℕ → ℝ) (U V W : ℕ → List ℕ)
    (bills : ∀ i < J, ShrinkBill lib M (size d i) (W i))
    (calls : Receipts lib U V M v B d A L G H J hd) :
    Trace lib (fun x : Domain M r v =>
        state (hd.trans (base_le d J)) (by have := base_le d J; omega) 1 x)
      (state hd (by omega) 1) (price M b G H J)
      (J * (loss A L + loss A L + loss A L)) (history (fun i => U i ++ W i) V J) := by
  induction J with
  | zero =>
    have hi := Trace.local_gates lib (Reach.refl (fun x : Domain M r v => state hd (by omega) 1 x)).close.routed
    have he : size d 0 = d := by simp [size]
    refine cast_alphabet (hd':=hd) (hr':=(by omega : r ≤ d)) he ?_
    simpa only [history,price,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul] using hi
  | succ i ih =>
    have he := size_next d i
    have hi := base_le d i
    have hi' : size d i + M ≤ 2^b := by omega
    have next := ih hi' (fun k hk => bills k (by omega)) (fun l hl => calls l (by omega))
    obtain ⟨top,bot⟩ := calls i (by omega)
    have this := packed_pair hm (hd.trans hi) hb (hr.trans hi)
      (by omega : 2 * size d i + M ≤ 2^b) ha hc hl hM top (bills i (by omega)) bot
    have result := this.trans next
    rw [history,price,Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm (stepFee _ _ _ _) _,add_comm (loss A L + loss A L + loss A L) _] at result
    refine cast_alphabet (hd':=(by omega : 2 ≤ 2*size d i))
      (hr':=(by omega : r ≤ 2*size d i)) he ?_
    exact result

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Frame Print
section

/-! # One Turing machine for each exact encoding change in both directions -/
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

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

theorem inputCodec_print (hl : Fast l) (he : Fast e) (hk : ∀ q, 2≤e q) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => frameRoom (l q)) (fun q => inputCodec (hk q) (h q)) := by
  have hi := hl.comp TMPair.unpair.fst
  have hj := he.comp TMPair.unpair.fst
  exact wireBridge_print (r:=fun q => tapRule (readImages_safe (h q)))
    (s:=fun q => tapRule (emitImages_safe (l q) (e q))) (recordSize_fast.comp hl)
    (imageSize_fast.comp he) (fast_const 2) (frameRoom_fast.comp hl)
    (tapRule_print _ (readImages_fast hi hj)) (tapRule_print _ (emitImages_fast hi hj))
    (fun q => framePos (hk q) (h q)) (fun q => imagePos (hk q)) (fun q => imageBound (h q))

theorem labelCodec_print (hl : Fast l) (he : Fast e) (hk : ∀ q, 2≤e q) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => frameRoom (l q)) (fun q => labelCodec (hk q) (h q)) := by
  have hi := hl.comp TMPair.unpair.fst
  have hj := he.comp TMPair.unpair.fst
  exact wireBridge_print (r:=fun q => tapRule (gatherLabel_safe (h q)))
    (s:=fun q => tapRule (emitTableau_safe (l q) (e q))) (recordSize_fast.comp hl)
    (labelBits_fast.comp he) (fast_const 2) (frameRoom_fast.comp hl)
    (tapRule_print _ (gatherLabel_fast hi hj)) (tapRule_print _ (emitTableau_fast hi hj))
    (fun q => framePos (hk q) (h q)) (fun q => labelPos (hk q)) (fun q => labelBound (h q))

theorem frame_print_both (hl : Fast l) (he : Fast e) (hk : ∀ q, 2≤e q) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => frameRoom (l q)) (fun q => inputCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (inputCodec (hk q) (h q))) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => labelCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (labelCodec (hk q) (h q))) :=
  ⟨inputCodec_print hl he hk h,TMAdjoint.uniform_dagger (inputCodec_print hl he hk h),
    labelCodec_print hl he hk h,TMAdjoint.uniform_dagger (labelCodec_print hl he hk h)⟩

end FourierSchur.SmallUniform

end
end

-- Row Extension Keys
section

/-! Recover the four actual layer gates from the binary row request.
Every use retains its slot transcript, physical transcript and action
on arbitrary superpositions. Repeated requests are charged in order. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice RowRecursionLedger
open RowHalvingScale (Bounded)
variable {V T : ℕ → Σ n, Circuit n} {lib : Library}
  {N N₀ t e L M u s w B G R : ℕ} {A δ H ε : ℝ} {bills : Change → List ℕ}

theorem key_eq (N : ℕ) {L M u s w : ℕ} {c : Change} (hc : c ∈ changes L M u s w) :
    Rows.key N L M u s w c =
      PermutationNetwork.key N (RowHalvingPrint.rowToken L u s w (RowHalvingPrint.pack c)) := by
  change _ = Nat.pair (Nat.pair N c.cap)
    (Nat.pair (Nat.pair c.alphabet c.limit) (Nat.pair (s+w) (Nat.pair (L^2) (delta L u))))
  rw [Rows.cap hc]
  rfl

def emit (bills : Change → List ℕ) (a : Change) :=
  if a.inverse then (bills a).reverse else bills a

def Book (V T : ℕ → Σ n, Circuit n) (lib : Library) (N L M u s w B R : ℕ)
    (H ε : ℝ) (bills : Change → List ℕ) : Prop :=
  (∀ a ∈ changes L M u s w,
    Trace V lib N M a.alphabet (s+w) B H (T (Rows.key N L M u s w a)) (bills a) ∧
    ∀ hd : 1 ≤ a.alphabet, Acts (T (Rows.key N L M u s w a)) M a.alphabet a.limit hd
      (Real.exp (-Real.pi * deformation L u)) ε) ∧
  Bounded (4*B) H ((changes L M u s w).flatMap (emit bills)) ∧
  ((changes L M u s w).map (Rows.cost T N L M u s w)).sum ≤ 4*B*(1+R)

theorem issue (hT : Rows52 V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ) :
    ∃ bills, Book V T lib N L M u s w (M*N^e) R
      (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (tolerance A L) bills := by
  obtain ⟨_,b,f,m,p,g⟩ := hT N hn L M u s w A lib G R δ h ha hA hm hs hg hi
  exact ⟨b,f,⟨m,p⟩,g⟩

theorem Book.shifts (b : Book V T lib N L M u s w B R H ε bills) :
    BilledSupply lib L M u s w (fun _ => B) ε bills := by
  intro a ha hd
  rw [Rows.cap ha]
  exact (b.1 a ha).1.shift ((b.1 a ha).2 hd)

theorem Book.bounded (b : Book V T lib N L M u s w B R H ε bills) :
    ∀ a ∈ changes L M u s w, Bounded B H (bills a) :=
  fun a ha => (b.1 a ha).1.bounded

theorem Book.exact_price (b : Book V T lib N L M u s w B R H ε bills) :
    Supply L M u s w (fun a => Rows.cost T N L M u s w a) ε := by
  intro a ha hd
  dsimp only
  rw [Rows.cap ha, Rows.cost_eq]
  exact ((b.1 a ha).2 hd).change

theorem Book.script (b : Book V T lib N L M u s w B R H ε bills)
    {E W : ℕ} {HE HW : ℝ} {lE lF : List ℕ} (he : Bounded E HE lE) (hf : Bounded W HW lF) :
    Bounded (4*B+3*W+E) (max H (max HE HW)) (fullScript L M u s w bills lE lF) :=
  mixed_bound b.bounded he hf

theorem order (L M u s w : ℕ) (bills : Change → List ℕ) (lE lF : List ℕ) :
    ∃ a b : List Change, changes L M u s w = a ++ b ∧ a.length = 2 ∧ b.length = 2 ∧
      fullScript L M u s w bills lE lF = a.flatMap (emit bills) ++
        (triple lF).reverse ++ lE ++ b.flatMap (emit bills) := by
  refine ⟨[⟨M,u,w,false⟩,⟨M,2*delta L u,width M u w,true⟩],
    [⟨M,rows L u s,width M u w,false⟩,⟨M,s,w,true⟩],rfl,rfl,rfl,?_⟩
  simp [fullScript,RowRecursionLedger.chain,emit,List.append_assoc]

theorem occurrence_sum (L M u s w : ℕ) (bills : Change → List ℕ)
    (lE lF : List ℕ) (f : ℕ → ℝ) :
    ((fullScript L M u s w bills lE lF).map f).sum =
      (((changes L M u s w).flatMap bills).map f).sum +
        3*(lF.map f).sum + (lE.map f).sum := by
  simp only [fullScript,RowRecursionLedger.chain,triple,changes,List.flatMap_cons,List.flatMap_nil,
    List.map_append,List.map_reverse,List.map_nil,List.sum_append,List.sum_reverse,List.sum_nil]
  ring

end FourierSchur.RowExtension

end
end

-- Row Circuit Generator Packet
section

/-! Positive bounded denominator in each physical table entry, on either
the row branch or any halving level including the inverse extension. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open RecursionNode (Site)
open RecursionNodePrint (tickets)
open RowHalvingPrint (Token decode)
variable {L m W A : ℕ} {q : Site} {x : Token}

theorem fraction (hL : 2 ≤ L) (hq : q.Valid L m W) (hx : x ∈ tickets L m A q) :
    0 < x.2.2.2 ∧ x.2.2.2 ≤ (decode x).D := by
  cases q with
  | small => contradiction
  | leaf => contradiction
  | extend u s v =>
    obtain ⟨_,_,h⟩ := hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,hl,hu,_⟩ := RowRecursionPrice.cut_ok h
    change 0 < RowRecursionPrice.delta L u ∧ RowRecursionPrice.delta L u ≤ s+v
    have he := h.extend
    omega
  | perm r v b =>
    obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hq
    have h : RowHalvingScale.Input L (min m (r*v)) r v :=
      ⟨hL,h₁,h₂,h₃,min_le_right ..⟩
    exact PermutationNetwork.fraction h hx

end FourierSchur.RowCircuitGenerator

end
end

-- Permutation Network Schedule
section

/-! Recover the integer encoding on the exact support of the halving
algorithm. A loop denominator is strictly larger than the terminal D.
This gives the same machine address, including its unreduced fraction,
even after passing through the real-valued mathematical interface. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PermutationNetwork
open RowHalvingPrint (Token Code pack levelToken rowToken decode callCode callCode_eq
  requestAt explicitJ mapped_fast callCode_fast)
open RowHalvingScale (Input Call base calls undo)
open RowRecursionPrice (Change delta)
open EffectiveLibraryBits A2TM
variable {L M r v J N : ℕ} {x : Token}

def recover (L r v : ℕ) (c : Call) : Token :=
  if c.D = base L r + v then rowToken L r (base L r) v (pack c.change)
  else (pack c.change,c.D,4*L^5*L^2,c.D/3)

theorem recover_row (L r v : ℕ) (a : Code) :
    recover L r v (decode (rowToken L r (base L r) v a)) =
      rowToken L r (base L r) v a := by
  unfold recover
  exact (if_pos (show (decode (rowToken L r (base L r) v a)).D = base L r + v from rfl)).trans rfl

theorem recover_level (h : Input L M r v) (j : ℕ) (hj : base L r ≤ j) (b : Bool) :
    recover L r v (decode (levelToken L M j v b)) = levelToken L M j v b := by
  have hb : r ≤ base L r := Nat.le_add_right ..
  have hr := (RowHalvingScale.data h).2.2.1
  have hn := h.narrow
  have hd : 3*(2*j) ≠ base L r + v := by omega
  rw [recover,if_neg (show (decode (levelToken L M j v b)).D ≠ base L r + v from hd)]
  simp only [levelToken,decode,RowHalvingPrint.pack,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem recover_token (h : Input L M r v) (hx : x ∈ callCode L M r v J) :
    recover L r v (decode x) = x := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  by_cases hi : i < 2*J
  · simp only [requestAt,if_pos hi]
    split <;> exact recover_level h _ (RowHalving.base_le ..) _
  · rw [requestAt,if_neg hi]
    exact recover_row ..

theorem recover_list (h : Input L M r v) (J : ℕ) :
    (calls L M r v J).map (recover L r v) = callCode L M r v J := by
  rw [← callCode_eq,List.map_map]
  exact (List.map_congr_left (g:=id) (fun _ hx => recover_token h hx)).trans (List.map_id _)

theorem recover_call (h : Input L M r v) {c : Call} (hc : c ∈ calls L M r v J) :
    recover L r v c ∈ callCode L M r v J ∧ decode (recover L r v c) = c := by
  rw [← callCode_eq] at hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  rw [recover_token h ha]
  exact ⟨ha,rfl⟩

theorem undo_key (N L r v : ℕ) (c : Change) :
    key N (recover L r v (undo L r v c)) =
      Nat.pair (Nat.pair N c.cap) (Nat.pair (Nat.pair c.alphabet c.limit)
        (Nat.pair (base L r+v) (Nat.pair (L^2) (delta L r)))) := by
  rw [recover,if_pos (show (undo L r v c).D = base L r + v from rfl)]
  rfl

def instruction (N : ℕ) (a : Token) := (key N a,a.1.2.2.2)
def script (N L M r v A : ℕ) :=
  (callCode L M r v (explicitJ L M r A)).map (instruction N)

theorem instruction_fast {α : Type} [Data α] {n : α → ℕ} {a : α → Token}
    (hn : Fast n) (ha : Fast a) : Fast (fun x => instruction (n x) (a x)) :=
  (key_fast hn ha).pair ha.fst.snd.snd.snd

theorem script_fast {α : Type} [Data α] {n l m u w a : α → ℕ}
    (hn : Fast n) (hl : Small l) (hm : Fast m) (hu : Fast u) (hw : Fast w) (ha : Small a) :
    Fast (fun i => TMList.Rows.mk (script (n i) (l i) (m i) (u i) (w i) (a i))) := by
  have q := fast_id (α:=α × Token)
  exact mapped_fast (f:=fun i => instruction (n i)) (callCode_fast hl hm hu hw ha)
    (instruction_fast (hn.comp q.fst) q.snd)

theorem script_eq (h : Input L M r v) (N A : ℕ) :
    script N L M r v A = (calls L M r v (explicitJ L M r A)).map
      (instruction N ∘ recover L r v) := by
  rw [script,← recover_list h,List.map_map]

end FourierSchur.PermutationNetwork

end
end

-- Transform Reduction Local
section

/-! Per-occurrence local receipts for Proposition 3.2.  A ticket invokes
the specified machine at its literal binary address. Its inverse reads
the same physical bill in reverse order. A minimal ordinary gate count
witness is chosen only after the circuit and tensor list are fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction
open Model RecursionNode
open QueryPhysical (Library Billed Extended)
open RowHalvingPrint (Token decode)
open RecursionNodePrint (tickets tickets_eq)
open InteractionLayerPrice (peak)
open PermutationNetwork (key)
open RowHalvingScale (Bounded Shift)

def Recorded (V T : ℕ → Σ n, Circuit n) (lib : Library) (L e : ℕ)
    (ts : Token → List ℕ) (x : Token) : Prop :=
  let a := decode x
  InteractionLayerNext.Trace V lib (L^2) a.change.cap a.change.alphabet a.D
    (a.change.cap * (L^2)^e) (peak a.change.cap a.D ((L^2)^e))
    (T (key (L^2) x)) (ts x)

namespace Local
variable {V T : ℕ → Σ n, Circuit n} {lib : Library} {L e m W A J b : ℕ}
  {ts : Token → List ℕ} {x : Token} {q : Site} {w : ℕ → ℝ} {δ : ℝ}

def count (lib : Library) (T : ℕ → Σ n, Circuit n) (L : ℕ) (ts : Token → List ℕ)
    (x : Token) : ℕ :=
  if h : ∃ g, Billed (Extended lib) (T (key (L^2) x)).2 g (ts x) then Nat.find h else 0

def ledger (ts : Token → List ℕ) (x : Token) : List ℕ :=
  if (decode x).change.inverse then (ts x).reverse else ts x

def box (T : ℕ → Σ n, Circuit n) (L : ℕ) (x : Token) : Circuit (T (key (L^2) x)).1 :=
  if (decode x).change.inverse then dagger (T (key (L^2) x)).2 else (T (key (L^2) x)).2

theorem forward (h : Recorded V T lib L e ts x) :
    count lib T L ts x ≤ (decode x).change.cap*(L^2)^e ∧
    Billed (Extended lib) (T (key (L^2) x)).2 (count lib T L ts x) (ts x) := by
  obtain ⟨g,hg,hf,_⟩ := h.2.2.1
  have he : ∃ k, Billed (Extended lib) (T (key (L^2) x)).2 k (ts x) := ⟨g,hf⟩
  rw [count,dif_pos he]
  exact ⟨(Nat.find_min' he hf).trans hg,Nat.find_spec he⟩

theorem bill (h : Recorded V T lib L e ts x) :
    Billed (Extended lib) (box T L x) (count lib T L ts x) (ledger ts x) ∧
    Billed (Extended lib) (dagger (box T L x)) (count lib T L ts x) (ledger ts x).reverse := by
  have hf := (forward h).2
  have hi : Billed (Extended lib) (box T L x) (count lib T L ts x) (ledger ts x) := by
    unfold box ledger
    split
    · exact hf.dagger
    · exact hf
  exact ⟨hi,hi.dagger⟩

theorem charge (h : Recorded V T lib L e ts x) (hw : Weighted lib w) :
    ((box T L x).length:ℝ) ≤ count lib T L ts x + ((ledger ts x).map w).sum ∧
    ((dagger (box T L x)).length:ℝ) ≤ count lib T L ts x +
      ((ledger ts x).reverse.map w).sum :=
  ⟨hw.extend.billed (bill h).1,hw.extend.billed (bill h).2⟩

theorem action (h : Recorded V T lib L e ts x)
    (hd : 1 ≤ (decode x).change.alphabet)
    (ha : InteractionLayerNext.Acts (T (key (L^2) x)) (decode x).change.cap
      (decode x).change.alphabet (decode x).change.limit hd
      (Real.exp (-Real.pi*(decode x).z)) δ) :
    Shift lib (decode x).change.cap (decode x).change.alphabet (decode x).change.limit hd
      (Real.exp (-Real.pi*(decode x).z)) (count lib T L ts x) δ (ts x) := by
  obtain ⟨hn,hn'⟩ := ha
  refine ⟨fun {I} _ f a => (hn' I f a).1,_,hn,hn,_,_,le_rfl,(forward h).2,?_⟩
  intro I inst f a
  exact (hn' I f a).2.1

theorem reverse_ledger (ts : Token → List ℕ) (z : List Token) :
    (z.flatMap (ledger ts)).reverse =
      z.reverse.flatMap (fun x => (ledger ts x).reverse) := by
  induction z with
  | nil => simp
  | cons x z ih =>
    rw [List.flatMap_cons,List.reverse_append,ih,List.reverse_cons,List.flatMap_append,
      List.flatMap_singleton]

theorem bounded (h : Recorded V T lib L e ts x) :
    Bounded ((decode x).change.cap*(L^2)^e)
      (peak (decode x).change.cap (decode x).D ((L^2)^e)) (ledger ts x) := by
  have hc : Bounded ((decode x).change.cap*(L^2)^e)
      (peak (decode x).change.cap (decode x).D ((L^2)^e)) (ts x) := h.2.2.2
  unfold ledger
  split
  · exact hc.flip
  · exact hc

def chunk (lib : Library) (T : ℕ → Σ n, Circuit n) (L m A : ℕ) (ts : Token → List ℕ)
    (q : Site) : Chunk :=
  let z := tickets L m (A+4) q
  ⟨q.cap m,q.divisor m,z.flatMap (ledger ts),(z.map (count lib T L ts)).sum⟩

def rate (L e : ℕ) := L^2 * (L^2)^e

theorem flatten {z : List Token} {M : ℕ} {H : ℝ} {f : Token → ℕ}
    (h : ∀ x ∈ z, f x ≤ M ∧ Bounded M H (ledger ts x)) :
    (z.map f).sum ≤ z.length*M ∧ Bounded (z.length*M) H (z.flatMap (ledger ts)) := by
  induction z with
  | nil => simp [Bounded,QueryPhysical.squares]
  | cons x z ih =>
    obtain ⟨ho,hu⟩ := h x List.mem_cons_self
    obtain ⟨hc,ht⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,Nat.succ_mul,
      Nat.add_comm (_*_)]
    exact ⟨Nat.add_le_add ho hc,hu.join ht⟩

theorem receipt (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (hq : q ∈ program L m W) (ht : timed L m ((A:ℝ)+4) J b q)
    (hr : ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    Receipt m (rate L e) q (chunk lib T L m A ts q) := by
  have hv := (schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  have hd := (geometry q hv).1
  have hmap : (tickets L m (A+4) q).map decode = batch L m J q :=
    tickets_eq (A:=A+4) (b:=b) hv (by simpa using ht)
  let z := tickets L m (A+4) q
  let P := (L^2)^e
  have hu (x : Token) (hx : x ∈ z) :
      count lib T L ts x ≤ q.cap m*P ∧
      Bounded (q.cap m*P) (peak (q.cap m) (q.divisor m) P) (ledger ts x) := by
    have hr' := hr x hx
    have hy : decode x ∈ batch L m J q := by rw [← hmap]; exact List.mem_map_of_mem hx
    obtain ⟨h₁,_,_,h₂,_⟩ := batch_valid hL hw hw' hm he hq ht _ hy
    have hcost := (forward hr').1
    have hbd := bounded hr'
    rw [h₁] at hcost hbd
    refine ⟨hcost,hbd.1,?_⟩
    intro j hj
    exact (hbd.2 j hj).trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hd)
        (Nat.cast_le.mpr h₂))) (by positivity))
  obtain ⟨hgate,hmass,hmax⟩ := flatten hu
  have hn : z.length ≤ L^2 := by
    rw [← List.length_map (f:=decode),hmap]
    exact batch_size hL hb ht
  have hcost : z.length * (q.cap m*P) ≤ q.cap m*rate L e :=
    (Nat.mul_le_mul_right _ hn).trans_eq (by unfold rate P; ring)
  refine ⟨rfl,rfl,hmass.trans hcost,hgate.trans hcost,?_⟩
  intro j hj
  have hp : P ≤ rate L e := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact (hmax j hj).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by positivity))

theorem receipts {J b : Site → ℕ} (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (hr : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    List.Forall₂ (Receipt m (rate L e)) (program L m W)
      ((program L m W).map (chunk lib T L m A ts)) := by
  have hi (q : Site) (hq : q ∈ program L m W) :=
    receipt hL hw hw' hm he hb hq (ht q hq) (hr q hq)
  generalize program L m W = z at hi ⊢
  induction z with
  | nil => exact .nil
  | cons q z ih =>
    exact .cons (hi q List.mem_cons_self)
      (ih (fun r hr' => hi r (List.mem_cons_of_mem q hr')))

end Local
end FourierSchur.TransformReduction
end

end

-- Small Uniform Chronology Frame Program
section

/-! # The printed symmetric Fourier block at an arbitrary larger capacity -/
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

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

def frameExtra (n q : ℕ) := frameRoom n+peelRoom q+work q
def frameWidth (n q : ℕ) := W n+frameExtra n q

theorem frameExtra_fast (hl : Fast l) (he : Fast e) : Fast (fun q => frameExtra (l q) (e q)) :=
  nplus (nplus (frameRoom_fast.comp hl) (peelRoom_fast.comp he)) (work_fast.comp he)
theorem frameWidth_fast (hl : Fast l) (he : Fast e) : Fast (fun q => frameWidth (l q) (e q)) :=
  nplus (recordSize_fast.comp hl) (frameExtra_fast hl he)

theorem roomCodec (n q : ℕ) : frameRoom n ≤ frameWidth n q := by
  unfold frameWidth frameExtra; omega
theorem roomPeel (n q : ℕ) : peelRoom q ≤ frameWidth n q := by
  unfold frameWidth frameExtra; omega
theorem roomQFT (n q : ℕ) : work q ≤ frameWidth n q := by
  unfold frameWidth frameExtra; omega

def packetQFT (hk : 2≤k) (h : k≤n) (q : ℕ) :=
  widen (roomCodec n q) (inputCodec hk h) ++
  widen (roomPeel n q) (peel q) ++
  widen (roomQFT n q) (generatedQFT q) ++
  widen (roomCodec n q) (dagger (labelCodec hk h))

theorem packetQFT_print (hl : Fast l) (he : Fast e) (hf : Fast f)
    (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Uniform parameters (fun q => frameWidth (l q) (f q))
      (fun q => packetQFT (hk q) (h q) (f q)) := by
  have hw := frameWidth_fast hl hf
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform (inputCodec_print hl he hk h) hw (fun q => roomCodec _ _))
    (widen_uniform (uniform_reindex peel_print hf) hw (fun q => roomPeel _ _)))
    (widen_uniform (uniform_reindex generatedQFT_forward hf) hw (fun q => roomQFT _ _)))
    (widen_uniform (TMAdjoint.uniform_dagger (labelCodec_print hl he hk h)) hw
      (fun q => roomCodec _ _))

theorem packetQFT_fee (hk : 2≤k) (h : k≤n) (hq : degree q=k) :
    (packetQFT hk h q).length ≤ (generatedQFT q).length+(n+2)*rowCost n := by
  have hp := peel_fee q
  rw [hq] at hp
  have ht := hp.trans (Nat.mul_le_mul h (SmallConvert.row_mono h))
  have hi := inputCodec_fee hk h
  have ho := labelCodec_fee hk h
  simp only [packetQFT,List.length_append,widen_length,dagger_cost,Nat.add_mul]
  omega

def inSum (h : k≤n) (x : Perm k → ℂ) : Space (W n) :=
  ∑ g, x g • ket (records h (imageCols g))
def outSum (h : k≤n) (x : Perm k → ℂ) : Space (W n) :=
  ∑ L, SmallFourier.transform x L • ket (records h (FourierCode.coords L))

theorem inSum_full (x : Perm n → ℂ) : inSum le_rfl x = Krovi.source x :=
  (Krovi.image_list x).symm
theorem outSum_full (x : Perm n → ℂ) : outSum le_rfl x = Krovi.target x :=
  (Krovi.tableau_pairs x).symm

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Address
section

/-! Physical machine requests use one shared precision L², keeping the
adjoint bit and error exponent separate from the address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open RecursionNodePrint RecursionNode
open RowHalvingPrint (Token decode)
open EffectiveLibraryBits A2TM TMList

abbrev Address := ℕ × Bool × ℕ
def address (L : ℕ) (z : Ticket) : Address :=
  (PermutationNetwork.key (L^2) z.1,z.1.1.2.2.2,z.2)

def recover (a : Address) : Ticket :=
  let h := a.1.unpair
  let y := h.2.unpair
  let z := y.2.unpair
  (((h.1.unpair.2,y.1.unpair.1,y.1.unpair.2,a.2.1),z.1,z.2.unpair),a.2.2)

theorem address_read (L : ℕ) (z : Ticket) :
    (address L z).1.unpair.1.unpair.1 = L^2 ∧ recover (address L z) = z := by
  simp [recover,address,PermutationNetwork.key]

theorem address_fast {α : Type} [Data α] {l : α → ℕ} {z : α → Ticket}
    (hl : Fast l) (hz : Fast z) :
    Fast (fun i => address (l i) (z i)) :=
  (PermutationNetwork.key_fast (SmallUniform.npow hl 2) hz.fst).pair
    (hz.fst.fst.snd.snd.snd.pair hz.snd)

theorem recover_fast : Fast recover := by
  have hi := fast_id (α:=Address)
  have hh := TMPair.unpair.comp hi.fst
  have hy := TMPair.unpair.comp hh.snd
  have hz := TMPair.unpair.comp hy.snd
  exact (((TMPair.unpair.snd.comp hh.fst).pair
    ((TMPair.unpair.fst.comp hy.fst).pair ((TMPair.unpair.snd.comp hy.fst).pair hi.snd.fst))).pair
    (hz.fst.pair (TMPair.unpair.comp hz.snd))).pair hi.snd.snd

variable {L d m W A : ℕ} {p : Deck}

theorem address_table (h : Tree L d m W (A:ℝ) p) (hu : usable L m W) :
    ((tape L d m W A).map (address L)).map (restore L ∘ recover) = p.requests := by
  rw [List.map_map,← tape_eq h hu]
  exact List.map_congr_left fun z _ => congrArg (restore L) (address_read L z).2

theorem record_fraction (hu : usable L m W) {z : Ticket}
    (hz : z ∈ sequence (record L m W A)) :
    0 < z.1.2.2.2 ∧ z.1.2.2.2 ≤ (decode z.1).D := by
  obtain ⟨hL,hw,hw',hm⟩ := (usable_iff ..).mp hu
  simp only [sequence,record,planList,if_pos hu] at hz
  obtain ⟨s,hs,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact fraction (by omega : 2 ≤ L) ((schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq) hx

theorem tape_fraction (hu : usable L m W) {z : Ticket} (hz : z ∈ tape L d m W A) :
    0 < z.1.2.2.2 ∧ z.1.2.2.2 ≤ (decode z.1).D := by
  induction d generalizing m W A with
  | zero =>
    rw [tape,RecursionNodePrint.table,line_valid hu] at hz
    change z ∈ [record L m W A].flatMap sequence at hz
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hz
    exact record_fraction hu hz
  | succ d ih =>
    rw [tape,table_next hu,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.flatMap_assoc] at hz
    rcases List.mem_append.mp hz with hx|hx
    · exact record_fraction hu hx
    · obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
      exact ih (child_usable hu hi).1 (A:=A+7) hx

end FourierSchur.RowCircuitGenerator

end
end

-- Transform Reduction Clock
section

/-! The exact rational parameters and the tolerance of every occurrence
on the binary request tape fit the single quadratic layer clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.TransformReduction
open RecursionNode (Site Deck Tree program schedule batch timed valid_children geometry
  fourierChildren batch_alphabet)
open RecursionNodePrint (usable usable_iff table table_next child_usable tickets tickets_eq planList
  statement record)
open RowCircuitGenerator (Ticket sequence tape restore)
open RowHalvingPrint (Token decode)
open RowHalvingScale (Call Valid tolerance)
variable {L m W d A J b : ℕ} {q : Site} {x : Token} {z : Ticket} {p : Deck}

/-- The two kinds of physical fractions are disjoint even after the
real-valued request is formed. For a row the normalized product is at
most 5 L⁷, while for a doubling request it is exactly 12 L⁷. -/
def Form (L : ℕ) (x : Token) : Prop :=
  (x.2.2.1 = L^2 ∧ x.2.1 ≤ 5 * (L^5 * x.2.2.2)) ∨
    (x.2.2.1 = 4*L^5*L^2 ∧ x.2.1 = 3*x.2.2.2)

theorem row_form {M u s v : ℕ} (h : RowRecursionPrice.Input L M u s v)
    (code : RowHalvingPrint.Code) :
    Form L (RowHalvingPrint.rowToken L u s v code) := by
  have hl := h.scale
  have hh : u ≤ L^5 * RowRecursionPrice.delta L u :=
    (Encoding.up_bounds u (L^5) (by positivity)).1
  have hs := h.upper
  have hv := h.narrow
  exact Or.inl ⟨rfl,show s+v ≤ 5*(L^5*RowRecursionPrice.delta L u) by omega⟩

theorem ticket_form (hl : 2 ≤ L) (hq : q.Valid L m W)
    (hx : x ∈ tickets L m A q) : Form L x := by
  cases q with
  | small => contradiction
  | leaf => contradiction
  | extend u s v =>
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    exact row_form hq.2.2 _
  | perm r v b =>
    obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hq
    have h : RowHalvingScale.Input L (min m (r*v)) r v :=
      ⟨hl,h₁,h₂,h₃,min_le_right ..⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [RowHalvingPrint.requestAt]
    split
    · dsimp only
      split <;> exact Or.inr ⟨rfl,rfl⟩
    · exact row_form (RowHalvingScale.extension h) _

theorem numerator_order {u v : ℕ} (hL : 2 ≤ L) (hu : 0 < u)
    (hm : 3*v ≤ 5*(L^5*u)) (he : L^2*v = 4*L^5*L^2*u) : False := by
  have hx : v = 4*(L^5*u) :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < L^2) (he.trans (by ring))
  have hp : 0 < L^5*u := by positivity
  omega

theorem unique_token {y : Token} (hL : 2 ≤ L)
    (hx : Form L x) (hy : Form L y) (hx' : 0 < x.2.2.2) (hy' : 0 < y.2.2.2)
    (h : decode x = decode y) : x = y := by
  have hc : x.1 = y.1 := congrArg (fun z : Call => RowHalvingPrint.pack z.change) h
  have hd : x.2.1 = y.2.1 := congrArg Call.D h
  have hz : -((x.2.2.1:ℝ)/x.2.2.2) = -((y.2.2.1:ℝ)/y.2.2.2) := congrArg Call.z h
  have hm : x.2.2.1 * y.2.2.2 = y.2.2.1 * x.2.2.2 := by
    have hh := (div_eq_div_iff (by positivity : (x.2.2.2:ℝ) ≠ 0)
      (by positivity : (y.2.2.2:ℝ) ≠ 0)).mp (neg_injective hz)
    exact_mod_cast hh
  refine Prod.ext hc (Prod.ext hd ?_)
  rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hy with ⟨hc',hd'⟩|⟨hc',hd'⟩ <;>
    rw [ha,hc'] at hm
  · exact Prod.ext (ha.trans hc'.symm)
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < L^2) hm.symm)
  · exact (numerator_order hL hx' (by omega) hm).elim
  · exact (numerator_order hL hy' (by omega) hm.symm).elim
  · exact Prod.ext (ha.trans hc'.symm) (by omega)

/- This inverse is only used in the extensional real-valued fee
function. The executable address always uses the original token. -/
open scoped Classical in
def tokenOf (L : ℕ) (a : Call) : Token :=
  if h : ∃ x : Token, Form L x ∧ 0 < x.2.2.2 ∧ decode x = a then h.choose
  else ((0,0,0,false),0,0,0)

theorem token_decode (hL : 2 ≤ L) (hx : Form L x) (hx' : 0 < x.2.2.2) :
    tokenOf L (decode x) = x := by
  have h : ∃ y : Token, Form L y ∧ 0 < y.2.2.2 ∧ decode y = decode x :=
    ⟨x,hx,hx',rfl⟩
  rw [tokenOf,dif_pos h]
  exact unique_token hL h.choose_spec.1 hx h.choose_spec.2.1 hx' h.choose_spec.2.2

def OnClock (L : ℕ) (z : Ticket) : Prop :=
  let x := z.1
  let a := decode x
  Form L x ∧ 2 ≤ a.change.alphabet ∧ 0 < x.2.2.2 ∧ x.2.2.2 ≤ a.D ∧
  Valid a.change.cap 1 (L^2) a ∧ Real.exp (-((L^2:ℕ):ℝ)) ≤ (restore L z).2

theorem ticket_clock (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (hq : q ∈ program L m W) (ht : timed L m ((A:ℝ)+4) J b q)
    (hx : x ∈ tickets L m (A+4) q) : OnClock L (x,A+4) := by
  have hv := (schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  obtain ⟨h₁,h₂⟩ := RowCircuitGenerator.fraction (by omega) hv hx
  have ht' : timed L m ((A+4:ℕ):ℝ) J b q := by simpa using ht
  have hq' : decode x ∈ batch L m J q := by
    rw [← tickets_eq hv ht']
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨hcap,hM,hsize,hD,hr⟩ := RowHalvingPaid.batch_clock hL hw hw' hm he hb hq ht _ hq'
  refine ⟨ticket_form (by omega) hv hx,batch_alphabet hL hv _ hq',h₁,h₂,?_,?_⟩
  · change Valid (decode x).change.cap 1 (L^2) (decode x)
    rw [hcap]
    exact ⟨hcap,hM,hsize,(geometry q hv).1.trans hD,hr⟩
  · change Real.exp (-((L^2:ℕ):ℝ)) ≤ tolerance ((A+4:ℕ):ℝ) L
    unfold tolerance
    rw [Real.exp_le_exp,neg_le_neg_iff,Nat.cast_pow,pow_two]
    push_cast
    unfold InitCapacity.factor at hb
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) A]) (by positivity)

theorem tape_clock {a : ℝ} (tree : Tree L d m W a p) (ha : a = (A:ℝ))
    (hu : usable L m W) (he : (m:ℝ) ≤ Real.exp L)
    (hL : 1000 + 64*(a+7*d) ≤ (L:ℝ)) :
    ∀ z ∈ tape L d m W A, OnClock L z := by
  induction tree generalizing A with
  | @grow d m W a k J b ps steps sub hc ih =>
    subst a
    rw [Nat.cast_succ] at hL
    obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp hu
    have hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) := by
      unfold InitCapacity.factor
      linarith [Nat.cast_nonneg (α:=ℝ) d]
    rw [tape,table_next hu,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.flatMap_assoc]
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · simp only [RowCircuitGenerator.sequence,record,planList,if_pos hu,List.flatMap_map,statement] at h
      obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ticket_clock hl hw hw' hm he hb hq (steps q hq) hx
    · obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp h
      obtain ⟨h₁,h₂,_⟩ := child_usable hu hi
      exact ih i hi (A:=A+7) (by simp) h₁ ((Nat.cast_le.mpr h₂.le).trans he)
        (by linarith) z hz

end FourierSchur.TransformReduction

end
end

-- Permutation Network Compile
section

/-! The actual Layer61 gate at each binary address supplies the two
actions, both bills, raw length, and the compiled shift. R may vary
per call. The device printer never sees a real input. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.PermutationNetwork
open Model QueryPhysical InteractionLayerNext
open RowHalvingScale (Input Call Valid base calls)
open RowHalvingPrint (Token decode explicitJ)
open RowHalvingPaid (Compiled allot time)
open InitCapacity (factor)

abbrev Machine := ℕ → Σ n, Circuit n

def actual (T : Machine) (N L r v : ℕ) (a : Call) :=
  T (key N (recover L r v a))

def Ready (V : Machine) (lib : Library) (t N M : ℕ) (a : Call) : Prop :=
  ∃ G R δ, G ≤ N^t ∧ Installed V lib N M a.D G R δ

def Paid (V T : Machine) (lib : Library) (t N L M r v e : ℕ) (a : Call)
    (l : List ℕ) : Prop :=
  let u := actual T N L r v a
  Trace V lib N M a.change.alphabet a.D (M*N^e)
    (max 1 ((M:ℝ)/a.D)*(N:ℝ)^e) u l ∧
  (∀ hd : 1 ≤ a.change.alphabet, Acts u M a.change.alphabet a.change.limit hd
    (time a) (Real.exp (-(N:ℝ)))) ∧
  (∀ G R δ, G ≤ N^t → Installed V lib N M a.D G R δ →
    u.2.length ≤ M*N^e*(1+R))

variable {V T : Machine} {lib : Library} {t N₀ N L M r v e A J : ℕ} {B : ℝ}
  {a : Call} {l : List ℕ}

theorem valid_input (h : Input L M r v) (ha : Valid M r N a) :
    Valid M 1 N ⟨⟨M,a.change.alphabet,a.change.limit,false⟩,a.D,a.z⟩ := by
  obtain ⟨_,hm,hM,hr,hp,h₁,h₂,h₃,h₄,hD,hz⟩ := ha
  have := (RowHalvingScale.data h).2.2.1
  exact ⟨rfl,hm,hM,by change 1 ≤ a.D; omega,hp,h₁,h₂,h₃,h₄,hD,hz⟩

theorem one (hT : Layer61 V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M r v) (ha : a ∈ calls L M r v J) (hv : Valid M r N a)
    (hi : Ready V lib t N M a) :
    ∃ l, Paid V T lib t N L M r v e a l := by
  obtain ⟨hx,he⟩ := recover_call h ha
  let b := recover L r v a
  have hv' : Valid M r N (decode b) := by rw [show decode b = a from he]; exact hv
  obtain ⟨hp,hb⟩ := denominator h hx hv'
  have hz : -((b.2.2.1:ℝ)/b.2.2.2) = a.z := congrArg RowHalvingScale.Call.z he
  have hm : b.1.1 = M := (congrArg (fun c : Call => c.change.cap) he).trans hv.1
  have hd : b.1.2.1 = a.change.alphabet := congrArg (fun c : Call => c.change.alphabet) he
  have hw : b.1.2.2.1 = a.change.limit := congrArg (fun c : Call => c.change.limit) he
  have hD : b.2.1 = a.D := congrArg RowHalvingScale.Call.D he
  have hk : actual T N L r v a = T (Nat.pair (Nat.pair N M)
      (Nat.pair (Nat.pair a.change.alphabet a.change.limit)
        (Nat.pair a.D (Nat.pair b.2.2.1 b.2.2.2)))) := by
    change T (key N b) = _
    rw [key,hm,hd,hw,hD]
  have q := hT N hn M a.change.alphabet a.change.limit a.D b.2.2.1 b.2.2.2 lib
  dsimp only at q
  simp only [hz,← hk] at q
  obtain ⟨G,R,δ,hg,hs⟩ := hi
  obtain ⟨⟨l,ht⟩,_,ha'⟩ := q G R δ (valid_input h hv) hp hb hg hs
  refine ⟨l,ht,fun hd => (ha' hd).1,?_⟩
  intro G' R' δ' hg' hs'
  exact (congrArg (fun p : Σ n, Circuit n => p.2.length) hk).le.trans
    (q G' R' δ' (valid_input h hv) hp hb hg' hs').2.1

theorem Paid.compiled (h : Input L M r v) (hv : Valid M r N a)
    (hp : Paid V T lib t N L M r v e a l) (hd : Real.exp (-(N:ℝ)) ≤ allot A L) :
    RowHalvingScale.Bounded (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) l ∧
    ∀ hα : 1 ≤ a.change.alphabet,
      RowHalvingScale.Shift lib a.change.cap a.change.alphabet a.change.limit
        hα (time a) (M*N^e:ℕ) (allot A L) l := by
  obtain ⟨ht,ha,_⟩ := hp
  refine ⟨⟨ht.bounded.1,fun b hb => (ht.bounded.2 b hb).trans ?_⟩,?_⟩
  · have high := RowHalvingPaid.peak_le h hv.2.2.2.1 (N^e)
    unfold InteractionLayerPrice.peak at high
    rw [Nat.cast_pow] at high
    exact high
  · intro hα
    rw [hv.1]
    exact ht.shift ((ha hα).mono hd)

theorem accuracy (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    (∀ a ∈ calls L M r v (explicitJ L M r A), Valid M r (L^2) a) ∧
    Real.exp (-((L^2:ℕ):ℝ)) ≤ allot A L := by
  have hh : 4 ≤ (L:ℝ) ∧ B+2 ≤ (L:ℝ) ∧ (A:ℝ)+1+1+1 ≤ L := by
    unfold factor at hb
    have hA := Nat.cast_nonneg (α:=ℝ) A
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨hw,he⟩ := RowHalvingPrint.bound (A:=A) h ha hB
  have hv := RowHalvingPaid.fixed_clock h ha (by exact_mod_cast hh.1) hh.2.1 hb hw he
  refine ⟨hv,?_⟩
  rw [allot,Real.exp_le_exp,neg_le_neg_iff,Nat.cast_pow,pow_two]
  exact mul_le_mul_of_nonneg_right hh.2.2 (by positivity)

theorem compile (hT : Layer61 V T t N₀ e) (hn : N₀ ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ))
    (hi : ∀ a ∈ calls L M r v (explicitJ L M r A), Ready V lib t (L^2) M a) :
    let N := L^2
    let J := explicitJ L M r A
    ∃ bills : Call → List ℕ,
      (∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a)) ∧
      Compiled lib L M r v J (M*N^e) (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) (allot A L) bills := by
  intro N J
  obtain ⟨hv,hd⟩ := accuracy h ha hB hb
  choose! bills hpaid using fun a (hc : a ∈ calls L M r v J) =>
    one hT hn h hc (hv a hc) (hi a hc)
  exact ⟨bills,hpaid,fun a hc => Paid.compiled h (hv a hc) (hpaid a hc) hd⟩

end FourierSchur.PermutationNetwork

end
end

-- Permutation Network Print
section

/-! Random access compiler for every T occurrence. L and A are represented
by powers of two; their binary lengths pay for the bounded arithmetic on
scale and accuracy. All other fields, including i, are standard binary.
The precision argument of the gate printer is not used as a call key. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PermutationNetwork
open Model InteractionLayerNext EffectiveLibraryBits A2TM
open RowHalvingPrint (explicitJ explicitJ_small requestAt requestAt_fast binaryPair_fast
  small_clog decode callCode request_eq)
open RowHalvingScale (Input Call calls base undo)
open RowRecursionPrice (changes)
open SmallUniform (npow)

def job (L M r v A i : ℕ) :=
  Nat.pair (Nat.pair (2^L) (2^A)) (Nat.pair M (Nat.pair r (Nat.pair v i)))

theorem job_fast {α : Type} [Data α] {l m u w a j : α → ℕ}
    (hl : Small l) (hm : Fast m) (hu : Fast u) (hw : Fast w) (ha : Small a) (hj : Fast j) :
    Fast (fun i => job (l i) (m i) (u i) (w i) (a i) (j i)) :=
  binaryPair_fast (binaryPair_fast (A2TMSqrt.power hl) (A2TMSqrt.power ha))
    (binaryPair_fast hm (binaryPair_fast hu (binaryPair_fast hw hj)))

def fetch (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let A := Nat.clog 2 z.unpair.1.unpair.2
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  let i := z.unpair.2.unpair.2.unpair.2.unpair.2
  instruction (L^2) (requestAt L M r v (explicitJ L M r A) i)

theorem fetch_fast : Fast fetch := by
  have q := TMPair.unpair.comp TMPair.unpair.fst
  have w := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp w.snd
  have y := TMPair.unpair.comp u.snd
  have l := small_clog.comp q.fst
  have a := small_clog.comp q.snd
  have j := explicitJ_small l w.fst u.fst a
  exact instruction_fast (npow l.binary 2) (requestAt_fast l.binary w.fst u.fst y.fst j y.snd)

theorem fetch_job (L M r v A i : ℕ) :
    fetch (job L M r v A i) =
      instruction (L^2) (requestAt L M r v (explicitJ L M r A) i) := by
  simp only [fetch,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

def runAt (T : Driver) (z : ℕ) : Device :=
  Rows.directed (T (fetch z).1) (fetch z).2

variable {L M r v A i : ℕ} {a : Call}

theorem fetch_at (h : Input L M r v)
    (hi : (calls L M r v (explicitJ L M r A))[i]? = some a) :
    fetch (job L M r v A i) = (key (L^2) (recover L r v a),a.change.inverse) := by
  have hi' : i < 2*explicitJ L M r A+4 := by
    rw [← RowHalvingScale.call_count L M r v]
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hi
    contradiction
  have hh := request_eq L M r v (explicitJ L M r A) i hi'
  rw [hi] at hh
  have ha := (Option.some.inj hh)
  subst a
  have hm : requestAt L M r v (explicitJ L M r A) i ∈
      callCode L M r v (explicitJ L M r A) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi',rfl⟩
  rw [fetch_job,recover_token h hm]
  rfl

theorem runAt_eq (T : Driver) (h : Input L M r v)
    (hi : (calls L M r v (explicitJ L M r A))[i]? = some a) :
    runAt T (job L M r v A i) =
      Rows.directed (T (key (L^2) (recover L r v a))) a.change.inverse := by
  rw [runAt,fetch_at h hi]

theorem terminal_same (T : Driver) (h : Input L M r v) {c : RowRecursionPrice.Change}
    (hc : c ∈ changes L M r (base L r) v)
    (hi : (calls L M r v (explicitJ L M r A))[i]? = some (undo L r v c)) :
    runAt T (job L M r v A i) =
      Rows.directed (T (Rows.key (L^2) L M r (base L r) v c)) (!c.inverse) := by
  rw [runAt_eq T h hi,undo_key,Rows.cap hc]
  rfl

end FourierSchur.PermutationNetwork

end
end

-- Transform Reduction Local Budget
section

/-! Every physical invocation is counted once before the outer control
cost. Trace has already expanded the flagged slot, so both children and
tensor devices incur a single factor of 22 here. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.TransformReduction.Local
open Model RecursionNode Recursion
open QueryPhysical (Library)
open RowHalvingPrint (Token)
open RecursionNodePrint (tickets)

variable {L m W e A P : ℕ} {B : ℝ} {xs : List Chunk} {J b : Site → ℕ}
  {V T : ℕ → Σ n, Circuit n} {lib : Library} {ts : Token → List ℕ} {w : ℕ → ℝ}

def tokens (L m W A : ℕ) := (program L m W).flatMap (tickets L m (A+4))

theorem node (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (h : List.Forall₂ (Receipt m P) (program L m W) xs)
    (hb : 22*multiplier L P ≤ B) :
    ∃ D : Node m W B, List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 (xs.flatMap Chunk.tensors) ∧
      ((xs.map Chunk.gates).sum:ℝ) ≤ m * multiplier L P := by
  obtain ⟨hv,ha⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  obtain ⟨hg,he⟩ := RecursionNode.receipts h hv
  have hs : (xs.map Chunk.cap).sum ≤ factor L*m := he.le.trans ha
  have hf : 1 ≤ factor L := Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < L))
  have ht : 44*(capacities L m W).sum ≤ m := by
    simpa [fourierChildren,Function.comp_def] using controlled_mass hL hw hw' hm
  have hh : 2*(copies 22 (capacities L m W)).sum ≤ m := by
    rw [copies_sum,smul_eq_mul,← mul_assoc]
    exact ht
  have hc : ∀ c ∈ copies 22 (capacities L m W), 2 ≤ c := by
    intro c hc
    exact ((valid_children (by omega : 100 ≤ L) hw hw' hm).1 c (copies_mem hc)).1
  have hj : ((copies 22 xs).map Chunk.cap).sum ≤ (22*factor L)*m := by
    rw [copies_map,copies_sum,smul_eq_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  obtain ⟨D,hd,ht',_⟩ := tensor_node _ (copies 22 xs) (hw.trans hw') hw
    (by omega : 1 ≤ 22*factor L) hc hh (fun _ hy => hg _ (copies_mem hy)) hj
  have hb' : 2*((22*factor L:ℕ):ℝ)*P ≤ B := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans (le_of_eq ?_) hb
    unfold multiplier
    ring
  have hgt : ((xs.map Chunk.gates).sum:ℝ) ≤ m * multiplier L P := by
    rw [mul_comm]
    unfold multiplier
    exact_mod_cast (chunk_cost hg hs).2
  rw [copies_flat] at ht'
  exact ⟨⟨D.k,D.d,D.j,D.a,D.nontrivial,D.half,D.mass.trans
    (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg m)),
    fun i => (D.bound i).trans (mul_le_mul_of_nonneg_left hb' (radius_nonneg _ _))⟩,
    hd,ht',hgt⟩

theorem accounts (lib : Library) (T : ℕ → Σ n, Circuit n) (L m A : ℕ)
    (ts : Token → List ℕ) (qs : List Site) :
    let xs := qs.map (chunk lib T L m A ts)
    let z := qs.flatMap (tickets L m (A+4))
    (xs.map Chunk.gates).sum = (z.map (count lib T L ts)).sum ∧
      xs.flatMap Chunk.tensors = z.flatMap (ledger ts) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hg,ha⟩ := ih
    simp only [List.map_cons,List.flatMap_cons,List.sum_cons,List.map_append,
      List.sum_append,List.flatMap_append,hg,ha]
    exact ⟨rfl,rfl⟩

theorem total_cost {z : List Token}
    (hr : ∀ x ∈ z, Recorded V T lib L e ts x) (hw : Weighted lib w) :
    (z.map (fun x => ((box T L x).length:ℝ))).sum ≤
      ((z.map (count lib T L ts)).sum:ℝ) + ((z.flatMap (ledger ts)).map w).sum := by
  induction z with
  | nil => simp
  | cons x z ih =>
    have hc := (charge (hr x List.mem_cons_self) hw).1
    have ht := ih (fun y hy => hr y (List.mem_cons_of_mem x hy))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,
      List.flatMap_cons,List.map_append,List.sum_append]
    linarith only [hc,ht]

theorem actual_cost (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (hr : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x)
    (hB : 22*multiplier L (rate L e) ≤ B) :
    ∃ D : Node m W B, List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      ∀ (X p R : ℝ) (g : ℕ → ℕ → ℝ),
        Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
        R + 22*multiplier L (rate L e) ≤ B →
        m*R + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
          22*invoice g (fourierChildren L m W) ≤ D.work p X + D.children X g := by
  have hrec := receipts (by omega : 100 ≤ L) hw hw' hm he hb ht hr
  obtain ⟨D,hd,ha,hg⟩ := node hL hw hw' hm hrec hB
  obtain ⟨h₁,h₂⟩ := accounts lib T L m A ts (program L m W)
  rw [h₁] at hg
  rw [h₂] at ha
  refine ⟨D,hd,ha,?_⟩
  intro X p R g hwgt hR
  have hr' (x : Token) (hx : x ∈ tokens L m W A) : Recorded V T lib L e ts x := by
    obtain ⟨q,hq,hx⟩ := List.mem_flatMap.mp hx
    exact hr q hq x hx
  have hc := total_cost hr' hwgt
  rw [device_sum] at hc
  have hp : 0 ≤ B := le_trans (by unfold multiplier; positivity) hB
  have hs : m*R + 22*((((tokens L m W A).map (count lib T L ts)).sum):ℝ) ≤ m*B := by
    have h := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m)
    unfold tokens
    linarith only [hg,h]
  have h := live_bill D p X g hd ha hp hs
  rw [repeated_invoice,repeated_device,Nat.cast_ofNat] at h
  unfold fourierChildren
  unfold tokens at hc h ⊢
  linarith only [h,hc]

end FourierSchur.TransformReduction.Local
end

end

-- Small Uniform Chronology Frame Action
section

/-! # Operator-norm error of the very same packet circuit on arbitrary amplitudes -/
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

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

theorem widen_action {x : Space n} {y : Space m} {U : Circuit k}
    (h : k ≤ N) (hx : n ≤ k) (hy : m ≤ k) (hx' : n ≤ N) (hy' : m ≤ N)
    (hu : run U (ReachPad hx x) = ReachPad hy y) :
    run (widen h U) (ReachPad hx' x) = ReachPad hy' y := by
  rw [← ReachPad_comp hx h,widen_run,hu,ReachPad_comp]

theorem inputCodec_linear (hk : 2≤k) (h : k≤n) (x : Perm k → ℂ) :
    run (inputCodec hk h) (ReachPad frameBound (inSum h x)) =
      ReachPad ((imageFits h).trans frameBound)
        (∑ g, x g • ket (imageBits (bits k) g)) := by
  simp only [inSum,map_sum,map_smul,inputCodec_run hk h]

theorem labelCodec_linear (hk : 2≤k) (h : k≤n) (x : Perm k → ℂ) :
    run (dagger (labelCodec hk h))
      (ReachPad ((labelFits h).trans frameBound) (SmallLayer.fourier k (coef x))) =
      ReachPad frameBound (outSum h x) := by
  apply undo_action
  change run _ _ = ReachPad _ (∑ L, SmallFourier.transform x L • ket (code (label L)))
  simp only [outSum,map_sum,map_smul,labelCodec_run hk h]

theorem peelRoom_image (q : ℕ) : degree q*bits (degree q) ≤ peelRoom q := by
  unfold peelRoom splitRoom
  omega
theorem peelRoom_digit (q : ℕ) : SmallDigits.size (degree q) ≤ peelRoom q :=
  Nat.le_add_right _ _

theorem peel_linear (q : ℕ) (x : Perm (degree q) → ℂ) :
    run (peel q) (ReachPad (peelRoom_image q)
      (∑ g, x g • ket (imageBits (bits (degree q)) g))) =
      ReachPad (peelRoom_digit q) (SmallDigits.input (coef x)) := by
  simp only [SmallDigits.input,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro g _
  have h := peel_run q g
  rw [basisPad_eq (peelRoom_image q),basisPad_eq (peelRoom_digit q)] at h
  rw [h]
  rfl

theorem roomInput (n q : ℕ) : W n ≤ frameWidth n q := Nat.le_add_right _ _

theorem packetQFT_run (hk : 2≤k) (h : k≤n) (hq : degree q=k)
    (ha : SmallQFT.Action k (work q) (generatedQFT q) δ) (x : Perm k → ℂ) :
    ‖run (packetQFT hk h q) (ReachPad (roomInput n q) (inSum h x)) -
      ReachPad (roomInput n q) (outSum h x)‖ ≤ δ * ‖coef x‖ := by
  subst k
  obtain ⟨a,b,e,_⟩ := ha
  have ha := widen_action (roomCodec n q) _ _ (roomInput n q)
    ((peelRoom_image q).trans (roomPeel n q)) (inputCodec_linear hk h x)
  have hb := widen_action (roomPeel n q) _ _ ((peelRoom_image q).trans (roomPeel n q))
    (a.trans (roomQFT n q)) (peel_linear q x)
  have hc := widen_action (roomCodec n q) _ _ (b.trans (roomQFT n q))
    (roomInput n q) (labelCodec_linear hk h x)
  rw [packetQFT,run_append,run_append,run_append,ha,hb,
    ← hc,← map_sub,LinearIsometryEquiv.norm_map,← ReachPad_comp a (roomQFT n q),widen_run,
    ← ReachPad_comp b (roomQFT n q),← map_sub,LinearIsometry.norm_map]
  exact e (coef x)

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Entry
section

/-! A printed layer invocation is recovered at its literal address from
any call of the reduction. Its real-valued price is the length of that
very list, in either direction. The provider's rate may vary with the
capacity and denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.TransformReduction
open Model QueryPhysical
open RecursionNode (Request Weighted available Devices bound_dimension)
open InteractionLayerNext (Printed Installed Layer61 Rows52)
open PermutationNetwork (key)
open RowCircuitGenerator (Ticket restore)
open RowHalvingPrint (Token decode)
open RowHalvingScale (Call)

variable {V T : Machine} {lib : Library} {L N N₀ e t G R : ℕ} {δ H K : ℝ} {z : Ticket}

def ready (V : Machine) (lib : Library) (t N : ℕ) (a : Call) : Prop :=
  ∃ G R : ℕ, ∃ δ : ℝ, G ≤ N^t ∧ Installed V lib N a.change.cap a.D G R δ

def unit (T : Machine) (L : ℕ) (x : Token) : Box := T (key (L^2) x)

def fee (T : Machine) (L : ℕ) (a : Call) : ℝ := (unit T L (tokenOf L a)).2.length

def paid (T : Machine) (L : ℕ) (r : Request) : ℝ := fee T L r.1

def gates (T : Machine) (L : ℕ) (x : Token) :=
  (directed (unit T L x) x.1.2.2.2).length

def actual (V T : Machine) (lib : Library) (L e : ℕ) (z : Ticket) (l : List ℕ) : Prop :=
  Entry V lib (L^2) ((L^2)^e) (decode z.1) (restore L z).2 (unit T L z.1) l

theorem exact_fee (hl : 2 ≤ L) (hz : OnClock L z) :
    paid T L (restore L z) = (gates T L z.1:ℝ) := by
  change fee T L (decode z.1) = _
  rw [fee,token_decode hl hz.1 hz.2.2.1,gates,directed_cost]

theorem invoke (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    (hz : OnClock L z) (hG : G ≤ (L^2)^t)
    (hv : Installed V lib (L^2) (decode z.1).change.cap (decode z.1).D G R δ) :
    ∃ l, actual V T lib L e z l ∧
      gates T L z.1 ≤ (decode z.1).change.cap * (L^2)^e * (1+R) := by
  obtain ⟨_,_,hb,hd,valid,hε⟩ := hz
  have hden : (z.1.2.2.2:ℝ) ≤ 2 * Real.exp ((L^2:ℕ):ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hD,_⟩ := valid
    exact (Nat.cast_le.mpr hd).trans (hD.trans (by linarith [Real.exp_pos ((L^2:ℕ):ℝ)]))
  let a := decode z.1
  obtain ⟨⟨l,ht⟩,hg,ha⟩ := layer _ hN a.change.cap a.change.alphabet a.change.limit a.D
    z.1.2.2.1 z.1.2.2.2 lib G R δ valid hb hden hG hv
  refine ⟨l,⟨?_,fun h => acts_mono (ha h).1 hε⟩,?_⟩
  · rw [InteractionLayerPrice.peak,Nat.cast_pow]
    exact ht
  · rw [gates,directed_cost]
    exact hg

theorem serve (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    (hz : OnClock L z) (hs : ready V lib t (L^2) (decode z.1)) :
    ∃ l, actual V T lib L e z l := by
  obtain ⟨_,_,_,hG,hv⟩ := hs
  obtain ⟨l,ht,_⟩ := invoke layer hN hz hG hv
  exact ⟨l,ht⟩

theorem actual.available {l : List ℕ} (h : actual V T lib L e z l)
    (hl : 2 ≤ L) (hz : OnClock L z) :
    available (paid T L) (restore L z) := by
  intro hd
  rw [exact_fee hl hz,gates,directed_cost]
  exact acts_change (h.2 hd)

theorem actual.device {l : List ℕ} (h : actual V T lib L e z l)
    (hz : OnClock L z) : Devices lib ((L^2)^e) (restore L z).2 (decode z.1) :=
  Entry.device hz.2.1 h

theorem actual.gate_bound {l : List ℕ} {w : ℕ → ℝ}
    (h : actual V T lib L e z l) (hw : Weighted lib w) (hK : 0 ≤ K)
    (hr : max 1 (((decode z.1).change.cap:ℝ) / (decode z.1).D) ≤ H)
    (hx : ∀ b : ℕ, (b:ℝ) ≤ H * ((L^2)^e:ℕ) → w b ≤ (b:ℝ)^2*K) :
    (gates T L z.1:ℝ) ≤ (decode z.1).change.cap * ((((L^2)^e:ℕ):ℝ)*(1+K)) := by
  have ht := Entry.weighted h hw
  have hu := h.1.2.2.2
  have hd : ∀ b ∈ l, (b:ℝ) ≤ H * ((L^2)^e:ℕ) :=
    fun b hb => (hu.2 b hb).trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  have hh := (bound_dimension l hd hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu.1) hK)
  rw [gates,directed_cost]
  rw [Nat.cast_mul] at ht hh
  linarith only [ht,hh]

end FourierSchur.TransformReduction

end
end

-- Permutation Network Rows
section

/-! Reuse the four forward receipts at the terminal row extension. Reversing
the extension reverses the ledger at both levels, with each dagger flipped.
The matrix bill is the restriction of the original permutation bill, not
a second choice of witnesses for Rows52. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PermutationNetwork
open Model QueryPhysical InteractionLayerNext
open RowRecursionPrice (Change changes deformation Supply)
open RowHalvingScale (Input Call calls base undo Bounded)
open RowHalvingPaid (emit)
variable {V T : Machine} {lib : Library} {t N L M r v e J G R : ℕ} {δ : ℝ}
  {bills : Call → List ℕ}

def rowBill (bills : Call → List ℕ) (L r v : ℕ) (c : Change) := bills (undo L r v c)

def ledger (bills : Call → List ℕ) (L M r v : ℕ) :=
  (changes L M r (base L r) v).flatMap
    (fun c => if c.inverse then (rowBill bills L r v c).reverse else rowBill bills L r v c)

theorem ledger_reverse (bills : Call → List ℕ) (L M r v : ℕ) :
    ((changes L M r (base L r) v).reverse.map (undo L r v)).flatMap (emit bills) =
      (ledger bills L M r v).reverse := by
  simp [changes,ledger,rowBill,emit,undo,List.reverse_append,List.append_assoc]

theorem terminal_item (hp : ∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a))
    (hg : G ≤ N^t) (hi : Installed V lib N M (base L r+v) G R δ)
    (c : Change) (hc : c ∈ changes L M r (base L r) v) :
    let u := T (Rows.key N L M r (base L r) v c)
    Trace V lib N M c.alphabet (base L r+v) (M*N^e)
        (max 1 ((M:ℝ)/(base L r+v:ℕ))*(N:ℝ)^e) u (rowBill bills L r v c) ∧
      Rows.cost T N L M r (base L r) v c ≤ M*N^e*(1+R) ∧
      ∀ hd : 1 ≤ c.alphabet, Acts u M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L r)) (Real.exp (-(N:ℝ))) := by
  have ha : undo L r v c ∈ calls L M r v J :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,List.mem_reverse.mpr hc,rfl⟩))
  have q := hp _ ha
  rw [Paid,actual,undo_key,Rows.cap hc] at q
  obtain ⟨ht,hd,hlen⟩ := q
  exact ⟨ht,by rw [Rows.cost_eq]; exact hlen G R δ hg hi,hd⟩

theorem terminal_paid (h : Input L M r v)
    (hp : ∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a))
    (hg : G ≤ N^t) (hi : Installed V lib N M (base L r+v) G R δ) :
    let cs := changes L M r (base L r) v
    let g := Rows.cost T N L M r (base L r) v
    let H := max 1 ((M:ℝ)/(base L r+v:ℕ))*(N:ℝ)^e
    Supply L M r (base L r) v (fun c => (g c:ℝ)) (Real.exp (-(N:ℝ))) ∧
      Bounded (4*(M*N^e)) H (ledger bills L M r v) ∧
      Bounded (4*(M*N^e)) H (cs.reverse.map (undo L r v) |>.flatMap (emit bills)) ∧
      (cs.map g).sum ≤ 4*(M*N^e)*(1+R) := by
  intro cs g H
  have hb := terminal_item hp hg hi
  obtain ⟨hcost,hq⟩ := Rows.aggregate (bills:=rowBill bills L r v) (g:=g) cs
    (fun c hc => ⟨(hb c hc).1.bounded,(hb c hc).2.1⟩)
  rw [show cs.length = 4 from (RowRecursionPrice.changes_budget (RowHalvingScale.extension h)).1]
    at hcost hq
  refine ⟨?_,hcost,?_,by rw [Nat.mul_assoc]; exact hq⟩
  · intro c hc hd
    change AppendPort.Change c.cap c.alphabet c.limit hd _ (g c:ℝ) _
    unfold g
    rw [Rows.cap hc,Rows.cost_eq]
    exact ((hb c hc).2.2 hd).change
  · unfold cs
    rw [ledger_reverse]
    exact hcost.flip

end FourierSchur.PermutationNetwork

end
end
