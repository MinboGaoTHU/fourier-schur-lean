import Reference.Gaussian.CutoffCircuit
import Reference.Uniformity.AssemblyTM
import Reference.ExteriorPowers.WireOperations
import Reference.QueryCircuits.QueryScanSort
import Reference.PulseGeneration.Flag
import Reference.CircuitPrimitives.WidthSubset
import Reference.Interactions.ApproximateDesigns
import Reference.Gaussian.StatePreparation
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Interactions.ShareNarrow
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Uniformity.Program
import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.Interactions.NextBandFinish
import Reference.Recursion.RecursionNodeTreeCost
import Reference.CircuitPrimitives.SmallUniformBoost
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.AlphabetCircuits.Generators

-- Interaction Layer Window Marks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Available (n+sweepCount m a) m (markWidth m) (sweepBank n z m a J X) := by sorry

theorem sweep_run (q : Input m a) (hz : FixedPair v z)
    (hk : ∀ i : Fin m, Encodes v a (K i.val) (here q i).val)
    (hj : ∀ i : Fin m, Encodes v (SmallValid.bits (m+1)) (J i.val) (perm q i).val)
    (hx : ∀ i : Fin m, v (X i.val) = (q (perm q i)).2)
    (h : Runs n (sweepCount m a) (sweepRows n z m a K J X) v) (i : Fin m) :
    Reads v (sweepBank n z m a J X i.val) (code (QueryScan.marks q i)) := by sorry

end

section
variable {n z m a : ℕ → ℕ} {K J : ℕ → DataBank} {X : ℕ → ℕ → ℕ}

theorem pBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => pBase (n q) (m q) (a q)) := by sorry

theorem lBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => lBase (n q) (m q) (a q)) := by sorry

theorem rBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => rBase (n q) (m q) (a q)) := by sorry

theorem retBase_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    Fast (fun q => retBase (n q) (m q) (a q)) := by sorry

theorem sweepCount_fast (hm : Fast m) (ha : Fast a) :
    Fast (fun q => sweepCount (m q) (a q)) := by sorry

set_option maxHeartbeats 1200000 in
theorem sweepRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (ha : Fast a)
    (hk : BinaryBank K) (hj : BinaryBank J) (hx : TableBits X) :
    TableRows (fun q => sweepRows (n q) (z q) (m q) (a q) (K q) (J q) (X q)) := by sorry

theorem sweepBank_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (ha : Fast a)
    (hj : BinaryBank J) (hx : TableBits X) :
    BinaryBank (fun q => sweepBank (n q) (z q) (m q) (a q) (J q) (X q)) := by sorry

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

theorem marks_positive (m d k : ℕ) : 0 < marksCount m d k := by sorry

theorem marks_layout (m d k b : ℕ) :
    let n := marksBase m d k
    let Y := routeBank m d k b
    inputSize m d + 2 ≤ n ∧ Available n m (keyBits m d) (keyBank 1 m Y) ∧
    Available n m (SmallValid.bits (m+1)) (placeBank 1 Y) ∧
    ∀ i<m, firstSide Y i < n := by sorry

theorem marks_safe (m d k a u b : ℕ) :
    Live (inputSize m d) (marksCount m d k) (marksRows m d k a u b) := by sorry

theorem marks_before (m d k a u b : ℕ) :
    Available (inputSize m d + marksCount m d k) m (markWidth m) (marksBank m d k a u b) := by sorry

theorem marks_read {S : Type} [Fintype S] [DecidableEq S] {m d : ℕ}
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) {v : ℕ → Bool} :
    let a := siteCode e r
    let u := boolCode e (QueryKey.live r)
    let b := boolCode e (QueryKey.side r)
    AtBits v 0 (code (LabelConversion.Packed.mk x)) →
    Runs (inputSize m d) (marksCount m d k) (marksRows m d k a u b) v →
    FixedPair v (inputSize m d) ∧
    ∀ i : Fin m, Reads v (marksBank m d k a u b i.val)
      (code (QueryScan.marks (QueryKey.encode e r k x) i)) := by sorry

theorem marks_run {S : Type} [Fintype S] [DecidableEq S] {m d : ℕ}
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    let a := siteCode e r
    let u := boolCode e (QueryKey.live r)
    let b := boolCode e (QueryKey.side r)
    ∃ v, (∀ i : Fin (inputSize m d), code (LabelConversion.Packed.mk x) i = v i.val) ∧
      Runs (inputSize m d) (marksCount m d k) (marksRows m d k a u b) v ∧
      v (inputSize m d) = false ∧
      ∀ i : Fin m, Reads v (marksBank m d k a u b i.val)
        (code (QueryScan.marks (QueryKey.encode e r k x) i)) := by sorry

section
variable {m d k a u b : ℕ → ℕ} {Y : ℕ → DataBank}

theorem marksCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => marksCount (m q) (d q) (k q)) := by sorry

theorem routed_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    BinaryBank (fun q => routeBank (m q) (d q) (k q) (b q)) := by sorry

theorem placeIndex_fast (hy : BinaryBank Y) :
    BinaryBank (fun q => placeBank 1 (Y q)) := by sorry

theorem firstSide_fast (hy : BinaryBank Y) :
    TableBits (fun q => firstSide (Y q)) := by sorry

theorem marksRows_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    TableRows (fun q => marksRows (m q) (d q) (k q) (a q) (u q) (b q)) := by sorry

theorem marksBank_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (_ha : Fast a) (_hu : Fast u) (hb : Fast b) :
    BinaryBank (fun q => marksBank (m q) (d q) (k q) (a q) (u q) (b q)) := by sorry

end

theorem sweep_count (m a : ℕ) :
    sweepCount m a = m*(7*a+2 + 5*(13*bits m+1)) + returnCount m := by sorry

theorem marks_bound {m d k : ℕ} (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    marksCount m d k ≤ m*(10000*QueryKey.size m d^3) := by sorry

end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem rank_cost (m : ℕ) : rankCost m = (30*bits m+4)*m := by sorry

section
variable {n z m : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool}

theorem rank_safe (hz : z+2 ≤ n) (hx : ∀ i<m, X i<n) :
    Live n (rankCost m) (rankRows n z m X) := by sorry

theorem rank_before (hx : ∀ i<m, X i<n) :
    Available (n+rankCost m) m (1+bits m) (rankWord n m X) := by sorry

def rankResult (q : Input m 0) (i : Fin m) := ((q i).2,(marks q i).2.2.1)

theorem rank_run (q : Input m 0) (hz : FixedPair v z)
    (hx : ∀ i : Fin m, v (X i.val) = (q i).2)
    (h : Runs n (rankCost m) (rankRows n z m X) v) (i : Fin m) :
    Reads v (rankWord n m X i.val) (code (rankResult q i)) := by sorry

end

section
variable {n z m i : ℕ → ℕ} {X : ℕ → ℕ → ℕ}

theorem rankL_fast (hn : Fast n) (hm : Fast m) :
    Fast (fun q => rankL (n q) (m q)) := by sorry

theorem rankR_fast (hn : Fast n) (hm : Fast m) :
    Fast (fun q => rankR (n q) (m q)) := by sorry

theorem rankStep_fast (hn : Fast n) (hm : Fast m) (hi : Fast i) :
    Fast (fun q => rankStep (n q) (m q) (i q)) := by sorry

theorem rankCost_fast (hm : Fast m) : Fast (fun q => rankCost (m q)) := by sorry

set_option maxHeartbeats 1200000 in
theorem rankRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hx : TableBits X) :
    TableRows (fun q => rankRows (n q) (z q) (m q) (X q)) := by sorry

theorem rankWord_fast (hn : Fast n) (hm : Fast m) (hx : TableBits X) :
    BinaryBank (fun q => rankWord (n q) (m q) (X q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Row Halving Print Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => Nat.pair (u i) (v i)) := by sorry

theorem clockKey_fast {p : α → ℕ} {a : α → Token} (hp : Small p) (ha : Fast a) :
    Fast (fun i => clockKey (p i) (a i)) := by sorry

def loadRoom (p : ℕ) := 1+(2*p+4)+3

def insert (p b : ℕ) : WireRule 1 (2*p+4) 2 :=
  tapRule (fixedWord_safe 1 b (2*p+4))

def clear (p : ℕ) : WireRule (2*p+4) 1 2 :=
  tapRule (fixedWord_safe (2*p+4) 0 1)

theorem data_pos (p : ℕ) : 0 < 2*p+4 := by sorry

theorem load_width (p : ℕ) : 1+(2*p+4)+2 < loadRoom p := by sorry

def loadClock (p b : ℕ) :=
  wireBridge (insert p b) (clear p) (by decide) (data_pos p) (load_width p)

theorem loadClock_fee (p b : ℕ) : (loadClock p b).length ≤ 49+2*(2*p+4) := by sorry

theorem loadClock_run (p : ℕ) (x : ElementaryFixed.W p)
    (hi : 1 ≤ loadRoom p) (ho : 2*p+4 ≤ loadRoom p) :
    run (loadClock p x.toNat) (ReachPad hi (ket (zeros 1))) =
      ReachPad ho (ket (BitCircuit.code x)) := by sorry

def loadSpan (q : ℕ) := loadRoom q.unpair.1

def loadProgram (q : ℕ) : Circuit (loadSpan q) := loadClock q.unpair.1 q.unpair.2

theorem load_print : Uniform parameters loadSpan loadProgram := by sorry

theorem erase_print : Uniform parameters loadSpan (fun q => dagger (loadProgram q)) := by sorry

theorem loadProgram_eq (p : ℕ) (a : Token) :
    (⟨loadSpan (clockKey p a),loadProgram (clockKey p a)⟩ : Σ k, Circuit k) =
      ⟨loadRoom p,loadClock p (quant p (decode a).z).toNat⟩ := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Row Halving Print Shrink
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem headBits_fast (hM : Fast M) : Fast (fun q => headBits (M q)) := by sorry

theorem sideBits_fast (hM : Fast M) (hd : Fast d) :
    Fast (fun q => sideBits (M q) (d q)) := by sorry

theorem pairBits_fast (hM : Fast M) (hd : Fast d) :
    Fast (fun q => pairBits (M q) (d q)) := by sorry

theorem sideTaps_fast (hM : Fast M) (hd : Fast d) (hj : Fast j) (hz : Fast z) (ha : Fast a) :
    TableBits (fun q => sideTaps (M q) (d q) (j q) (z q) (a q)) := by sorry

theorem pairTaps_fast (hM : Fast M) (hd : Fast d) (hj : Fast j) :
    TableBits (fun q => pairTaps (M q) (d q) (j q)) := by sorry

theorem rule_fast (hM : Fast M) (hd : Fast d) (hj : Fast j) :
    WireRule.Printed (fun q => rule (M q) (d q) (j q)) := by sorry

section
variable {m D J : ℕ}

def room (m D J : ℕ) := pairBits m D + pairBits m J + 3

theorem pair_pos (hm : 1 ≤ m) (D : ℕ) : 0 < pairBits m D := by sorry

theorem space (m D J : ℕ) : pairBits m D + pairBits m J + 2 < room m D J := by sorry

def shrink (hm : 1 ≤ m) (D J : ℕ) : Circuit (room m D J) :=
  wireBridge (rule m D J) (rule m J D) (pair_pos hm _) (pair_pos hm _) (space m D J)

theorem shrink_run (hm : 1 ≤ m) (h : J ≤ D) (x : HalfRoute.Layout m J)
    (hi : pairBits m D ≤ room m D J) (ho : pairBits m J ≤ room m D J) :
    run (shrink hm D J) (ReachPad hi (ket (BitCircuit.code (packed (HalfRoute.widen h x))))) =
      ReachPad ho (ket (BitCircuit.code (packed x))) := by sorry

theorem shrink_fee (hm : 1 ≤ m) (D J : ℕ) :
    1 ≤ (shrink hm D J).length ∧
      (shrink hm D J).length ≤ 48 + pairBits m D + 2*pairBits m J := by sorry

end

theorem shrink_print (hM : Fast M) (hd : Fast d) (hj : Fast j) (hm : ∀ q, 1 ≤ M q) :
    Uniform parameters (fun q => room (M q) (d q) (j q)) (fun q => shrink (hm q) (d q) (j q)) := by sorry

def bridgeKey (m J : ℕ) := Nat.pair (m-1) J

def bridgeRoom (q : ℕ) := room (q.unpair.1+1) (2*q.unpair.2) q.unpair.2

def bridge (q : ℕ) : Circuit (bridgeRoom q) :=
  shrink (Nat.succ_pos q.unpair.1) (2*q.unpair.2) q.unpair.2

theorem print_forward : Uniform parameters bridgeRoom bridge := by sorry

theorem print_reverse : Uniform parameters bridgeRoom (fun q => dagger (bridge q)) := by sorry

theorem bridge_eq {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    (⟨bridgeRoom (bridgeKey m J),bridge (bridgeKey m J)⟩ : Σ k, Circuit k) =
      ⟨room m (2*J) J,shrink hm (2*J) J⟩ := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Chronology Frame Tableau
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem labelStart_bound (k j : ℕ) : labelStart k j + pathSpan k ≤ labelBits k := by sorry

theorem labelCoord_safe {i : ℕ} (hi : i<k) (j : ℕ) :
    Accepts (labelBits k) (SmallValid.bits k) (labelCoord k i j) := by sorry

theorem emitTableau_safe (n k : ℕ) : Accepts (labelBits k+2) (W n) (emitTableau n k) := by sorry

theorem labelCoord_read {L : FourierLabel k} (hx : AtBits v 0 (code (label L)))
    (i : Fin k) (j : Fin 4) :
    Reads v (labelCoord k i.val j.val) (code (FourierCode.coords L i j)) := by sorry

theorem emitTableau_run (h : k≤n) (L : FourierLabel k) :
    (tapRule (emitTableau_safe n k)).Maps (code (label L)) (records h (FourierCode.coords L)) := by sorry

theorem labelStart_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => labelStart (l q) (e q)) := by sorry

theorem labelCoord_fast (hl : Fast l) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => labelCoord (l q) (e q) (f q)) := by sorry

theorem emitTableau_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => emitTableau (l q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Results (inputSize m d) (marksSpan m) (marksCount m d k) (marksOutputs m d k a u b) := by sorry

def marksCircuit (m d k a u b : ℕ) : Circuit (marksSpace m d k) :=
  emitFlat (marks_safe m d k a u b) (marksOutputs_safe m d k a u b)

theorem marksCircuit_length (m d k a u b : ℕ) :
    marksSpan m+1 ≤ (marksCircuit m d k a u b).length ∧
    (marksCircuit m d k a u b).length ≤ 12*marksCount m d k+(marksSpan m+1) := by sorry

section
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def layerMarks (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :=
  marksCircuit m d k (siteCode e r) (boolCode e (QueryKey.live r)) (boolCode e (QueryKey.side r))

def marksBlank (x : Seq m d) (k : ℕ) : Bits (marksSpace m d k) :=
  join (code (LabelConversion.Packed.mk x))
    (zeros (1+scratchSize (marksSpan m) (marksCount m d k)))

theorem marks_zero (x : Seq m d) (i : Fin (marksSpace m d k)) (hi : inputSize m d ≤ i.val) :
    marksBlank x k i = false := by sorry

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
          (s (marksTarget m d k (marksIndex i j)) ^^ code (QueryScan.marks (QueryKey.encode e r k x) i) j) := by sorry

theorem marksCircuit_run (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    ∃ y, run (layerMarks e r k) (ket (marksBlank x k)) = ket y ∧
      run (dagger (layerMarks e r k)) (ket y) = ket (marksBlank x k) ∧
      Frame (marksTarget m d k) (marksBlank x k) y ∧
      y (marksTarget m d k (Fin.last _)) = false ∧
      ∀ (i : Fin m) (j : Fin (markWidth m)),
        y (marksTarget m d k (marksIndex i j)) = code (QueryScan.marks (QueryKey.encode e r k x) i) j := by sorry

def markedInput (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    Bits (marksSpace m d k) :=
  marksPacket (n:=inputSize m d) (t:=marksCount m d k) (marksBlank x k)
    (QueryScan.marks (QueryKey.encode e r k x))

theorem markedInput_decodes (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    markedInput e r x k ∘ marksAccessor (inputSize m d) m (marksCount m d k) =
      code (QueryScan.marks (QueryKey.encode e r k x)) := by sorry

theorem markedInput_frame (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    Frame (marksAccessor (inputSize m d) m (marksCount m d k))
      (marksBlank x k) (markedInput e r x k) := by sorry

theorem marksCircuit_exact (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    run (layerMarks e r k) (ket (marksBlank x k)) = ket (markedInput e r x k) ∧
    run (dagger (layerMarks e r k)) (ket (markedInput e r x k)) = ket (marksBlank x k) := by sorry

theorem marks_superposition {I : Type} [Fintype I] (e : Fin m ≃ S)
    (r : QueryKey.Layer S d) (k : ℕ) (x : I → Seq m d) (μ : I → ℂ) :
    run (layerMarks e r k) (∑ t, μ t • ket (marksBlank (x t) k)) =
      ∑ t, μ t • ket (markedInput e r (x t) k) ∧
    run (dagger (layerMarks e r k)) (∑ t, μ t • ket (markedInput e r (x t) k)) =
      ∑ t, μ t • ket (marksBlank (x t) k) := by sorry

theorem marksSpan_bound (hm : 1 < m) (d : ℕ) :
    marksSpan m+1 ≤ m*(4*QueryKey.size m d^3) := by sorry

theorem marksSpace_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    marksSpace m d k ≤ inputSize m d + m*(10006*QueryKey.size m d^3) := by sorry

theorem marksCircuit_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    (marksCircuit m d k a u b).length ≤ m*(120004*QueryKey.size m d^3) := by sorry

theorem marks_bill (lib : QueryPhysical.Library) (e : Fin m ≃ S) (r : QueryKey.Layer S d)
    (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    ∃ g ≤ m*(120004*QueryKey.size m d^3),
      QueryPhysical.Billed lib (layerMarks e r k) g [] ∧
      QueryPhysical.Billed lib (dagger (layerMarks e r k)) g [] := by sorry

end

section
variable {m d k a u b : ℕ → ℕ}

theorem marksSpan_fast (hm : Fast m) : Fast (fun q => marksSpan (m q)) := by sorry

theorem marksOutputs_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    TableBits (fun q => marksOutputs (m q) (d q) (k q) (a q) (u q) (b q)) := by sorry

theorem marksCircuit_print (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Uniform parameters (fun q => marksSpace (m q) (d q) (k q))
      (fun q => marksCircuit (m q) (d q) (k q) (a q) (u q) (b q)) := by sorry

end

def marksRequestSpace (q : ℕ) := marksSpace q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
def marksRequest (q : ℕ) :=
  marksCircuit q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

theorem marksRequest_print : Uniform parameters marksRequestSpace marksRequest ∧
    Uniform parameters marksRequestSpace (fun q => dagger (marksRequest q)) := by sorry

theorem marksRequest_eq {m d : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :
    (⟨marksRequestSpace (requestCode e r k), marksRequest (requestCode e r k)⟩ : Σ n, Circuit n) =
      ⟨marksSpace m d k, layerMarks e r k⟩ := by sorry

end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Ticket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem ticket_cost (m : ℕ) : ticketCost m = (51*bits m+15)*m := by sorry

section
variable {n z m : ℕ} {A : DataBank} {v : ℕ → Bool}

theorem pickBit_before (n m : ℕ) : ∀ i<m, pickBit n m i < testBase n m m := by sorry

theorem ticket_safe (hz : z+2 ≤ n) (ha : Available n m (markWidth m) A) (K : ℕ) :
    Live n (ticketCost m) (ticketRows n z m K A) := by sorry

theorem ticket_before (n m : ℕ) :
    Available (n+ticketCost m) m (1+bits m) (ticketBank n m) := by sorry

theorem ticket_run (x : Fin m → Mark m) (K : ℕ) (hu : ∀ _ : Fin m, stride K ≤ 2*m)
    (hz : FixedPair v z) (ha : ∀ i : Fin m, Reads v (A i.val) (code (x i)))
    (hr : Runs n (ticketCost m) (ticketRows n z m K A) v) (i : Fin m) :
    Reads v (ticketBank n m i.val) (code (rankResult (picked K x) i)) := by sorry

theorem picked_eq {M w : ℕ} (q : Input (2*M) w) (K : ℕ) :
    picked K (QueryScan.marks q) = InteractionLayerRoute.classKey q K := by sorry

theorem ticket_scan {M w K : ℕ} (q : Input (2*M) w) (hk : K ∈ QueryCapacity.buckets M)
    (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (QueryScan.marks q i)))
    (hr : Runs n (ticketCost (2*M)) (ticketRows n z (2*M) K A) v) (i : Fin (2*M)) :
    Reads v (ticketBank n (2*M) i.val) (code (InteractionLayerRoute.ticket q K i)) := by sorry

end

section
variable {n z m K i : ℕ → ℕ} {A : ℕ → DataBank}

theorem stride_fast (hk : Fast K) : Fast (fun q => stride (K q)) := by sorry

theorem testBase_fast (hn : Fast n) (hm : Fast m) (hi : Fast i) :
    Fast (fun q => testBase (n q) (m q) (i q)) := by sorry

theorem pickBit_fast (hn : Fast n) (hm : Fast m) :
    TableBits (fun q => pickBit (n q) (m q)) := by sorry

theorem ticketCost_fast (hm : Fast m) : Fast (fun q => ticketCost (m q)) := by sorry

theorem testBatch_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hk : Fast K)
    (ha : BinaryBank A) :
    TableRows (fun q => testBatch (n q) (z q) (m q) (K q) (A q)) := by sorry

theorem ticketRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hk : Fast K)
    (ha : BinaryBank A) :
    TableRows (fun q => ticketRows (n q) (z q) (m q) (K q) (A q)) := by sorry

theorem ticketBank_fast (hn : Fast n) (hm : Fast m) :
    BinaryBank (fun q => ticketBank (n q) (m q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Row Halving Print Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun x => level (l x) (u x) (j x) (t x)) := by sorry

theorem bridgeKey_fast {α : Type} [Data α] {m j : α → ℕ}
    (hm : Fast m) (hj : Fast j) : Fast (fun x => bridgeKey (m x) (j x)) := by sorry

theorem bridges_fast {α : Type} [Data α] {l m u j : α → ℕ}
    (hl : Fast l) (hm : Fast m) (hu : Fast u) (hj : Small j) :
    Fast (fun x => TMList.Rows.mk (bridges (l x) (m x) (u x) (j x))) := by sorry

theorem paired (L M r v : ℕ) (hi : i < J) :
    let j := level L r J i
    (bridges L M r J)[i]? = some (bridgeKey M j) ∧
    (calls L M r v J)[2*i]? = some (high M v L j) ∧
    (calls L M r v J)[2*i+1]? = some (low M v L j) ∧
    (high M v L j).z = (low M v L j).z := by sorry

theorem level_bounds (h : Input L M r v) (hi : i < explicitJ L M r A) :
    let j := level L r (explicitJ L M r A) i
    2 ≤ j ∧ base L r ≤ j ∧ 2*j+M ≤ 2^initialWidth L M r A := by sorry

theorem level_parameter (h : Input L M r v) (hl : 4 ≤ L)
    (hi : i < explicitJ L M r A) :
    let j := level L r (explicitJ L M r A) i
    Real.exp (-Real.pi*(high M v L j).z) = parameter (L^5) j L ∧
      Real.exp (-Real.pi*(low M v L j).z) = parameter (L^5) j L := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Row Halving Print Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem unpack_packed (x : HalfRoute.Layout M d) : unpack (packed x) = x := by sorry

theorem repack (M d : ℕ) :
    HasCost (@packed M d) 0 ∧ HasCost (@unpack M d) 0 := by sorry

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
    run (shrink hm d j) (ReachPad hi (wide hj hr h t x)) = ReachPad ho (state hj hr t x) := by sorry

theorem shrink_error (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (x : Domain M r v)
    (hi : pairBits M (2*j) ≤ room M (2*j) j) (ho : pairBits M j ≤ room M (2*j) j) :
    ‖run (shrink hm (2*j) j)
        (ReachPad hi (state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)) -
      ReachPad ho (state hj (by omega) (parameter B j L) x)‖ ≤ Real.exp (-A*L) := by sorry

theorem shrink_cost (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 2*j+M ≤ 2^b) :
    room M (2*j) j ≤ 12*M*(b+1) ∧
      (shrink hm (2*j) j).length ≤ 48*M*(b+1) := by sorry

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
    192*(0+0)+3*(width (HalfRoute.Layout M d)+width (PairBlock M d)) ≤ 24*M*b := by sorry

theorem by_label (hm : 1 ≤ M) (hd : 2 ≤ d) (hw : d+M ≤ 2^b) :
    Reach (fun x : Ix M d => ket (HalfRoute.enc M d hd x))
      (fun x => ket (enc M hd x)) (24*M*b) := by sorry

theorem by_state (hm : 1 ≤ M) (hd : 2 ≤ d) (hr : r ≤ d) (hw : d+M ≤ 2^b) (t : ℝ) :
    Reach (fun x : Domain M r v => HalfPhysical.state hd hr t x)
      (state hd hr t) (24*M*b) := by sorry

theorem packed_step (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Close (fun x : Domain M r v =>
        state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)
      (state hj (by omega) (parameter B j L)) (48*M*(b+1)) (Real.exp (-A*L)) := by sorry

theorem original_step (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Close (fun x : Domain M r v =>
        HalfPhysical.state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)
      (HalfPhysical.state hj (by omega) (parameter B j L))
      (96*M*(b+1)) (Real.exp (-A*L)) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Chronology Frame Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem frameRoom_fast : Fast frameRoom := by sorry

theorem imagePos (hk : 2≤k) : 0<k*bits k := by sorry

theorem labelPos (hk : 2≤k) : 0<labelBits k := by sorry

theorem framePos (hk : 2≤k) (h : k≤n) : 0<W n := by sorry

theorem imageFits (h : k≤n) : k*bits k ≤ W n := by sorry

theorem labelFits (h : k≤n) : labelBits k ≤ W n := by sorry

theorem frameBound : W n ≤ frameRoom n := by sorry

theorem imageBound (h : k≤n) : W n+k*bits k+2 < frameRoom n := by sorry

theorem labelBound (h : k≤n) : W n+labelBits k+2 < frameRoom n := by sorry

def inputCodec (hk : 2≤k) (h : k≤n) :=
  wireBridge (tapRule (readImages_safe h)) (tapRule (emitImages_safe n k))
    (framePos hk h) (imagePos hk) (imageBound h)
def labelCodec (hk : 2≤k) (h : k≤n) :=
  wireBridge (tapRule (gatherLabel_safe h)) (tapRule (emitTableau_safe n k))
    (framePos hk h) (labelPos hk) (labelBound h)

theorem frame_fee (n : ℕ) : 24*2+W n+2*W n ≤ SmallConvert.rowCost n := by sorry

theorem inputCodec_fee (hk : 2≤k) (h : k≤n) : (inputCodec hk h).length ≤ SmallConvert.rowCost n := by sorry

theorem labelCodec_fee (hk : 2≤k) (h : k≤n) : (labelCodec hk h).length ≤ SmallConvert.rowCost n := by sorry

theorem inputCodec_run (hk : 2≤k) (h : k≤n) (g : Perm k) :
    run (inputCodec hk h) (ReachPad frameBound (ket (records h (imageCols g)))) =
      ReachPad ((imageFits h).trans frameBound) (ket (imageBits (bits k) g)) := by sorry

theorem labelCodec_run (hk : 2≤k) (h : k≤n) (L : FourierLabel k) :
    run (labelCodec hk h) (ReachPad frameBound (ket (records h (FourierCode.coords L)))) =
      ReachPad ((labelFits h).trans frameBound) (ket (code (label L))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Permutation Network
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hN : Fast N) (ha : Fast a) : Fast (fun i => key (N i) (a i)) := by sorry

variable {L M r v J N : ℕ} {x : Token}

theorem fraction (h : Input L M r v) (hx : x ∈ callCode L M r v J) :
    0 < x.2.2.2 ∧ x.2.2.2 ≤ (decode x).D := by sorry

theorem denominator (h : Input L M r v) (hx : x ∈ callCode L M r v J)
    (hv : Valid M r N (decode x)) :
    0 < x.2.2.2 ∧ (x.2.2.2:ℝ) ≤ 2*Real.exp N := by sorry

theorem exists_key (h : Input L M r v) {c : RowHalvingScale.Call} (hc : c ∈ calls L M r v J)
    (hv : Valid M r N c) :
    ∃ a : Token, a ∈ callCode L M r v J ∧ decode a = c ∧
      c.z = -((a.2.2.1:ℝ)/a.2.2.2) ∧ 0 < a.2.2.2 ∧ (a.2.2.2:ℝ) ≤ 2*Real.exp N := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Row Halving Print Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem program_fast (A : ℕ) (C : ℝ) : Fast (program A C) := by sorry

def loadKeys (A : ℕ) (C : ℝ) (q : Job) :=
  ((produce A C q).2.vals.map fun y => Nat.pair (RowHalvingScale.digits A C q.1.val) y.2)

theorem loadKeys_fast (A : ℕ) (C : ℝ) :
    Fast (fun q => TMList.Rows.mk (loadKeys A C q)) := by sorry

theorem loadKeys_eq (A : ℕ) (C : ℝ) (L M r v : ℕ) :
    loadKeys A C (⟨L⟩,M,r,v) =
      (callCode L M r v (explicitJ L M r A)).map (clockKey (RowHalvingScale.digits A C L)) := by sorry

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
        ReachPad hy (state hj hr t x)‖ ≤ Real.exp (-(A:ℝ)*L) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Permutation Network Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem regular (lib : Library) (M j : ℕ) : ShrinkBill lib M j [] := by sorry

theorem packed (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (bill : ShrinkBill lib M j l) :
    Trace lib (fun x : Domain M r v =>
        state (by omega : 2 ≤ 2*j) (by omega) (parameter B j L) x)
      (state hj (by omega) (parameter B j L))
      ((200000*M*(b+1):ℕ):ℝ) (loss A L) l := by sorry

theorem packed_pair (hm : 2 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j) (hw : 2*j+M ≤ 2^b)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L))
    (high : Shift lib M (2*j) v (by omega) (parameter B j L) g (loss A L) a)
    (bill : ShrinkBill lib M j l)
    (low : Shift lib M j v (by omega) (parameter B j L) g' (loss A L) u) :
    Trace lib (fun x : Domain M r v => state (by omega : 2 ≤ 2*j) (by omega) 1 x)
      (state hj (by omega) 1) (stepFee M b g g') (loss A L + loss A L + loss A L) (a ++ l ++ u.reverse) := by sorry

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
      (J * (loss A L + loss A L + loss A L)) (history (fun i => U i ++ W i) V J) := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Frame Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun q => frameRoom (l q)) (fun q => inputCodec (hk q) (h q)) := by sorry

theorem labelCodec_print (hl : Fast l) (he : Fast e) (hk : ∀ q, 2≤e q) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => frameRoom (l q)) (fun q => labelCodec (hk q) (h q)) := by sorry

theorem frame_print_both (hl : Fast l) (he : Fast e) (hk : ∀ q, 2≤e q) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => frameRoom (l q)) (fun q => inputCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (inputCodec (hk q) (h q))) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => labelCodec (hk q) (h q)) ∧
    Uniform parameters (fun q => frameRoom (l q)) (fun q => dagger (labelCodec (hk q) (h q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      PermutationNetwork.key N (RowHalvingPrint.rowToken L u s w (RowHalvingPrint.pack c)) := by sorry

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
      (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (tolerance A L) bills := by sorry

theorem Book.shifts (b : Book V T lib N L M u s w B R H ε bills) :
    BilledSupply lib L M u s w (fun _ => B) ε bills := by sorry

theorem Book.bounded (b : Book V T lib N L M u s w B R H ε bills) :
    ∀ a ∈ changes L M u s w, Bounded B H (bills a) := by sorry

theorem Book.exact_price (b : Book V T lib N L M u s w B R H ε bills) :
    Supply L M u s w (fun a => Rows.cost T N L M u s w a) ε := by sorry

theorem Book.script (b : Book V T lib N L M u s w B R H ε bills)
    {E W : ℕ} {HE HW : ℝ} {lE lF : List ℕ} (he : Bounded E HE lE) (hf : Bounded W HW lF) :
    Bounded (4*B+3*W+E) (max H (max HE HW)) (fullScript L M u s w bills lE lF) := by sorry

theorem order (L M u s w : ℕ) (bills : Change → List ℕ) (lE lF : List ℕ) :
    ∃ a b : List Change, changes L M u s w = a ++ b ∧ a.length = 2 ∧ b.length = 2 ∧
      fullScript L M u s w bills lE lF = a.flatMap (emit bills) ++
        (triple lF).reverse ++ lE ++ b.flatMap (emit bills) := by sorry

theorem occurrence_sum (L M u s w : ℕ) (bills : Change → List ℕ)
    (lE lF : List ℕ) (f : ℕ → ℝ) :
    ((fullScript L M u s w bills lE lF).map f).sum =
      (((changes L M u s w).flatMap bills).map f).sum +
        3*(lF.map f).sum + (lE.map f).sum := by sorry

end FourierSchur.RowExtension

end
end

-- Row Circuit Generator Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    0 < x.2.2.2 ∧ x.2.2.2 ≤ (decode x).D := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Permutation Network Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      rowToken L r (base L r) v a := by sorry

theorem recover_level (h : Input L M r v) (j : ℕ) (hj : base L r ≤ j) (b : Bool) :
    recover L r v (decode (levelToken L M j v b)) = levelToken L M j v b := by sorry

theorem recover_token (h : Input L M r v) (hx : x ∈ callCode L M r v J) :
    recover L r v (decode x) = x := by sorry

theorem recover_list (h : Input L M r v) (J : ℕ) :
    (calls L M r v J).map (recover L r v) = callCode L M r v J := by sorry

theorem recover_call (h : Input L M r v) {c : Call} (hc : c ∈ calls L M r v J) :
    recover L r v c ∈ callCode L M r v J ∧ decode (recover L r v c) = c := by sorry

theorem undo_key (N L r v : ℕ) (c : Change) :
    key N (recover L r v (undo L r v c)) =
      Nat.pair (Nat.pair N c.cap) (Nat.pair (Nat.pair c.alphabet c.limit)
        (Nat.pair (base L r+v) (Nat.pair (L^2) (delta L r)))) := by sorry

def instruction (N : ℕ) (a : Token) := (key N a,a.1.2.2.2)
def script (N L M r v A : ℕ) :=
  (callCode L M r v (explicitJ L M r A)).map (instruction N)

theorem instruction_fast {α : Type} [Data α] {n : α → ℕ} {a : α → Token}
    (hn : Fast n) (ha : Fast a) : Fast (fun x => instruction (n x) (a x)) := by sorry

theorem script_fast {α : Type} [Data α] {n l m u w a : α → ℕ}
    (hn : Fast n) (hl : Small l) (hm : Fast m) (hu : Fast u) (hw : Fast w) (ha : Small a) :
    Fast (fun i => TMList.Rows.mk (script (n i) (l i) (m i) (u i) (w i) (a i))) := by sorry

theorem script_eq (h : Input L M r v) (N A : ℕ) :
    script N L M r v A = (calls L M r v (explicitJ L M r A)).map
      (instruction N ∘ recover L r v) := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Transform Reduction Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Billed (Extended lib) (T (key (L^2) x)).2 (count lib T L ts x) (ts x) := by sorry

theorem bill (h : Recorded V T lib L e ts x) :
    Billed (Extended lib) (box T L x) (count lib T L ts x) (ledger ts x) ∧
    Billed (Extended lib) (dagger (box T L x)) (count lib T L ts x) (ledger ts x).reverse := by sorry

theorem charge (h : Recorded V T lib L e ts x) (hw : Weighted lib w) :
    ((box T L x).length:ℝ) ≤ count lib T L ts x + ((ledger ts x).map w).sum ∧
    ((dagger (box T L x)).length:ℝ) ≤ count lib T L ts x +
      ((ledger ts x).reverse.map w).sum := by sorry

theorem action (h : Recorded V T lib L e ts x)
    (hd : 1 ≤ (decode x).change.alphabet)
    (ha : InteractionLayerNext.Acts (T (key (L^2) x)) (decode x).change.cap
      (decode x).change.alphabet (decode x).change.limit hd
      (Real.exp (-Real.pi*(decode x).z)) δ) :
    Shift lib (decode x).change.cap (decode x).change.alphabet (decode x).change.limit hd
      (Real.exp (-Real.pi*(decode x).z)) (count lib T L ts x) δ (ts x) := by sorry

theorem reverse_ledger (ts : Token → List ℕ) (z : List Token) :
    (z.flatMap (ledger ts)).reverse =
      z.reverse.flatMap (fun x => (ledger ts x).reverse) := by sorry

theorem bounded (h : Recorded V T lib L e ts x) :
    Bounded ((decode x).change.cap*(L^2)^e)
      (peak (decode x).change.cap (decode x).D ((L^2)^e)) (ledger ts x) := by sorry

def chunk (lib : Library) (T : ℕ → Σ n, Circuit n) (L m A : ℕ) (ts : Token → List ℕ)
    (q : Site) : Chunk :=
  let z := tickets L m (A+4) q
  ⟨q.cap m,q.divisor m,z.flatMap (ledger ts),(z.map (count lib T L ts)).sum⟩

def rate (L e : ℕ) := L^2 * (L^2)^e

theorem flatten {z : List Token} {M : ℕ} {H : ℝ} {f : Token → ℕ}
    (h : ∀ x ∈ z, f x ≤ M ∧ Bounded M H (ledger ts x)) :
    (z.map f).sum ≤ z.length*M ∧ Bounded (z.length*M) H (z.flatMap (ledger ts)) := by sorry

theorem receipt (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (hq : q ∈ program L m W) (ht : timed L m ((A:ℝ)+4) J b q)
    (hr : ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    Receipt m (rate L e) q (chunk lib T L m A ts q) := by sorry

theorem receipts {J b : Site → ℕ} (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (J q) (b q) q)
    (hr : ∀ q ∈ program L m W, ∀ x ∈ tickets L m (A+4) q, Recorded V T lib L e ts x) :
    List.Forall₂ (Receipt m (rate L e)) (program L m W)
      ((program L m W).map (chunk lib T L m A ts)) := by sorry

end Local
end FourierSchur.TransformReduction
end

end

-- Small Uniform Chronology Frame Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem frameExtra_fast (hl : Fast l) (he : Fast e) : Fast (fun q => frameExtra (l q) (e q)) := by sorry

theorem frameWidth_fast (hl : Fast l) (he : Fast e) : Fast (fun q => frameWidth (l q) (e q)) := by sorry

theorem roomCodec (n q : ℕ) : frameRoom n ≤ frameWidth n q := by sorry

theorem roomPeel (n q : ℕ) : peelRoom q ≤ frameWidth n q := by sorry

theorem roomQFT (n q : ℕ) : work q ≤ frameWidth n q := by sorry

def packetQFT (hk : 2≤k) (h : k≤n) (q : ℕ) :=
  widen (roomCodec n q) (inputCodec hk h) ++
  widen (roomPeel n q) (peel q) ++
  widen (roomQFT n q) (generatedQFT q) ++
  widen (roomCodec n q) (dagger (labelCodec hk h))

theorem packetQFT_print (hl : Fast l) (he : Fast e) (hf : Fast f)
    (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Uniform parameters (fun q => frameWidth (l q) (f q))
      (fun q => packetQFT (hk q) (h q) (f q)) := by sorry

theorem packetQFT_fee (hk : 2≤k) (h : k≤n) (hq : degree q=k) :
    (packetQFT hk h q).length ≤ (generatedQFT q).length+(n+2)*rowCost n := by sorry

def inSum (h : k≤n) (x : Perm k → ℂ) : Space (W n) :=
  ∑ g, x g • ket (records h (imageCols g))
def outSum (h : k≤n) (x : Perm k → ℂ) : Space (W n) :=
  ∑ L, SmallFourier.transform x L • ket (records h (FourierCode.coords L))

theorem inSum_full (x : Perm n → ℂ) : inSum le_rfl x = Krovi.source x := by sorry

theorem outSum_full (x : Perm n → ℂ) : outSum le_rfl x = Krovi.target x := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Circuit Generator Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (address L z).1.unpair.1.unpair.1 = L^2 ∧ recover (address L z) = z := by sorry

theorem address_fast {α : Type} [Data α] {l : α → ℕ} {z : α → Ticket}
    (hl : Fast l) (hz : Fast z) :
    Fast (fun i => address (l i) (z i)) := by sorry

theorem recover_fast : Fast recover := by sorry

variable {L d m W A : ℕ} {p : Deck}

theorem address_table (h : Tree L d m W (A:ℝ) p) (hu : usable L m W) :
    ((tape L d m W A).map (address L)).map (restore L ∘ recover) = p.requests := by sorry

theorem record_fraction (hu : usable L m W) {z : Ticket}
    (hz : z ∈ sequence (record L m W A)) :
    0 < z.1.2.2.2 ∧ z.1.2.2.2 ≤ (decode z.1).D := by sorry

theorem tape_fraction (hu : usable L m W) {z : Ticket} (hz : z ∈ tape L d m W A) :
    0 < z.1.2.2.2 ∧ z.1.2.2.2 ≤ (decode z.1).D := by sorry

end FourierSchur.RowCircuitGenerator

end
end

-- Transform Reduction Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Form L (RowHalvingPrint.rowToken L u s v code) := by sorry

theorem ticket_form (hl : 2 ≤ L) (hq : q.Valid L m W)
    (hx : x ∈ tickets L m A q) : Form L x := by sorry

theorem numerator_order {u v : ℕ} (hL : 2 ≤ L) (hu : 0 < u)
    (hm : 3*v ≤ 5*(L^5*u)) (he : L^2*v = 4*L^5*L^2*u) : False := by sorry

theorem unique_token {y : Token} (hL : 2 ≤ L)
    (hx : Form L x) (hy : Form L y) (hx' : 0 < x.2.2.2) (hy' : 0 < y.2.2.2)
    (h : decode x = decode y) : x = y := by sorry

/- This inverse is only used in the extensional real-valued fee
function. The executable address always uses the original token. -/
open scoped Classical in
def tokenOf (L : ℕ) (a : Call) : Token :=
  if h : ∃ x : Token, Form L x ∧ 0 < x.2.2.2 ∧ decode x = a then h.choose
  else ((0,0,0,false),0,0,0)

theorem token_decode (hL : 2 ≤ L) (hx : Form L x) (hx' : 0 < x.2.2.2) :
    tokenOf L (decode x) = x := by sorry

def OnClock (L : ℕ) (z : Ticket) : Prop :=
  let x := z.1
  let a := decode x
  Form L x ∧ 2 ≤ a.change.alphabet ∧ 0 < x.2.2.2 ∧ x.2.2.2 ≤ a.D ∧
  Valid a.change.cap 1 (L^2) a ∧ Real.exp (-((L^2:ℕ):ℝ)) ≤ (restore L z).2

theorem ticket_clock (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (hq : q ∈ program L m W) (ht : timed L m ((A:ℝ)+4) J b q)
    (hx : x ∈ tickets L m (A+4) q) : OnClock L (x,A+4) := by sorry

theorem tape_clock {a : ℝ} (tree : Tree L d m W a p) (ha : a = (A:ℝ))
    (hu : usable L m W) (he : (m:ℝ) ≤ Real.exp L)
    (hL : 1000 + 64*(a+7*d) ≤ (L:ℝ)) :
    ∀ z ∈ tape L d m W A, OnClock L z := by sorry

end FourierSchur.TransformReduction

end
end

-- Permutation Network Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Valid M 1 N ⟨⟨M,a.change.alphabet,a.change.limit,false⟩,a.D,a.z⟩ := by sorry

theorem one (hT : Layer61 V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M r v) (ha : a ∈ calls L M r v J) (hv : Valid M r N a)
    (hi : Ready V lib t N M a) :
    ∃ l, Paid V T lib t N L M r v e a l := by sorry

theorem Paid.compiled (h : Input L M r v) (hv : Valid M r N a)
    (hp : Paid V T lib t N L M r v e a l) (hd : Real.exp (-(N:ℝ)) ≤ allot A L) :
    RowHalvingScale.Bounded (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) l ∧
    ∀ hα : 1 ≤ a.change.alphabet,
      RowHalvingScale.Shift lib a.change.cap a.change.alphabet a.change.limit
        hα (time a) (M*N^e:ℕ) (allot A L) l := by sorry

theorem accuracy (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    (∀ a ∈ calls L M r v (explicitJ L M r A), Valid M r (L^2) a) ∧
    Real.exp (-((L^2:ℕ):ℝ)) ≤ allot A L := by sorry

theorem compile (hT : Layer61 V T t N₀ e) (hn : N₀ ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ))
    (hi : ∀ a ∈ calls L M r v (explicitJ L M r A), Ready V lib t (L^2) M a) :
    let N := L^2
    let J := explicitJ L M r A
    ∃ bills : Call → List ℕ,
      (∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a)) ∧
      Compiled lib L M r v J (M*N^e) (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) (allot A L) bills := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Permutation Network Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => job (l i) (m i) (u i) (w i) (a i) (j i)) := by sorry

def fetch (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let A := Nat.clog 2 z.unpair.1.unpair.2
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  let i := z.unpair.2.unpair.2.unpair.2.unpair.2
  instruction (L^2) (requestAt L M r v (explicitJ L M r A) i)

theorem fetch_fast : Fast fetch := by sorry

theorem fetch_job (L M r v A i : ℕ) :
    fetch (job L M r v A i) =
      instruction (L^2) (requestAt L M r v (explicitJ L M r A) i) := by sorry

def runAt (T : Driver) (z : ℕ) : Device :=
  Rows.directed (T (fetch z).1) (fetch z).2

variable {L M r v A i : ℕ} {a : Call}

theorem fetch_at (h : Input L M r v)
    (hi : (calls L M r v (explicitJ L M r A))[i]? = some a) :
    fetch (job L M r v A i) = (key (L^2) (recover L r v a),a.change.inverse) := by sorry

theorem runAt_eq (T : Driver) (h : Input L M r v)
    (hi : (calls L M r v (explicitJ L M r A))[i]? = some a) :
    runAt T (job L M r v A i) =
      Rows.directed (T (key (L^2) (recover L r v a))) a.change.inverse := by sorry

theorem terminal_same (T : Driver) (h : Input L M r v) {c : RowRecursionPrice.Change}
    (hc : c ∈ changes L M r (base L r) v)
    (hi : (calls L M r v (explicitJ L M r A))[i]? = some (undo L r v c)) :
    runAt T (job L M r v A i) =
      Rows.directed (T (Rows.key (L^2) L M r (base L r) v c)) (!c.inverse) := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Transform Reduction Local Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ((xs.map Chunk.gates).sum:ℝ) ≤ m * multiplier L P := by sorry

theorem accounts (lib : Library) (T : ℕ → Σ n, Circuit n) (L m A : ℕ)
    (ts : Token → List ℕ) (qs : List Site) :
    let xs := qs.map (chunk lib T L m A ts)
    let z := qs.flatMap (tickets L m (A+4))
    (xs.map Chunk.gates).sum = (z.map (count lib T L ts)).sum ∧
      xs.flatMap Chunk.tensors = z.flatMap (ledger ts) := by sorry

theorem total_cost {z : List Token}
    (hr : ∀ x ∈ z, Recorded V T lib L e ts x) (hw : Weighted lib w) :
    (z.map (fun x => ((box T L x).length:ℝ))).sum ≤
      ((z.map (count lib T L ts)).sum:ℝ) + ((z.flatMap (ledger ts)).map w).sum := by sorry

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
          22*invoice g (fourierChildren L m W) ≤ D.work p X + D.children X g := by sorry

end FourierSchur.TransformReduction.Local
end

end

-- Small Uniform Chronology Frame Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (widen h U) (ReachPad hx' x) = ReachPad hy' y := by sorry

theorem inputCodec_linear (hk : 2≤k) (h : k≤n) (x : Perm k → ℂ) :
    run (inputCodec hk h) (ReachPad frameBound (inSum h x)) =
      ReachPad ((imageFits h).trans frameBound)
        (∑ g, x g • ket (imageBits (bits k) g)) := by sorry

theorem labelCodec_linear (hk : 2≤k) (h : k≤n) (x : Perm k → ℂ) :
    run (dagger (labelCodec hk h))
      (ReachPad ((labelFits h).trans frameBound) (SmallLayer.fourier k (coef x))) =
      ReachPad frameBound (outSum h x) := by sorry

theorem peelRoom_image (q : ℕ) : degree q*bits (degree q) ≤ peelRoom q := by sorry

theorem peelRoom_digit (q : ℕ) : SmallDigits.size (degree q) ≤ peelRoom q := by sorry

theorem peel_linear (q : ℕ) (x : Perm (degree q) → ℂ) :
    run (peel q) (ReachPad (peelRoom_image q)
      (∑ g, x g • ket (imageBits (bits (degree q)) g))) =
      ReachPad (peelRoom_digit q) (SmallDigits.input (coef x)) := by sorry

theorem roomInput (n q : ℕ) : W n ≤ frameWidth n q := by sorry

theorem packetQFT_run (hk : 2≤k) (h : k≤n) (hq : degree q=k)
    (ha : SmallQFT.Action k (work q) (generatedQFT q) δ) (x : Perm k → ℂ) :
    ‖run (packetQFT hk h q) (ReachPad (roomInput n q) (inSum h x)) -
      ReachPad (roomInput n q) (outSum h x)‖ ≤ δ * ‖coef x‖ := by sorry

end FourierSchur.SmallUniform

end
end

-- Transform Reduction Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    paid T L (restore L z) = (gates T L z.1:ℝ) := by sorry

theorem invoke (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    (hz : OnClock L z) (hG : G ≤ (L^2)^t)
    (hv : Installed V lib (L^2) (decode z.1).change.cap (decode z.1).D G R δ) :
    ∃ l, actual V T lib L e z l ∧
      gates T L z.1 ≤ (decode z.1).change.cap * (L^2)^e * (1+R) := by sorry

theorem serve (layer : Layer61 V T t N₀ e) (hN : N₀ ≤ L^2)
    (hz : OnClock L z) (hs : ready V lib t (L^2) (decode z.1)) :
    ∃ l, actual V T lib L e z l := by sorry

theorem actual.available {l : List ℕ} (h : actual V T lib L e z l)
    (hl : 2 ≤ L) (hz : OnClock L z) :
    available (paid T L) (restore L z) := by sorry

theorem actual.device {l : List ℕ} (h : actual V T lib L e z l)
    (hz : OnClock L z) : Devices lib ((L^2)^e) (restore L z).2 (decode z.1) := by sorry

theorem actual.gate_bound {l : List ℕ} {w : ℕ → ℝ}
    (h : actual V T lib L e z l) (hw : Weighted lib w) (hK : 0 ≤ K)
    (hr : max 1 (((decode z.1).change.cap:ℝ) / (decode z.1).D) ≤ H)
    (hx : ∀ b : ℕ, (b:ℝ) ≤ H * ((L^2)^e:ℕ) → w b ≤ (b:ℝ)^2*K) :
    (gates T L z.1:ℝ) ≤ (decode z.1).change.cap * ((((L^2)^e:ℕ):ℝ)*(1+K)) := by sorry

end FourierSchur.TransformReduction

end
end

-- Permutation Network Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (ledger bills L M r v).reverse := by sorry

theorem terminal_item (hp : ∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a))
    (hg : G ≤ N^t) (hi : Installed V lib N M (base L r+v) G R δ)
    (c : Change) (hc : c ∈ changes L M r (base L r) v) :
    let u := T (Rows.key N L M r (base L r) v c)
    Trace V lib N M c.alphabet (base L r+v) (M*N^e)
        (max 1 ((M:ℝ)/(base L r+v:ℕ))*(N:ℝ)^e) u (rowBill bills L r v c) ∧
      Rows.cost T N L M r (base L r) v c ≤ M*N^e*(1+R) ∧
      ∀ hd : 1 ≤ c.alphabet, Acts u M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L r)) (Real.exp (-(N:ℝ))) := by sorry

theorem terminal_paid (h : Input L M r v)
    (hp : ∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a))
    (hg : G ≤ N^t) (hi : Installed V lib N M (base L r+v) G R δ) :
    let cs := changes L M r (base L r) v
    let g := Rows.cost T N L M r (base L r) v
    let H := max 1 ((M:ℝ)/(base L r+v:ℕ))*(N:ℝ)^e
    Supply L M r (base L r) v (fun c => (g c:ℝ)) (Real.exp (-(N:ℝ))) ∧
      Bounded (4*(M*N^e)) H (ledger bills L M r v) ∧
      Bounded (4*(M*N^e)) H (cs.reverse.map (undo L r v) |>.flatMap (emit bills)) ∧
      (cs.map g).sum ≤ 4*(M*N^e)*(1+R) := by sorry

end FourierSchur.PermutationNetwork

end
end
