import Reference.Interactions.LedgerChosen
import Reference.Uniformity.AssemblyTM
import Reference.RepresentationTheory.SchurEncoding
import Reference.CircuitPrimitives.WidthSubset
import Reference.RowOperations.RowRecursionPathRead

-- Discrete Gaussian Print Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cut_before (n d : ℕ) : cutFlag n d < n+cutCount d := by sorry

theorem cut_safe (hz : z+2 ≤ n) (hd : p ≤ d) (hy : Accepts n (p+1) Y)
    (hh : Accepts n (2*d+4) H) : Live n (cutCount d) (cutRows n z d p Y H) := by sorry

theorem negative_power (w p : ℕ) :
    (BitVec.allOnes w <<< p) = BitVec.ofInt w (-(2:ℤ)^p) := by sorry

theorem negative_stores (hz : FixedPair v z) (w p : ℕ) :
    Stores v (shifted z p (fun _ => z+1)) (BitVec.ofInt w (-(2:ℤ)^p)) := by sorry

theorem arithmetic_stores {x : BitVec w} (hh : Stores v H x) (s : ℕ) :
    Stores v (beyond s (signHigh w H)) (x.sshiftRight s) := by sorry

theorem cut_run (hz : FixedPair v z) (hd : p ≤ d) (hy : Stores v Y y)
    (hh : Stores v H h) (hr : Runs n (cutCount d) (cutRows n z d p Y H) v) :
    v (cutFlag n d) = decide (y.toNat < cut p (val h)) := by sorry

theorem cut_bound (d : ℕ) : cutCount d ≤ compareFee d := by sorry

end

section
variable {n z d p : ℕ → ℕ} {Y H : ℕ → ℕ → ℕ}

theorem cutWidth_fast (hd : Small d) : Fast (fun q => 2*d q+4) := by sorry

theorem cutCount_fast (hd : Small d) : Fast (fun q => cutCount (d q)) := by sorry

theorem cutFlag_fast (hn : Fast n) (hd : Small d) :
    Fast (fun q => cutFlag (n q) (d q)) := by sorry

theorem cutRows_fast (hn : Fast n) (hz : Fast z) (hd : Small d) (hp : Small p)
    (hy : TableBits Y) (hh : TableBits H) :
    TableRows (fun q => cutRows (n q) (z q) (d q) (p q) (Y q) (H q)) := by sorry

end
end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Candidate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        !candidate w d ((x,y),r) := by sorry

def rejectFee (w d : ℕ) := mulFee (wide w d)+(mulFee (wide w d)+sltFee (wide w d))
def rejectAddr (n w d : ℕ) := sltAddr (n+mulFee (wide w d)+mulFee (wide w d)) (wide w d)
def rejectRows (n z w d : ℕ) (X Y A : ℕ → ℕ) :=
  let u := wide w d
  let i := zeroHigh z d A
  let b := n+mulFee u
  concatAt (mulFee u) (mulRows n z u i i)
    (concatAt (mulFee u) (mulRows b z u (mulWord n u) (signHigh w Y))
      (sltRows (b+mulFee u) u (signHigh w X) (mulWord b u)))

theorem reject_before (n w d : ℕ) : rejectAddr n w d < n+rejectFee w d := by sorry

theorem reject_safe (hw : 0 < w) (hz : z < n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ha : Accepts n d A) : Live n (rejectFee w d) (rejectRows n z w d X Y A) := by sorry

theorem reject_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (ha : Stores v A r) (h : Runs n (rejectFee w d) (rejectRows n z w d X Y A) v) :
    v (rejectAddr n w d) = !candidate w d ((x,y),r) := by sorry

theorem reject_bound (w d : ℕ) : rejectFee w d ≤ 2*cmpCost w d := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (inputs t m d) (Nat.clog 2 d) (address t d i.val) := by sorry

theorem packed_holds (u : Bits t) (x : Fin m → Fin d) (i : Fin m) :
    Holds (address_safe t d i) (packed u x) (x i) := by sorry

def slot (hm : 0 < m) (i : ℕ) : Fin m := ⟨i%m,Nat.mod_lt i hm⟩

theorem slot_eq (hm : 0 < m) (i : Fin m) : slot hm i.val = i := by sorry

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
      factor k A B p x i • ket (join (packed u x) (zeros (scratch d k))) := by sorry

theorem product_run {N : ℕ} (U : ℕ → Circuit N) (v : Space N) (f : Fin m → ℂ)
    (h : ∀ i : Fin m, run (U i.val) v = f i • v) :
    run ((List.range m).flatMap U) v = (∏ i, f i) • v := by sorry

theorem sweep_run (hm : 0 < m) (k A B : ℕ) (p : Fin 3) (u : Bits t) (x : Fin m → Fin d) :
    run (sweep hm t d k A B p) (ket (join (packed u x) (zeros (scratch d k)))) =
      (∏ i, factor k A B p x i) • ket (join (packed u x) (zeros (scratch d k))) := by sorry

theorem sweep_length (hm : 0 < m) (t d k A B : ℕ) (p : Fin 3) :
    m*(4*count d k+3) ≤ (sweep hm t d k A B p).length ∧
      (sweep hm t d k A B p).length ≤ m*(24*count d k+3) := by sorry

theorem sweep_cost (hm : 0 < m) (t : ℕ) {d k : ℕ} (hk : k ≤ Nat.clog 2 d)
    (A B : ℕ) (p : Fin 3) :
    (sweep hm t d k A B p).length + scratch d k ≤ m*(384*InteractionLayerWire.phaseRate d+3) := by sorry

end

section
variable {t m d k A B i : ℕ → ℕ} {p : ℕ → Fin 3}

theorem inputs_fast (ht : Fast t) (hm : Fast m) (hd : Fast d) :
    Fast (fun q => inputs (t q) (m q) (d q)) := by sorry

theorem address_fast (ht : Fast t) (hd : Fast d) (hi : Fast i) :
    TableBits (fun q => address (t q) (d q) (i q)) := by sorry

theorem bank_fast (ht : Fast t) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => bank (t q) (m q) (d q) (k q)) := by sorry

theorem entry_print (hm : ∀ q, 0 < m q) (ht : Fast t) (hM : Fast m) (hd : Fast d)
    (hk : Fast k) (hA : Fast A) (hB : Fast B) (hp : Fast (fun q => (p q).val)) (hi : Fast i) :
    Uniform parameters (fun q => bank (t q) (m q) (d q) (k q))
      (fun q => entry (hm q) (t q) (d q) (k q) (A q) (B q) (p q) (i q)) := by sorry

theorem sweep_print (hm : ∀ q, 0 < m q) (ht : Fast t) (hM : Fast m) (hd : Fast d)
    (hk : Fast k) (hA : Fast A) (hB : Fast B) (hp : Fast (fun q => (p q).val)) :
    Uniform parameters (fun q => bank (t q) (m q) (d q) (k q))
      (fun q => sweep (hm q) (t q) (d q) (k q) (A q) (B q) (p q)) := by sorry

end
end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live (inputSize m d) (routeCount m d k) (routeRows m d k a u b) := by sorry

theorem route_before (m d k b : ℕ) :
    Results (inputSize m d) (routeSpan m d) (routeCount m d k) (routeOutputs m d k b) := by sorry

def routeCircuit (m d k a u b : ℕ) : Circuit (routeSpace m d k) :=
  emitFlat (route_safe m d k a u b) (route_before m d k b)

theorem route_length (m d k a u b : ℕ) :
    routeSpan m d+1 ≤ (routeCircuit m d k a u b).length ∧
    (routeCircuit m d k a u b).length ≤ 12*routeCount m d k+(routeSpan m d+1) := by sorry

theorem route_bound {m d k : ℕ} (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    let w := scanWidth m (keyBits m d)
    (routeCircuit m d k a u b).length ≤
      25 + m*(1200*QueryKey.size m d^3+w+24*(1+11*w)*SmallValid.bits m^2) := by sorry

section
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def layerRoute (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :=
  routeCircuit m d k (siteCode e r) (boolCode e (QueryKey.live r)) (boolCode e (QueryKey.side r))

def routeBlank (x : Seq m d) (k : ℕ) : Bits (routeSpace m d k) :=
  join (code (LabelConversion.Packed.mk x))
    (zeros (1+scratchSize (routeSpan m d) (routeCount m d k)))

theorem route_zero (x : Seq m d) (i : Fin (routeSpace m d k)) (hi : inputSize m d ≤ i.val) :
    routeBlank x k i = false := by sorry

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
        (packedCell (RoutingRecord.tag (stream q) (QueryScan.perm q i).val)) := by sorry

theorem route_run (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    let q := QueryKey.encode e r k x
    ∃ y, run (layerRoute e r k) (ket (routeBlank x k)) = ket y ∧
      run (dagger (layerRoute e r k)) (ket y) = ket (routeBlank x k) ∧
      Frame (routeTarget m d k) (routeBlank x k) y ∧
      y (routeTarget m d k (Fin.last _)) = false ∧
      ∀ (i : Fin m) (j : Fin (scanWidth m (keyBits m d))),
        y (routeTarget m d k (stableBit (keyBits m d) 1 i j)) =
          (packedCell (RoutingRecord.tag (stream q) (QueryScan.perm q i).val)).testBit j.val := by sorry

end

section
variable {m d k a u b : ℕ → ℕ}

theorem routeCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => routeCount (m q) (d q) (k q)) := by sorry

theorem routeInput_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    BinaryBank (fun q => routeInput (m q) (d q) (k q) (b q)) := by sorry

theorem routeRows_fast (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    TableRows (fun q => routeRows (m q) (d q) (k q) (a q) (u q) (b q)) := by sorry

theorem routeOutputs_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    TableBits (fun q => routeOutputs (m q) (d q) (k q) (b q)) := by sorry

theorem route_print (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Uniform parameters (fun q => routeSpace (m q) (d q) (k q))
      (fun q => routeCircuit (m q) (d q) (k q) (a q) (u q) (b q)) := by sorry

end

def routeRequestSpace (q : ℕ) := routeSpace q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
def routeRequest (q : ℕ) :=
  routeCircuit q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

theorem routeRequest_print : Uniform parameters routeRequestSpace routeRequest ∧
    Uniform parameters routeRequestSpace (fun q => dagger (routeRequest q)) := by sorry

theorem routeRequest_eq {m d : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :
    (⟨routeRequestSpace (requestCode e r k), routeRequest (requestCode e r k)⟩ : Σ n, Circuit n) =
      ⟨routeSpace m d k, layerRoute e r k⟩ := by sorry

section
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

theorem route_cubic (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    (routeCircuit m d k a u b).length ≤ m * (2574*QueryKey.size m d^3) := by sorry

theorem route_bill (lib : QueryPhysical.Library) (e : Fin m ≃ S) (r : QueryKey.Layer S d)
    (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    ∃ g ≤ m * (2574*QueryKey.size m d^3),
      QueryPhysical.Billed lib (layerRoute e r k) g [] ∧
      QueryPhysical.Billed lib (dagger (layerRoute e r k)) g [] := by sorry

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
        run (dagger (layerRoute e r k)) (∑ t, μ t • ket (y t)) = ∑ t, μ t • ket (routeBlank (x t) k) := by sorry

end

end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Trial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem trial_before (n w d : ℕ) : Accepts (n+trialFee w d) d (trialWord n w d) := by sorry

theorem trial_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ha : Accepts n d A) (b : ℕ) : Live n (trialFee w d) (trialRows n z w d b X Y A) := by sorry

theorem trial_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (ha : Stores v A r) (h : Runs n (trialFee w d) (trialRows n z w d b X Y A) v) :
    Stores v (trialWord n w d) (ElementarySearch.update (candidate w d) b ((x,y),r)).2 := by sorry

theorem trial_bound (w d : ℕ) :
    trialFee w d ≤ 2*(2*(2+8*(d+1)^2)+cmpCost w d+3*d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Ticket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ⟨bank t m d k,sweep hm t d k A B p⟩ := by sorry

theorem family_print {t m d k A B i : ℕ → ℕ}
    (ht : Fast t) (hm : Fast m) (hd : Fast d) (hk : Fast k) (ha : Fast A) (hb : Fast B)
    (hi : Fast i) :
    Uniform parameters (fun q => bank (t q) (m q+1) (d q) (k q))
      (fun q => sweep (Nat.succ_pos (m q)) (t q) (d q) (k q) (A q) (B q) (phaseIndex (i q))) := by sorry

theorem generate_print : Uniform parameters total generate := by sorry

theorem generate_inverse_print :
    Uniform parameters total (fun q => dagger (generate q)) := by sorry

end FourierSchur.InteractionLayerFlag

end
end

-- Small Uniform Chronology Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem rootBase_next (n w d i : ℕ) : rootBase n w d (i+1) = rootBase n w d i+trialFee w d := by sorry

theorem rootPrior_next (n z w d i : ℕ) :
    rootPrior n z w d (i+1) = trialWord (rootBase n w d i) w d := by sorry

theorem rootPrior_before (hz : z < n) (w d i : ℕ) :
    Accepts (rootBase n w d i) d (rootPrior n z w d i) := by sorry

theorem root_before (hz : z < n) (w d : ℕ) :
    Accepts (n+rootFee w d) d (rootWord n z w d) := by sorry

theorem root_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (d : ℕ) : Live n (rootFee w d) (rootRows n z w d X Y) := by sorry

theorem root_tail (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (rootFee w d) (rootRows n z w d X Y) v)
    (i j : ℕ) (he : i+j=d) (hr : Stores v (rootPrior n z w d i) r) :
    Stores v (rootWord n z w d) (ElementarySearch.loop (candidate w d) j ((x,y),r)) := by sorry

theorem root_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (rootFee w d) (rootRows n z w d X Y) v) :
    Stores v (rootWord n z w d) (root d (x,y)) := by sorry

theorem root_bound (w d : ℕ) : rootFee w d ≤ 2*charge d (cmpCost w d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryQFT.number (fun i => F (e i)) = InteractionLayerWindow.boolCode e F := by sorry

theorem side_code (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d)) :
    sideMask e xs = InteractionLayerWindow.boolCode e (QueryKey.side xs) := by sorry

theorem mask_bound (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d)) (back : Bool) :
    sideMask e xs < 2^(2*k) ∧ signMask e back < 2^(2*k) := by sorry

def angle (p : Fin 3) (back : Bool) := if back then -sample p else sample p

def layer (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t n : ℕ) (p : Fin 3) (back : Bool) : Circuit (bank t (2*k) d n) :=
  sweep (by omega : 0 < 2*k) t d n (sideMask e xs) (signMask e back) p

theorem layer_cost (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t : ℕ) (hn : n ≤ Nat.clog 2 d) (p : Fin 3) (back : Bool) :
    (layer hk e xs t n p back).length + scratch d n ≤ phaseFee k d := by sorry

theorem layer_ticket (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t n : ℕ) (p : Fin 3) (back : Bool) :
    let q := ticket t (2*k) d n (sideMask e xs) (signMask e back) p
    (⟨total q,generate q⟩ : Σ w, Circuit w) = ⟨bank t (2*k) d n,layer hk e xs t n p back⟩ := by sorry

theorem site_factor (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (n : ℕ) (p : Fin 3) (back : Bool) (x : Sites k → Fin d) (i : Fin (2*k)) :
    factor n (sideMask e xs) (signMask e back) p (x ∘ e) i =
      site xs n (angle p back) (e i) x := by sorry

theorem layer_basis (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (n : ℕ) (p : Fin 3) (back : Bool) (u : Bits t) (x : Sites k → Fin d) :
    run (layer hk e xs t n p back) (ket (join (packed u (x ∘ e)) (zeros (scratch d n)))) =
      (∏ s, site xs n (angle p back) s x) • ket (join (packed u (x ∘ e)) (zeros (scratch d n))) := by sorry

def label (e : Fin (2*k) ≃ Sites k) (τ : J → Bits t)
    (i : J × (Sites k → Fin d)) : Bits (inputs t (2*k) d) :=
  packed (τ i.1) (i.2 ∘ e)

theorem label_inj (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) : Function.Injective (label (d:=d) e τ) := by sorry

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
      state e hτ n (fun j => rotation (field xs) (angle p back) (v j)) := by sorry

theorem layer_reverse (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (hl : Level n xs)
    (p : Fin 3) (back : Bool) (v : J → Full k d) :
    run (dagger (layer hk e xs t n p back)) (state e hτ n v) =
      state e hτ n (fun j => rotation (field xs) (-angle p back) (v j)) := by sorry

open QuerySegmentsConjugate (bar bar_apply)
open QueryCapacityPack (bar_sum bar_ket)

theorem real_encoding (d : ℕ) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) : QuerySegmentsFlags.RealEncoding (embed d e hτ) := by sorry

theorem layer_reach {X : Type} (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (hn : n ≤ Nat.clog 2 d) (hl : Level n xs)
    (p : Fin 3) (back : Bool) (v : X → J → Full k d) :
    Reach (fun u => embed d e hτ (WithLp.toLp 2 (v u)))
      (fun u => embed d e hτ (WithLp.toLp 2
        (fun j => rotation (field xs) (angle p back) (v u j)))) (phaseFee k d) := by sorry

open InteractionLayerWire (raw mid target cut_pulse)

/-- The two sides of a digital pulse use exactly one circuit and its
adjoint. The signed time and both physical states use the bank conventions. -/
theorem conjugators {X : Type} (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) {τ : J → Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (hl : Level n xs) (p : Fin 3) (a : ℝ)
    (u : J → ℝ) (v : X → J → Full k d) (x : X) :
    run (dagger (layer hk e xs t n p false)) (state e hτ n (v x)) =
        state e hτ n (raw xs p v x) ∧
      run (layer hk e xs t n p false) (state e hτ n (mid xs a u p v x)) =
        state e hτ n (target xs a u p v x) := by sorry

theorem conjugators_cost (hk : 0 < k) (e : Fin (2*k) ≃ Sites k) (xs : List (Strip k d))
    (t : ℕ) (hn : n ≤ Nat.clog 2 d) (p : Fin 3) :
    let C := layer hk e xs t n p false
    (dagger C).length + C.length + scratch d n ≤ 2*phaseFee k d := by sorry

end FourierSchur.InteractionLayerFlag

end
end

-- Small Uniform Chronology Root TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => wide (e q) (g q)) := by sorry

theorem rejectFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => rejectFee (e q) (g q)) := by sorry

theorem rejectAddr_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => rejectAddr (l q) (e q) (g q)) := by sorry

theorem rejectRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => rejectRows (l q) (f q) (e q) (g q) (S q) (T q) (U q)) := by sorry

theorem trialFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => trialFee (e q) (g q)) := by sorry

theorem trialWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => trialWord (l q) (e q) (g q)) := by sorry

theorem trialRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hj : Fast j)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => trialRows (l q) (f q) (e q) (g q) (j q) (S q) (T q) (U q)) := by sorry

theorem rootFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => rootFee (e q) (g q)) := by sorry

theorem rootBase_fast (hl : Fast l) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => rootBase (l q) (e q) (g q) (i q)) := by sorry

theorem rootPrior_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => rootPrior (l q) (f q) (e q) (g q) (i q)) := by sorry

theorem rootWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => rootWord (l q) (f q) (e q) (g q)) := by sorry

theorem rootRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => rootRows (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quotient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+quotientFee w p) (w+p+1) (quotientWord n z w p) := by sorry

theorem quotient_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (p : ℕ) : Live n (quotientFee w p) (quotientRows n z w p X Y) := by sorry

theorem quotient_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (quotientFee w p) (quotientRows n z w p X Y) v) :
    Stores v (quotientWord n z w p) (ElementaryRatio.division p (x,y)).2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Quotient TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => divWidth (e q) (g q)) := by sorry

theorem quotientFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => quotientFee (e q) (g q)) := by sorry

theorem quotientWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => quotientWord (l q) (f q) (e q) (g q)) := by sorry

theorem quotientRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => quotientRows (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

theorem quotient_bound (w p : ℕ) : quotientFee w p ≤ 2*ElementaryRatio.divCharge w p := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Content
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Stores v (zeroHigh z (digits k) X) (BitVec.ofInt (wordWidth k) i.val) := by sorry

theorem content_before (n k : ℕ) : Accepts (n+contentFee k) (wordWidth k) (contentWord n k) := by sorry

theorem content_safe (hz : z+2 ≤ n) (hx : Accepts n (itemSpan k) X) :
    Live n (contentFee k) (contentRows n z k X) := by sorry

theorem content_run {x : Item k} (hz : FixedPair v z) (hx : Reads v X (code x))
    (h : Runs n (contentFee k) (contentRows n z k X) v) :
    Stores v (contentWord n k) (BitVec.ofInt (wordWidth k) (SmallCornersBits.value x)) := by sorry

theorem wordWidth_fast : Fast wordWidth := by sorry

theorem contentFee_fast : Fast contentFee := by sorry

theorem contentWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => contentWord (l q) (e q)) := by sorry

theorem contentRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hs : TableBits S) :
    TableRows (fun q => contentRows (l q) (f q) (e q) (S q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Delta
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem delta_before (n k : ℕ) : Accepts (n+deltaFee k) (wordWidth k) (deltaWord n k) := by sorry

theorem delta_safe (hz : z+2 ≤ n) (hx : Accepts n (itemSpan k) X) (hy : Accepts n (itemSpan k) Y) :
    Live n (deltaFee k) (deltaRows n z k X Y) := by sorry

theorem delta_run {x y : Item k} (hz : FixedPair v z) (hx : Reads v X (code x))
    (hy : Reads v Y (code y)) (h : Runs n (deltaFee k) (deltaRows n z k X Y) v) :
    Stores v (deltaWord n k) (SmallProbability.delta x y) := by sorry

theorem deltaFee_fast : Fast deltaFee := by sorry

theorem deltaWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => deltaWord (l q) (e q)) := by sorry

theorem deltaRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => deltaRows (l q) (f q) (e q) (S q) (T q)) := by sorry

theorem delta_bound (k : ℕ) : deltaFee k ≤ SmallProbability.deltaPrice k := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem factor_before (n k p : ℕ) : Accepts (n+factorFee k p) (p+1) (factorWord n k p) := by sorry

theorem item_flag (k : ℕ) : 0 < itemSpan k := by sorry

theorem factor_safe (hz : z+2 ≤ n) (hx : Accepts n (itemSpan k) X) (hy : Accepts n (itemSpan k) Y)
    (ha : Accepts n (itemSpan k) A) (p : ℕ) :
    Live n (factorFee k p) (factorRows n z k p X Y A) := by sorry

theorem factor_run {x y a : Item k} (hz : FixedPair v z) (hx : Reads v X (code x))
    (hy : Reads v Y (code y)) (ha : Reads v A (code a))
    (h : Runs n (factorFee k p) (factorRows n z k p X Y A) v) :
    Stores v (factorWord n k p)
      (if y.1 then SmallProbability.quotient p x y a else SmallProbability.unit p) := by sorry

theorem factor_bound (k p : ℕ) : factorFee k p ≤ 2*SmallProbability.termPrice k p := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Factor TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => factorFee (e q) (g q)) := by sorry

theorem factorWord_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    TableBits (fun q => factorWord (l q) (e q) (g q)) := by sorry

theorem factorRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    TableRows (fun q => factorRows (l q) (f q) (e q) (g q) (S q) (T q) (U q)) := by sorry

def truncateFee (p : ℕ) := mulFee (2*p+2)
def truncateWord (n p : ℕ) := beyond p (mulWord n (2*p+2))
def truncateRows (n z p : ℕ) (X Y : ℕ → ℕ) :=
  mulRows n z (2*p+2) (zeroHigh z (p+1) X) (zeroHigh z (p+1) Y)

theorem truncate_before (n p : ℕ) : Accepts (n+truncateFee p) (p+1) (truncateWord n p) := by sorry

theorem truncate_safe (hz : z < n) (hx : Accepts n (p+1) X) (hy : Accepts n (p+1) Y) :
    Live n (truncateFee p) (truncateRows n z p X Y) := by sorry

theorem truncate_run {x y : Word p} (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (truncateFee p) (truncateRows n z p X Y) v) :
    Stores v (truncateWord n p) (SmallProbability.mul p x y) := by sorry

theorem truncate_bound (p : ℕ) : truncateFee p ≤ SmallProbability.multPrice p := by sorry

theorem truncateFee_fast : Fast truncateFee := by sorry

theorem truncateWord_fast (hl : Fast l) (hg : Fast g) :
    TableBits (fun q => truncateWord (l q) (g q)) := by sorry

theorem truncateRows_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => truncateRows (l q) (f q) (g q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Directed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    directedValue p B i 0 = SmallProbability.unit p := by sorry

theorem directed_succ (B : SmallCornersBits.Data k) (i : Slot k) (j : ℕ) (hj : j < cap k) :
    directedValue p B i (j+1) = SmallProbability.mul p
      (term p B i ⟨cap k-1-j,by omega⟩) (directedValue p B i j) := by sorry

theorem directed_perm (k : ℕ) :
    (List.finRange (cap k)).Perm (Finset.univ.toList : List (Slot k)) := by sorry

theorem directed_lower (s : Shape k) (i : Slot k) :
    Lower (directedScore p (book s) i) (prob s i) (2*cap k) := by sorry

theorem directed_estimate (s : Shape k) :
    Estimate (L:=L) (directedScore (precision L) (book s)) (prob s) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Mate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    matePort k i.val j.val = addPort k (SmallProbability.skip i j).val := by sorry

theorem addPort_safe (i : Slot k) : Accepts (renderSpan k) (itemSpan k) (addPort k i.val) := by sorry

theorem removePort_safe (j : Slot k) :
    Accepts (renderSpan k) (itemSpan k) (removePort k j.val) := by sorry

theorem removePort_read (hb : AtBits v 0 (code (asBook B))) (j : Slot k) :
    Reads v (removePort k j.val) (code (B.2 j)) := by sorry

def termRows (n z k p i j : ℕ) :=
  factorRows n z k p (addPort k i) (removePort k j) (matePort k i j)
theorem term_safe (hz : z+2 ≤ n) (hn : renderSpan k ≤ n) (p : ℕ) (i j : Slot k) :
    Live n (factorFee k p) (termRows n z k p i.val j.val) := by sorry

theorem term_run (hz : FixedPair v z) (hb : AtBits v 0 (code (asBook B))) (i j : Slot k)
    (h : Runs n (factorFee k p) (termRows n z k p i.val j.val) v) :
    Stores v (factorWord n k p) (SmallProbability.term p B i j) := by sorry

theorem addPort_fast (he : Fast e) : BinaryBank (fun q => addPort (e q)) := by sorry

theorem removePort_fast (he : Fast e) : BinaryBank (fun q => removePort (e q)) := by sorry

theorem matePort_fast (he : Fast e) (hi : Fast i₀) (hj : Fast j₀) :
    TableBits (fun q => matePort (e q) (i₀ q) (j₀ q)) := by sorry

theorem termRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hi : Fast i₀) (hj : Fast j₀) :
    TableRows (fun q => termRows (l q) (f q) (e q) (g q) (i₀ q) (j₀ q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Accumulate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    productBase k p (j+1) = productBase k p j+factorFee k p+truncateFee p := by sorry

theorem productPrev_next (k p j : ℕ) : productPrev k p (j+1) = productWord k p j := by sorry

theorem productPrev_before (k p j : ℕ) : Accepts (productBase k p j) (p+1) (productPrev k p j) := by sorry

theorem product_safe (p : ℕ) (i : Slot k) :
    Live (renderSpan k+2) (productFee k p*cap k) (productRows k p i.val) := by sorry

theorem product_run (hz : FixedPair v (renderSpan k)) (hb : AtBits v 0 (code (asBook B)))
    (i : Slot k) (h : Runs (renderSpan k+2) (productFee k p*cap k) (productRows k p i.val) v)
    (j : ℕ) (hj : j ≤ cap k) :
    Stores v (productPrev k p j) (directedValue p B i j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem score_before (k p : ℕ) : Accepts (renderSpan k+scoreWork k p) (p+1) (scoreWord k p) := by sorry

theorem score_safe (p : ℕ) (i : Slot k) :
    Live (renderSpan k) (scoreWork k p) (scoreRows k p i.val) := by sorry

theorem score_run (hb : AtBits v 0 (code (asBook B))) (i : Slot k)
    (h : Runs (renderSpan k) (scoreWork k p) (scoreRows k p i.val) v) :
    Stores v (scoreWord k p) (directedScore p B i) := by sorry

theorem score_work (k p : ℕ) : scoreWork k p < 16*scorePrice k p := by sorry

theorem score_length (k p : ℕ) : 12*scoreWork k p+(p+1) ≤ 192*scorePrice k p+(p+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => productFee (e q) (g q)) := by sorry

theorem productBase_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => productBase (e q) (g q) (i q)) := by sorry

theorem productWord_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => productWord (e q) (g q) (i q)) := by sorry

theorem productPrev_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => productPrev (e q) (g q) (i q)) := by sorry

theorem productLayer_fast (he : Fast e) (hg : Fast g) (hi : Fast i₀) (hj : Fast j₀) :
    TableRows (fun q => productLayer (e q) (g q) (i₀ q) (j₀ q)) := by sorry

theorem productRows_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableRows (fun q => productRows (e q) (g q) (i q)) := by sorry

theorem scoreWork_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => scoreWork (e q) (g q)) := by sorry

theorem scoreWord_fast (he : Fast e) (hg : Fast g) :
    TableBits (fun q => scoreWord (e q) (g q)) := by sorry

theorem scoreRows_fast (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableRows (fun q => scoreRows (e q) (g q) (i q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Packed Range
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Toggled (b+0) (fun _ : Fin 1 => r.toFin) s u := by sorry

theorem packed_toggle {s u : ℕ → Bool}
    (h : RowChanges b k (fun i _ => (y i).toFin : Fin k → SparseLookup.Arr w 1) s u) :
    Toggled b (fun i => (y i).toFin) s u := by sorry

theorem packed_range (ha : a+n ≤ b) (hb : b+k*w ≤ c)
    (h : ∀ i : Fin k, Transfer (U i.val) a (b+i.val*w) c t x (code (y i))) :
    Transfer (rowRange U k) a b c t x (code (Packed.mk y)) := by sorry

theorem row_length_lower (U : ℕ → Circuit N) (h : ∀ j, 0 < (U j).length) (r : ℕ) :
    r ≤ (rowRange U r).length := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem clippedSlot_val (i : Slot k) : clippedSlot k i.val = i := by sorry

def scoreSpan (k p : ℕ) := cap k*(p+1)
def scoreWidth (k p m w : ℕ) := renderSpan k+m+(scoreSpan k p+w)
def scoreDest (k p m j : ℕ) := renderSpan k+m+(clippedSlot k j).val*(p+1)

theorem score_room (h : 16*scorePrice k p ≤ w) (m j : ℕ) :
    Windows (scoreWidth k p m w) 0 (renderSpan k) (scoreDest k p m j) (p+1)
      (renderSpan k+m+scoreSpan k p) (scoreWork k p) := by sorry

def scoreCircuit (h : 16*scorePrice k p ≤ w) (m j : ℕ) :=
  windowEmit (score_room h m j) (score_safe p (clippedSlot k j)) (score_before k p)
def scoreGate (h : 16*scorePrice k p ≤ w) (m : ℕ) := rowRange (scoreCircuit h m) (cap k)

theorem scoreCircuit_fee (h : 16*scorePrice k p ≤ w) (m j : ℕ) :
    0 < (scoreCircuit h m j).length ∧ (scoreCircuit h m j).length ≤ 192*scorePrice k p+(p+1) := by sorry

theorem scoreGate_fee (h : 16*scorePrice k p ≤ w) (m : ℕ) :
    cap k ≤ (scoreGate h m).length ∧ (scoreGate h m).length ≤ cap k*(192*scorePrice k p+(p+1)) := by sorry

theorem scoreCircuit_run (h : 16*scorePrice k p ≤ w) (m : ℕ) (B : SmallCornersBits.Data k)
    (i : Slot k) :
    Transfer (scoreCircuit h m i.val) 0 (renderSpan k+m+i.val*(p+1))
      (renderSpan k+m+scoreSpan k p) (scoreWork k p)
      (code (asBook B)) (code (directedScore p B i)) := by sorry

theorem scoreGate_run (h : 16*scorePrice k p ≤ w) (m : ℕ) (B : SmallCornersBits.Data k) :
    Transfer (scoreGate h m) 0 (renderSpan k+m) (renderSpan k+m+scoreSpan k p) (scoreWork k p)
      (code (asBook B)) (code (Packed.mk (directedScore p B))) := by sorry

theorem scoreGate_load (h : 16*scorePrice k p ≤ w) (m : ℕ) :
    Loads (packedScores (k:=k) p) m w (scoreGate h m) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Score Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => (clippedSlot (L q) (J q)).val) := by sorry

theorem scoreSpan_fast (hl : Fast L) (hp : Fast P) : Fast (fun q => scoreSpan (L q) (P q)) := by sorry

theorem scoreWidth_fast (hl : Fast L) (hp : Fast P) (hm : Fast M) (hw : Fast W) :
    Fast (fun q => scoreWidth (L q) (P q) (M q) (W q)) := by sorry

theorem scoreDest_fast (hl : Fast L) (hp : Fast P) (hm : Fast M) (hj : Fast J) :
    Fast (fun q => scoreDest (L q) (P q) (M q) (J q)) := by sorry

theorem indexed_score_fast (hl : Fast L) (hp : Fast P) (hj : Fast J) :
    Fast (fun q : ℕ => scoreRows (L q.unpair.1) (P q.unpair.1)
      (clippedSlot (L q.unpair.1) (J q.unpair.1)).val q.unpair.2) := by sorry

theorem indexed_scoreBit (hl : Fast L) (hp : Fast P) :
    Fast (fun q : ℕ => scoreWord (L q.unpair.1) (P q.unpair.1)
      (min q.unpair.2 (P q.unpair.1 + 1 - 1))) := by sorry

theorem scoreCore_print {D C : ℕ → ℕ} (hl : Fast L) (hp : Fast P) (hw : Fast W) (hj : Fast J)
    (hd : Fast D) (hc : Fast C)
    (h : ∀ q, Windows (W q) 0 (renderSpan (L q)) (D q) (P q+1) (C q) (scoreWork (L q) (P q))) :
    Uniform parameters W (fun q => windowEmit (h q) (score_safe (P q) (clippedSlot (L q) (J q)))
      (score_before (L q) (P q))) := by sorry

theorem scoreCircuit_print (hl : Fast L) (hp : Fast P) (hm : Fast M) (hw : Fast W) (hj : Fast J)
    (h : ∀ q, 16*scorePrice (L q) (P q) ≤ W q) :
    Uniform parameters (fun q => scoreWidth (L q) (P q) (M q) (W q))
      (fun q => scoreCircuit (h q) (M q) (J q)) := by sorry

theorem scoreGate_print (hl : Fast L) (hp : Fast P) (hm : Fast M) (hw : Fast W)
    (h : ∀ q, 16*scorePrice (L q) (P q) ≤ W q) :
    Uniform parameters (fun q => scoreWidth (L q) (P q) (M q) (W q))
      (fun q => scoreGate (h q) (M q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem packed_space (k L : ℕ) : packedSpace k L = space k L := by sorry

theorem packed_label_space (k L : ℕ) : packedLabelSpace k L = labelSpace k L := by sorry

theorem packed_fits (k L : ℕ) : packedSpace k L ≤ labelBank k L := by sorry

theorem scores_fit (k L : ℕ) : 16*scorePrice k (precision L) ≤ scoreBank k L := by sorry

theorem book_fit (k L : ℕ) : SmallRows.diagramRoom k ≤ labelBank k L := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (packedBookColumn T).length ≤ SmallColumn.cost k L := by sorry

theorem packedLabelColumn_fee (hk : 0 < k) (hc : (packedBookColumn T).length ≤ SmallColumn.cost k L) :
    (packedLabelColumn hk T).length ≤ labelCost k L := by sorry

theorem packedLabel_fits (hn : SmallGrowth.room k L ≤ N) : packedLabelWidth k L ≤ N := by sorry

def packedAddress (hk : 0 < k) (hn : SmallGrowth.room k L ≤ N) (T : PackedDriver k L) :=
  widen (packedLabel_fits hn) (packedLabelColumn hk T)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Columns TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => driverWidth (K q) (P q)) := by sorry

theorem packedSpace_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun q => packedSpace (K q) (P q)) := by sorry

theorem packedLabelWidth_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun q => packedLabelWidth (K q) (P q)) := by sorry

theorem packedBookColumn_print (hk : Fast K) (hp : Fast P)
    (ht : Uniform parameters (fun q => driverWidth (K q) (P q)) T) :
    Uniform parameters (fun q => packedBookWidth (K q) (P q)) (fun q => packedBookColumn (T q)) := by sorry

theorem packedLabelColumn_print (hk : Fast K) (hp : Fast P) (h : ∀ q, 0 < K q)
    (ht : Uniform parameters (fun q => driverWidth (K q) (P q)) T) :
    Uniform parameters (fun q => packedLabelWidth (K q) (P q))
      (fun q => packedLabelColumn (h q) (T q)) := by sorry

theorem packedAddress_print (hk : Fast K) (hp : Fast P) (hw : Fast W) (h : ∀ q, 0 < K q)
    (hn : ∀ q, SmallGrowth.room (K q) (P q) ≤ W q)
    (ht : Uniform parameters (fun q => driverWidth (K q) (P q)) T) :
    Uniform parameters W (fun q => packedAddress (h q) (hn q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (tableOf L s).data = directedScore (precision L) (book s) := by sorry

theorem tableOf_estimate (s : Shape k) :
    SmallPrepare.Estimate (L:=L) (tableOf L s).data (prob s) := by sorry

theorem packedBookColumn_run (h : PackedDrives k L T) :
    (packedBookColumn T).length ≤ SmallColumn.cost k L ∧
      ∃ f : Shape k → Addr (cap k) → ℂ,
        Column (fun s => asBook (book s)) f (packedSpace k L) (packedBookColumn T) ∧ ShapeError k L f := by sorry

theorem packedLabelColumn_run (hk : 0 < k) (h : PackedDrives k L T) :
    (packedLabelColumn hk T).length ≤ labelCost k L ∧
      ∃ f : FourierLabel k → Addr (cap k) → ℂ,
        Column label f (packedLabelSpace k L) (packedLabelColumn hk T) ∧
          ∀ x, ∑ z, ‖f x z - ideal x z‖^2 ≤ (SmallGrowth.loss k L)^2 := by sorry

theorem packed_pass {a : ℕ} (hn : inputCount k+a ≤ N)
    (hi : labelBits k ≤ N) (hm : inputCount k ≤ N)
    {D : Circuit (inputCount k+a)}
    (hd : D.length ≤ labelCost k L ∧
      ∃ f : FourierLabel k → Addr (cap k) → ℂ,
        Column label f a D ∧ ∀ x, ∑ z, ‖f x z - ideal x z‖^2 ≤ (SmallGrowth.loss k L)^2) :
    InitialPass k L hi hm (widen hn D) := by sorry

theorem packedAddress_pass (hk : 0 < k) (hn : SmallGrowth.room k L ≤ N) (h : PackedDrives k L T) :
    InitialPass k L (SmallGrowth.fits hn).1 (SmallGrowth.fits hn).2.1 (packedAddress hk hn T) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Unary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (fun q => W (f q)) (fun q => C (f q)) := by sorry

def unaryIndex (f : ℕ → ℕ) (q : ℕ) := Nat.pair q (2^f q)
def unaryValue (z : ℕ) := bits z.unpair.2 - 1
theorem unaryValue_small : Small unaryValue := by sorry

theorem unaryIndex_left (f : ℕ → ℕ) (q : ℕ) : (unaryIndex f q).unpair.1 = q := by sorry

theorem unaryIndex_right (f : ℕ → ℕ) (q : ℕ) : unaryValue (unaryIndex f q) = f q := by sorry

theorem unaryIndex_print (hf : Fast f) (h : ∀ q, f q ≤ (C q).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (unaryIndex f q.1)) := by sorry

theorem uniform_unary {w : ℕ → ℕ → ℕ} {B : ∀ q p, Circuit (w q p)}
    (hf : Fast f) (h : ∀ q, f q ≤ (B q (f q)).length)
    (hu : Uniform parameters (fun z => w z.unpair.1 (unaryValue z))
      (fun z => B z.unpair.1 (unaryValue z))) :
    Uniform parameters (fun q => w q (f q)) (fun q => B q (f q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coefficients
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun a => (BitVec.ofInt (e a) (x a)).toNat) := by sorry

theorem coefficientAt_fast (he : Small e) (hg : Small g) (hp : Small p₀) (hq : Small q₀)
    (hP : Coeffs P) (hi : Small i) :
    Fast (fun a => (coefficientAt (e a) (g a) (p₀ a) (q₀ a) (P a) (i a)).toNat) := by sorry

def arcDegree (p : ℕ) := arcLength (p+1) 4*2+2
def arcShape (p : ℕ) := rescale p (arcPoly (p+1) 4)
def arcConstant (w p j : ℕ) :=
  (coefficientAt w (arcDegree p) (p+1) 1 (arcShape p) (arcDegree p-1-j)).toNat

theorem arcDegree_small (hp : Small p₀) : Small (fun a => arcDegree (p₀ a)) := by sorry

theorem arcShape_exact (hp : Small p₀) : Coeffs (fun a => arcShape (p₀ a)) := by sorry

theorem arcConstant_fast (he : Small e) (hp : Small p₀) :
    TableBits (fun a => arcConstant (e a) (p₀ a)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Horner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    suffixValue F x d 0 = 0 := by sorry

theorem suffix_next (F : ℕ → BitVec w) (x : BitVec w) {j : ℕ} (hj : j < d) :
    suffixValue F x d (j+1) = suffixValue F x d j * x + F (d-1-j) := by sorry

theorem suffix_value (w d p q : ℕ) (P : Polynomial ℝ) (x : BitVec w) :
    suffixValue (coefficientAt w d p q P) (x.signExtend (2*precision w d p q+4)) d d =
      evaluate w d p q P x := by sorry

theorem fixed_stores (hz : FixedPair v z) (x : BitVec w) : Stores v (fixedWord z x.toNat) x := by sorry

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
    hornerPrev n z w (j+1) = hornerWord n w j := by sorry

theorem horner_before (hz : z < n) (w d : ℕ) :
    Accepts (n+hornerFee w d) w (hornerPrev n z w d) := by sorry

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Keep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem keepRad_fit (w c : ℕ) : |keepRad w c| < 2^(w+2-1) := by sorry

theorem keepRad_iff (c : ℕ) (x : BitVec w) :
    Within c x.toInt ↔ ¬ x.toInt < -keepRad w c ∧ x.toInt < keepRad w c := by sorry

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
    Accepts (n+keepCount w c p) (2*prec w c p+4) (keepWord n w c p) := by sorry

theorem keep_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X)
    (hh : Accepts n (2*prec w c p+4) H) :
    Live n (keepCount w c p) (keepRows n z w c p X H) := by sorry

theorem keep_select {d : ℕ} (c : ℕ) (x : BitVec w) (a : BitVec d) :
    (if decide (Within c x.toInt) then a else 0) =
      (if decide (x.toInt < -keepRad w c) then 0
        else if decide (x.toInt < keepRad w c) then a else 0) := by sorry

theorem keep_run (hw : 0 < w) (hz : FixedPair u z) (hx : Stores u X x)
    (hh : Stores u H (evaluate w (entries c) p 2 (scaled c b p) x))
    (h : Runs n (keepCount w c p) (keepRows n z w c p X H) u) :
    Stores u (keepWord n w c p) (kept c b p x) := by sorry

variable {l f e g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

theorem keepRad_fast (he : Small e) (hg : Small g) :
    Fast (fun q => keepRad (e q) (g q)) := by sorry

theorem keepSpan_fast (he : Small e) (hg : Small g) (hi : Small i) :
    Fast (fun q => 4*(2*prec (e q) (g q) (i q)+4)) := by sorry

theorem keepCount_fast (he : Small e) (hg : Small g) (hi : Small i) :
    Fast (fun q => keepCount (e q) (g q) (i q)) := by sorry

theorem keepWord_fast (hl : Fast l) (he : Small e) (hg : Small g) (hi : Small i) :
    TableBits (fun q => keepWord (l q) (e q) (g q) (i q)) := by sorry

theorem keepRows_fast (hl : Fast l) (hf : Fast f) (he : Small e) (hg : Small g)
    (hi : Small i) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => keepRows (l q) (f q) (e q) (g q) (i q) (S q) (T q)) := by sorry

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Horner TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (hornerFee w d) (hornerRows n z w X A) := by sorry

theorem horner_run (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (hornerFee w d) (hornerRows n z w X A) v)
    (ha : ∀ i < d, A i = (F (d-1-i)).toNat) (j : ℕ) (hj : j ≤ d) :
    Stores v (hornerPrev n z w j) (suffixValue F x d j) := by sorry

theorem hornerStep_fast (he : Fast e) : Fast (fun q => hornerStep (e q)) := by sorry

theorem hornerFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => hornerFee (e q) (g q)) := by sorry

theorem hornerBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => hornerBase (l q) (e q) (i q)) := by sorry

theorem hornerWord_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => hornerWord (l q) (e q) (i q)) := by sorry

theorem hornerPrev_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => hornerPrev (l q) (f q) (e q) (i q)) := by sorry

theorem hornerRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => hornerRows (l q) (f q) (e q) (S q) (T q)) := by sorry

theorem horner_step (w : ℕ) : hornerStep w ≤ IntegerGates.wordCost w := by sorry

theorem horner_bound (w d p q : ℕ) :
    hornerFee (2*precision w d p q+4) d ≤ gates w d p q := by sorry

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Horner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (n+evalCount w c p) (2*prec w c p+4) (evalWord n z w c p) := by sorry

theorem eval_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (c b p : ℕ) :
    Live n (evalCount w c p) (evalRows n z w c b p X) := by sorry

theorem eval_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (evalCount w c p) (evalRows n z w c b p X) v) :
    Stores v (evalWord n z w c p) (evaluate w (entries c) p 2 (scaled c b p) x) := by sorry

theorem eval_bound (w c p : ℕ) :
    evalCount w c p ≤ gates w (entries c) p 2 := by sorry

end

section
variable {n z w c b p : ℕ → ℕ} {X : ℕ → ℕ → ℕ}

theorem evalConstant_fast (hw : Small w) (hc : Small c) (hb : Small b) (hp : Small p) :
    TableBits (fun q => evalConstant (w q) (c q) (b q) (p q)) := by sorry

theorem evalWidth_small (hw : Small w) (hc : Small c) (hp : Small p) :
    Small (fun q => 2*prec (w q) (c q) (p q)+4) := by sorry

theorem evalCount_fast (hw : Small w) (hc : Small c) (hp : Small p) :
    Fast (fun q => evalCount (w q) (c q) (p q)) := by sorry

theorem evalWord_fast (hn : Fast n) (hz : Fast z) (hw : Small w) (hc : Small c) (hp : Small p) :
    TableBits (fun q => evalWord (n q) (z q) (w q) (c q) (p q)) := by sorry

theorem evalRows_fast (hn : Fast n) (hz : Fast z) (hw : Small w) (hc : Small c) (hb : Small b)
    (hp : Small p) (hx : TableBits X) :
    TableRows (fun q => evalRows (n q) (z q) (w q) (c q) (b q) (p q) (X q)) := by sorry

end
end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Arc
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Stores v (beyond (b-r) X) (shorten b r x) := by sorry

def arcScale (w p : ℕ) := precision w (arcDegree p) (p+1) 1
def arcWidth (w p : ℕ) := 2*arcScale w p+4
def arcEval (p : ℕ) (x : BitVec w) : W (p+1+1) :=
  shorten (arcScale w p) (p+1+1) (evaluate w (arcDegree p) (p+1) 1 (arcShape p) x)

theorem arcScale_le (w p : ℕ) : p+1+1 ≤ arcScale w p := by sorry

theorem arcEval_error (p : ℕ) (x : BitVec w) (h : |ElementaryFunctions.input p x| ≤ (↑(4:ℕ):ℝ)) :
    |val (arcEval p x)-Real.arctan (ElementaryFunctions.input p x)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

def arcFee (w p : ℕ) := hornerFee (arcWidth w p) (arcDegree p)
def arcWord (n z w p : ℕ) :=
  beyond (arcScale w p-(p+1+1)) (hornerPrev n z (arcWidth w p) (arcDegree p))
def arcRows (n z w p : ℕ) (X : ℕ → ℕ) :=
  hornerRows n z (arcWidth w p) (signHigh w X) (arcConstant w p)

theorem arc_before (hz : z < n) (w p : ℕ) :
    Accepts (n+arcFee w p) (2*(p+1+1)+4) (arcWord n z w p) := by sorry

theorem arc_safe (hw : 0 < w) (hz : z+2 ≤ n) (hx : Accepts n w X) (p : ℕ) :
    Live n (arcFee w p) (arcRows n z w p X) := by sorry

theorem arc_run (hw : 0 < w) (hz : FixedPair v z) (hx : Stores v X x)
    (h : Runs n (arcFee w p) (arcRows n z w p X) v) :
    Stores v (arcWord n z w p) (arcEval p x) := by sorry

theorem arc_bound (w p : ℕ) : arcFee w p ≤ boundedCost w p (p+1) 4 (arcDegree p) 1 := by sorry

end FourierSchur.SmallUniform

end
end
