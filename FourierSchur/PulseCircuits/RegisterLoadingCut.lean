import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.CircuitAssembly.PhysicalIdle
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.PulseCircuits.RetainedRegistersPath
import FourierSchur.Interactions.SharedLayers
import FourierSchur.PulseCircuits.CircuitPrinterAssemble
import FourierSchur.PulseCircuits.RegisterBusProgram
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.Interactions.WindowMarks
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.CircuitPrimitives.ElementarySeries

-- Register Loading Cut
section

/-! An enabled cut slot may read the low bits of each shifted letter
directly. Mismatched intervals are masked before the bits are used, so
there is no implicit narrowing oracle on an inactive lane. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RegisterLoading
open Model NandCompiler OriginalAlphabet InteractionLayerRoute
open BitCircuit (code)
open QueryKey (key Static Layer)
open QueryCutLevel (Level)
open QueryCapacity (buckets)
open QueryCapacityPack (entry)
open QueryScan (len)
open QuerySegmentsStatic (Regular item)
open InteractionLayerEvolve (fiber lane signAt cutBits assigned)
open InteractionLayerNext.Slot (code₀ payload payload_at)
variable {S : Type} [Fintype S] [DecidableEq S] {M K j d m p b N : ℕ}
    {e : Fin (2*M) ≃ S} {rs : Layer S d} {x : S → Fin d} {o : S → Bool}
    {z : Keys (2*M) d}

def lowLetters (j : ℕ) (r : Patch K b) :=
  (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm
    (fun i k => (InteractionLayerRoute.field r i).2.val.testBit k.val)

theorem low_eq (hj : 0 < j) (r : Patch K b)
    (h : ∀ i, (InteractionLayerRoute.field r i).2.val < j) :
    lowLetters j r = letters (located hj r) := by
  apply congrArg (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm
  funext i k
  rw [LabelRankBits.code_fin,located,digit_eq hj _ ⟨_,h i⟩ rfl]

theorem low_output (hj : 0 < j) (t : ClockPair p) (r : Patch K b)
    (h : enable r.1 = true → ∀ i, (InteractionLayerRoute.field r i).2.val < j) :
    out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
      (code t.1) (code t.2) (maskInput r) (lowLetters j r) = code₀ (build hj t r) := by
  rw [← cut_word hj t r]
  cases he : enable r.1 with
  | true => rw [low_eq hj _ (h he)]
  | false =>
    unfold enable at he
    simp only [out,he,Bool.false_and]

theorem live_digit (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hk : K ∈ buckets M)
    (q : Fin N) (hq : q.val < 4*M/K) (hj : 0 < j) (hd : j ≤ d) :
    let r := scanned K N j (signAt o rs ∘ e) z (x ∘ e) q
    enable r.1 = true → ∀ u, (InteractionLayerRoute.field r u).2.val < j := by
  intro r he u
  by_cases h : ∃ a, assigned e rs m z ⟨K,j,q.val⟩ a
  · obtain ⟨a,hc,i,hi,ha⟩ := h
    unfold r
    rw [scanned_hit hl hs hx hz hr hk q hq hd hi ha hc,fromSite_field]
    by_cases hu : u ∈ InteractionLayerEvolve.active z i K
    · rw [entry,dif_pos (Finset.mem_filter.mp hu).2]
      let l : ↥(InteractionLayerEvolve.active z i K) := ⟨u,hu⟩
      change (shifts z (x ∘ e) (InteractionLayerEvolve.address z i l)).val < j
      rw [shift_value hl hs hx,(InteractionLayerEvolve.address_spec z i l).1,
        ← InteractionLayerEvolve.slot_digit (g:=⟨K,j,q.val⟩) hl hs hx ha hj hc l]
      exact Fin.isLt _
    · have hn : ¬ (lane K u).2.val < QueryScan.freq z i (lane K u).1 :=
        fun v => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)
      rw [entry,dif_neg hn]
      exact hj
  · have hh : enable r.1 = false := scanned_empty hl hs hx hz hk q hq hd h _
    exact absurd (he.symm.trans hh) (by decide)

theorem cut_low (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) (hk : K ∈ buckets M)
    (q : Fin N) (hq : q.val < 4*M/K) (hj : 0 < j) (hd : j ≤ d) (s : Bool → ℝ) :
    let r := scanned K N j (signAt o rs ∘ e) z (x ∘ e) q
    out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
      (code (times p s).1) (code (times p s).2) (maskInput r) (lowLetters j r) =
        payload (cutBits p s e o rs m z x) ⟨K,j,q.val⟩ := by
  intro r
  rw [payload_at _ _ _ (selected_eq hl hs hx hz hr hk q hq hj hd p s).symm]
  exact low_output hj (times p s) r (live_digit hl hs hx hz hr hk q hq hj hd)

end FourierSchur.RegisterLoading

end
end

-- Register Loading Unslot
section

/-! Inverse addresses of the actual contiguous slot payload, without
decoding a legacy permutation or assuming a power-of-two alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model NandCompiler OriginalAlphabet
open InteractionLayerRoute (Loaded Keys)
open InteractionLayerNext.Slot (code₀ payload payload_at)
open InteractionLayerUnpack (stripe extract slot_code)
open InteractionLayerEvolve (lane cutBits)
open PrefixCoordinates (Sites)
open QueryKey (Layer)
open BitCircuit (code)
variable {n p M K N j d m : ℕ} {B : DataBank} {v : ℕ → Bool}

def stripeLane (K : ℕ) (c : Bool) (q : ℕ) := if c then K+q else q
def stripePort (p K j : ℕ) (B : DataBank) (c : Bool) (i l : ℕ) :=
  B (i/K) (2*p+4+(1+(K+K)*1)+(l+Nat.clog 2 j*stripeLane K c (i%K)))

theorem stripe_index (c : Bool) (q : Fin K) :
    stripeLane K c q.val = ((lane K).symm (c,q)).val := by cases c <;> rfl

theorem stripe_safe (h : Available n N (InteractionLayerNext.Slot.width p K j) B) (c : Bool) :
    Available n (N*K) (Nat.clog 2 j) (stripePort p K j B c) := by
  intro i hi l hl
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro he; simp [he] at hi)
  let q : Fin K := ⟨i%K,Nat.mod_lt _ hk⟩
  let u := (lane K).symm (c,q)
  have ht := (finProdFinEquiv (u,(⟨l,hl⟩ : Fin (Nat.clog 2 j)))).isLt
  change l + Nat.clog 2 j*u.val < (K+K)*Nat.clog 2 j at ht
  unfold stripePort
  rw [show stripeLane K c (i%K) = u.val from stripe_index c q]
  exact h _ ((Nat.div_lt_iff_lt_mul hk).mpr hi) _ (Nat.add_lt_add_left ht _)

theorem stripe_cell {a : ℕ} {X : ℕ → ℕ} {x : Loaded p K j}
    (h : Reads v X (code₀ x)) (u : Fin (K+K)) (ha : a < Nat.clog 2 j) :
    v (X (2*p+4+(1+(K+K)*1)+(a+Nat.clog 2 j*u.val))) =
      (x.2 u).val.testBit a := by
  let l : Fin (Nat.clog 2 j) := ⟨a,ha⟩
  let Y := fun i => code (x.2 i)
  let R := GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))
  have he : R.symm Y (finProdFinEquiv (u,l)) = Y u l :=
    congrFun (congrFun (R.apply_symm_apply Y) u) l
  unfold code₀ at h
  exact ((split_reads h).2 (finProdFinEquiv (u,l))).trans
    (he.trans (LabelRankBits.code_fin _ l))

theorem stripe_reads (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d) (m : ℕ)
    (q : Keys (2*M) d) (x : Sites M → Fin d) (s : Bool → ℝ) (hj : 0 < j)
    (h : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩)) (c : Bool) :
    Carries v (stripePort p K j B c) (stripe p M K hj c (cutBits p s e Prod.fst rs m q x)) := by
  intro i l hl
  let a := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm i
  let g : InteractionLayerRoute.Slot := ⟨K,j,a.1.val⟩
  let u := (lane K).symm (c,a.2)
  let y := extract p K hj (cutBits p s e Prod.fst rs m q x g)
  have ht : Reads v (B a.1.val) (code₀ y) := by
    rw [← payload_at (cutBits p s e Prod.fst rs m q x) g y (slot_code g hj p s e rs m q x).symm]
    exact h a.1
  unfold stripePort
  rw [show stripeLane K c (i.val%K) = u.val from stripe_index c a.2]
  exact stripe_cell ht u hl

section
variable {p K j : ℕ → ℕ} {B : ℕ → DataBank} {c : ℕ → Bool}

theorem stripePort_fast (hp : Fast p) (hk : Fast K) (hj : Fast j)
    (hb : BinaryBank B) (hc : Fast c) :
    BinaryBank (fun q => stripePort (p q) (K q) (j q) (B q) (c q)) := by
  intro i hi l hl
  have hw := TMDiv.nat_mod.comp (hi.pair hk)
  have hu := hc.branch (nplus hk hw) hw
  exact hb (TMDiv.nat_div.comp (hi.pair hk)) (nplus
    (nplus (nplus (nprod (fast_const 2) hp) (fast_const 4))
      (nplus (fast_const 1) (nprod (nplus hk hk) (fast_const 1))))
    (nplus hl (nprod (clog_fast.comp hj) hu)))

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Site Bank
section

/-! Dynamic panel instructions and letters to all scan keys. The extra
two steps per lane compute live AND wide on physical wires. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow BitCircuit
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)
open InteractionLayerRoute (panel Instruction)
open A2TM

def stride (m d k : ℕ) := windowCount d k + fee m d
def keyFee (m d k : ℕ) := 2+stride m d k*m
def atSite (n m d k i : ℕ) := n+2+stride m d k*i
def inputRows (n z m d k i : ℕ) (P X : ℕ → ℕ) :=
  concatAt (windowCount d k) (windowRows n z d (letter z d X))
    (rows (n+windowCount d k) z m d i P (lowerWord n z d k) (upperWord n z d k))
def keysRows (n m d k : ℕ) (P X : DataBank) :=
  concatAt 2 firstPair (tile (stride m d k) (fun i =>
    inputRows (atSite n m d k i) n m d k i (P i) (X i)))
def keysBank (n m d k : ℕ) (P : DataBank) (i : ℕ) :=
  cell (atSite n m d k i+windowCount d k) m d (P i)
def signs (m : ℕ) (P : DataBank) (i : ℕ) := P i (head m+2)

variable {n m d k : ℕ} {P X : DataBank} {v : ℕ → Bool}
theorem signs_safe (hp : Available n m (head m+3) P) :
    Accepts n m (signs m P) := fun i hi => hp i hi _ (by omega)

theorem keys_safe (hp : Available n m (head m+3) P)
    (hx : Available n m (Nat.clog 2 d) X) (k : ℕ) :
    Live n (keyFee m d k) (keysRows n m d k P X) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  have hz : n+2 ≤ atSite n m d k i := Nat.le_add_right _ _
  exact concat_safe (window_safe hz (d:=d) (zeroHigh_safe (by omega) ((hx i hi).weaken (by omega)) _) k)
    (safe (hz.trans (Nat.le_add_right _ _)) ((hp i hi).weaken (by omega)) (lower_before hz d k)
      (upper_before hz d k) i)

theorem keys_before (hp : Available n m (head m+3) P) (d k : ℕ) :
    Available (n+keyFee m d k) m (keyBits m d+1) (keysBank n m d k P) := by
  intro i hi
  have h : n+2 ≤ atSite n m d k i := Nat.le_add_right _ _
  have he := Nat.mul_le_mul_left (stride m d k) hi
  rw [Nat.mul_succ] at he
  have hh := before (n:=atSite n m d k i+windowCount d k) ((hp i hi).weaken (by omega)) d
  rw [Nat.add_assoc,← stride] at hh
  exact hh.weaken (by unfold atSite keyFee; omega)

theorem signs_run {a : Fin m → Instruction m} (hp : ∀ i, Reads v (P i.val) (code (a i))) :
    ∀ i : Fin m, v (signs m P i.val) = (a i).2.2.2 :=
  fun i => (hp i).parts.2.parts.2.parts.2 0

theorem keys_run {S : Type} [Fintype S] [DecidableEq S] (e : Fin m ≃ S)
    (o : S → Bool) (rs : QueryKey.Layer S d) (x : Fin m → Fin d)
    (hp : ∀ i : Fin m, Reads v (P i.val) (code (panel e o rs i)))
    (hx : ∀ i : Fin m, Reads v (X i.val) (code (x i)))
    (hr : Runs n (keyFee m d k) (keysRows n m d k P X) v) (i : Fin m) :
    Reads v (keysBank n m d k P i.val) (code (QueryKey.encode e rs k x i)) := by
  obtain ⟨hz,ht⟩ := concat_run hr
  have h := firstPair_run hz
  obtain ⟨hw,hc⟩ := concat_run (tile_run ht i.val i.isLt)
  have hy := letter_stores (j:=x i) h ((reads_word (fin_numbered (x i))).mp (hx i))
  obtain ⟨hl,hh⟩ := window_run (j:=x i) h hy hw
  exact read h (hp i) hl hh (QueryKey.registers k (x i)).1 i hc

theorem budget (m d k : ℕ) : keyFee m d k + markCount m (keyBits m d) =
    marksCount m d k + 2*m := by
  unfold markCount marksCount routeCount keyFee stride encodeCount entryCount fee choiceCount
  ring

theorem keys_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    keyFee m d k + markCount m (keyBits m d) ≤ m*(10000*QueryKey.size m d^3+2) := by
  rw [budget,Nat.mul_add,Nat.mul_comm m 2]
  exact Nat.add_le_add_right (marks_bound hm hk) _

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Adapter
section

/-! Lift the exact pair/compact conversion to a coherent retained-time
register. Only the actual positions of the payload wires change. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control SchurControl InteractionLayerNext
open InteractionLayerNext.Order (gather gather_left gather_right compactLoad load gather_amplitudes)
open EffectiveLibraryBits
open SmallUniform (carry_uniform nplus)
open ShuffleLift (slot slot_run)
open GridFlagAux (turn)
open InteractionLayerLength (Amps)
open scoped Classical
variable {X J : Type} [Fintype J] {a M d w N m n : ℕ}

def front (a : ℕ) (v : Σ n, Circuit n) : Σ n, Circuit n := ⟨a+v.1,carry a v.2⟩

theorem front_print {U : ℕ → Σ n, Circuit n} {a : ℕ → ℕ}
    (hp : Printed U) (ha : Fast a) : Printed (fun q => front (a q) (U q)) := by
  have h := carry_uniform hp.2.1 ha
  exact ⟨nplus ha hp.1,h,TMAdjoint.uniform_dagger h⟩

theorem front_exact (τ : J → Bits a) (x : X → J → Space n) (y : X → J → Space m)
    {c : Circuit N} (hn : n ≤ N) (hm : m ≤ N)
    (hx : ∀ i j, run c (ReachPad hn (x i j)) = ReachPad hm (y i j)) :
    PortAction (carry a c) (fun i => store τ (x i)) (fun i => store τ (y i)) 0 := by
  apply PortAction.of_exact (Nat.add_le_add_left hn a) (Nat.add_le_add_left hm a)
  intro i
  simp only [store,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (congrArg (run (carry a c)) (Reach.pad_front hn (τ j) (x i j))).trans ?_
  refine (slot_run (turn (flat a N)) (τ j) c _).trans ?_
  exact (congrArg (slot (turn (flat a N)) (τ j)) (hx i j)).trans
    (Reach.pad_front hm (τ j) (y i j)).symm

def pairPort (τ : J → Bits a) (hd : 1 ≤ d) (z : X → J → Amps M d) (i : X) :=
  store τ (fun j => load hd (z i j))

def compactPort (τ : J → Bits a) (hd : 1 ≤ d) (z : X → J → Amps M d) (i : X) :=
  store τ (fun j => compactLoad hd (z i j))

theorem load_amplitudes (τ : J → Bits a) (hd : 1 ≤ d) (z : X → J → Amps M d) :
    PortAction (front a (gather M d)).2 (pairPort τ hd z) (compactPort τ hd z) 0 :=
  front_exact (c:=(gather M d).2) τ (fun i j => load hd (z i j))
    (fun i j => compactLoad hd (z i j)) (gather_left M d) (gather_right M d)
    (fun i j => gather_amplitudes hd (z i j) (gather_left M d) (gather_right M d))

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Point
section

/-! The cumulative action of the phase script on arbitrary normalized
input coefficients, including the vacuum component. Both the entrance
and the exit are the circuits printed by the order Order.adapter. -/
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open InteractionLayerLength (UnitInput Amps applied encoded extend)

open scoped Classical

variable {N M d w D a b s : ℕ} {U : Family} {h : ℝ}

theorem compact_dist (hd : 1 ≤ d) (x y : Amps M d) :
    ‖Order.compactLoad hd x - Order.compactLoad hd y‖ =
      ‖InteractionLayerLength.load hd x - InteractionLayerLength.load hd y‖ := by
  have hu := Order.gather_left M d
  have hv := Order.gather_right M d
  rw [← (ReachPad hv).norm_map,map_sub,← Order.gather_amplitudes hd x hu hv,
    ← Order.gather_amplitudes hd y hu hv,← map_sub,LinearIsometryEquiv.norm_map,← map_sub,
    LinearIsometry.norm_map,← Order.load_eq,← Order.load_eq,← map_sub,
    LinearIsometryEquiv.norm_map]

section
variable [Nonempty (Fin d)]

def point (N : ℕ) (hd : 1 ≤ d) (h : ℝ) (x : UnitInput M d w) (r : ℕ) :=
  Order.compactLoad hd (applied ((phaseList N h).take r) (InteractionLayerLength.extend x.val))

theorem point_zero (N : ℕ) (hd : 1 ≤ d) (h : ℝ) (x : UnitInput M d w) :
    point N hd h x 0 = ∑ q, x.val q • Order.compactColumn hd 1 q := by
  rw [point,List.take_zero,Order.compact_sum]
  congr 1
  funext k
  rw [applied]
  split
  · rfl
  · rw [PhaseLogCalls.run,Matrix.one_mulVec]

theorem point_last (hn : 1 ≤ N) (hd : 2 ≤ d) (hm : (M:ℝ) ≤ Real.exp N)
    (hd' : (d:ℝ) ≤ Real.exp N) (hh : h ∈ Set.Icc (-1:ℝ) 0) (x : UnitInput M d w) :
    ‖point N (by omega) h x (visitCount N) -
      ∑ q, x.val q • Order.compactColumn (by omega) (Real.exp (-Real.pi*h)) q‖ ≤
      Real.exp (-5*N) := by
  have he : (phaseList N h).length = visitCount N := phaseList_count _ _
  rw [point,List.take_of_length_le he.le,phaseList_retained,Order.compact_sum,compact_dist]
  have hs := phaseList_error hn hd hm hd' hh x
  rw [InteractionLayerLength.basis,InteractionLayerLength.column_sum] at hs
  exact hs

def Visits (U : Family) (N M d w D a b s : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  let h := -((a:ℝ)/b)
  ∀ x : UnitInput M d w, ∀ r < visitCount N,
    step (issue (body U s) q r) (point N hd h x r) (point N hd h x (r+1))
      (Real.exp (-5*N))

omit [Nonempty (Fin d)] in
theorem visit_tolerance (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) :
    (visitCount N:ℝ)*Real.exp (-5*N) + Real.exp (-5*N) ≤ Real.exp (-(N:ℝ)) := by
  have hu := QueryPulse.call_tolerance (visitCount_bound hp) 2
  have hv := QueryPulse.three_errors hn 1
  norm_num at hu hv
  have he : Real.exp (-5*N) ≤ Real.exp (-2*N) := Real.exp_le_exp.mpr (by linarith)
  simp only [neg_mul] at he ⊢
  linarith [Real.exp_pos (-(2*N))]

omit [Nonempty (Fin d)] in
theorem stream_normalized {X : Type} [Fintype X] {n v r : ℕ} {f : Family}
    {x y : X → Space n} {ε δ η : ℝ}
    (hw : n ≤ v+1)
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (p : RectShift.UnitVec X → ℕ → Space n)
    (hs : ∀ a, p a 0 = ∑ i, a.val i • x i)
    (he : ∀ a, ‖p a r - ∑ i, a.val i • y i‖ ≤ δ)
    (hf : ∀ i, (f i).1 ≤ v+1)
    (hc : ∀ a, ∀ i < r, step (f i) (p a i) (p a (i+1)) ε)
    (hb : r*ε + δ ≤ η) :
    PortAction (stream v r f).2 x y η := by
  refine PortAction.normalized hw hw hx hy ?_
  intro a
  have hm := stream_step (f:=f) (r:=r) (ε:=ε) (p a) hw
    (fun i hi => ⟨hf i,hc a i hi⟩)
  rw [hs] at hm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad hw (p a r)) _).trans
    (le_trans (add_le_add hm ?_) hb)
  erw [← map_sub,LinearIsometry.norm_map]
  exact he a

theorem core_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hv : Visits U N M d w D a b s (by omega)) :
    PortAction (core U s (request N M d w D a b)).2
      (Order.compactColumn (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.compactColumn (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by
  let hd₁ : 1 ≤ d := by omega
  let q := request N M d w D a b
  let f := issue (body U s) q
  let P := fun v : Σ n, Circuit n => PortAction v.2
    (Order.compactColumn (M:=M) (w:=w) hd₁ 1)
    (Order.compactColumn hd₁ (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ)))
  change P (core U s q)
  have ht : core U s q = stream (M*N^s) (visitCount N) f := by
    simp only [core,f,q,reqN_request,reqM_request]
  rw [ht]
  refine stream_normalized (v:=M*N^s) (r:=visitCount N) (f:=f) (ε:=Real.exp (-5*N))
    (δ:=Real.exp (-5*N)) hw (Order.compact_norm hd zero_lt_one)
    (Order.compact_norm hd (Real.exp_pos _))
    (point N (by omega) (-((a:ℝ)/b)) (w:=w) (M:=M)) (point_zero _ _ _)
    (point_last (by omega) hd hm hd' hh) ?_ hv (visit_tolerance hn hp)
  intro r
  simp only [f,q,issued_width,reqM_request,reqN_request,le_refl]

theorem mounted_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hv : Visits U N M d w D a b s (by omega)) :
    PortAction (mounted Order.adapter U s (request N M d w D a b)).2
      (Order.column (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.column (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by
  let hd₁ : 1 ≤ d := by omega
  let t := Real.exp (-Real.pi*(-((a:ℝ)/b)))
  have h₁ := (Order.adapter_columns N M w D a b hd₁ 1).1
  have h₂ := (Order.adapter_columns N M w D a b hd₁ t).2
  have he := core_action hn hp hd hm hd' hh hw hv
  simpa only [zero_add,add_zero] using! chain_action (chain_action h₁ he) h₂

end
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Planes Raw
section

/-! A compact raw column, with its vacuum amplitude and all positive
lengths evaluated at the same retained address. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed)
open PhaseLogCalls (Query)
open SchurControl (store)
open scoped Classical
variable {M d w a : ℕ} {X J : Type} [Fintype J]

def original (q : Raw J M d) (f : J → ℝ) (j : J) : FullFamily M d X :=
  fun k _ => QuerySegmentsTargets.data f (q.2 k) j

def register (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d) (f : J → ℝ) :=
  store τ (fun j => packed hd (fun _ : Unit => q.1 j) (original q f j) ())

def play [Nonempty (Fin d)] (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d)
    (l : J → List Query) :=
  store τ (fun j => packed hd (fun _ : Unit => q.1 j)
    (InteractionLayerLedger.output (l j) (original q (fun _ => 0) j)) ())

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Motion
section

/-! A clocked sector and the actual compact input have the same norm.
This conversion keeps the zero-length sector when its amplitude is
nonzero and does not require orthogonality of an auxiliary family. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model InteractionLayerNext
open InteractionLayerShare (Positive FullFamily stacked unpack live vacuumAmp)
open InteractionLayerGeneral (packed amplitudes)
open InteractionLayerLedger (wave)
open scoped Classical
variable {M d n m N : ℕ} {X : Type} {x : X → Space n} {y : X → Space m}

abbrev emptyUnique (M d : ℕ) : Unique (AlphabetMask.Pair (0 : Fin (M+1)).val d) := by
  change Unique (AlphabetMask.Pair 0 d)
  exact ⟨⟨(Fin.elim0,Fin.elim0)⟩,fun _ => Prod.ext (funext (fun i => Fin.elim0 i))
    (funext (fun i => Fin.elim0 i))⟩

theorem port_norm {c : Circuit N} {ε : ℝ} (h : PortAction c x y ε) (i : X) :
    ‖x i‖ = ‖y i‖ := by
  simpa using h.move.iso (fun _ : Unit => i) (fun _ => 1)

theorem packed_norm (hd : 1 ≤ d) (a : X → ℂ) (f : FullFamily M d X) (i : X) :
    ‖packed hd a f i‖ = ‖wave hd a f i‖ := by
  have he : unpack (amplitudes a f) = f := by
    funext l j
    apply PiLp.ext
    intro u
    simp only [unpack,amplitudes,WithLp.ofLp_toLp,dif_pos l.property,Equiv.symm_apply_apply]
  have hu : live hd (amplitudes a f) = stacked hd f := by
    rw [← InteractionLayerShare.stacked_unpack,he]
  have hv (j : X) : vacuumAmp (amplitudes a f j) = a j := by
    let _ := emptyUnique M d
    rw [vacuumAmp,Fintype.sum_unique]
    rfl
  have hp := InteractionLayerShare.pack_live hd (amplitudes a f) hv
  rw [hu] at hp
  rw [packed,← port_norm (Order.gather_load M hd),← Order.load_eq,LinearIsometryEquiv.norm_map]
  exact (QuerySegmentsBank.reach_norm hp i).symm

end FourierSchur.CircuitPrinter

end
end

-- Row Recursion Print Planes
section

/-! Retain the digital time register at every cell of a query. The
one-step estimate is on the whole stored vector, with a common public
address and independent complex vacuum amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLedger (err)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus (Fired)
open RegisterBus.Schedule (Timing lanes active prec)
open scoped Classical
variable {X J : Type} {a M d : ℕ}

def plane [Fintype J] (τ : J → Bits a) (hd : 1 ≤ d) (z : J → X → ℂ)
    (x : J → FullFamily M d X) (v : J → X) :=
  SchurControl.store τ (fun j => packed hd (z j) (x j) (v j))

variable [Timing]

def ScaledTrace (a N M d D w r : ℕ) (u : ℕ → ℕ → ℝ)
    (f : ℕ → FullFamily M d X) : Prop :=
  ∀ c < iterations N Timing.power, ∀ b : Fin (lanes M d), ∀ k : Positive M,
    Fired D w (prec N + a) ((enumerate M d).symm b) (active N M d r c b.val k.val.val)
      (u c b.val) (f (c*lanes M d+b.val) k) (f (c*lanes M d+b.val+1) k)

def ScaledTrack (τ : J → Bits a) (N M d D w : ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (v y : J → FullFamily M d X) : Prop :=
  ∀ j, ∃ (z : ℕ → FullFamily M d X) (f : ℕ → ℕ → FullFamily M d X),
    z 0 = v j ∧ z (N^6) = y j ∧ ∀ r < N^6,
      f r 0 = z r ∧ ScaledTrace a N M d D w r (fun c b => RetainedRegisters.clock τ j * u r c b) (f r) ∧
      (∀ k i, ‖f r (iterations N Timing.power*lanes M d) k i-z (r+1) k i‖ ≤
        err N (1+4) * ‖z r k i‖) ∧ (∀ k i, ‖z (r+1) k i‖ = ‖z r k i‖)

def ScaledUnitStep [Fintype J] (τ : J → Bits a) (U : Family) (q l h N M w D s : ℕ)
    (hd : 1 ≤ d) (ε : ℝ) (u : ℕ → ℕ → ℕ → ℝ) (X : Type) : Prop :=
  ∀ r < N^6, ∀ c < iterations N Timing.power, ∀ b : Fin (lanes M d),
    ∀ x y : J → FullFamily M d X, ∀ z : J → X → ℂ, ∀ v : J → X,
      (∀ j (k : Positive M), Fired D w (prec N + a) ((enumerate M d).symm b)
        (active N M d r c b.val k.val.val) (RetainedRegisters.clock τ j * u r c b.val)
        (x j k) (y j k)) →
      (‖plane τ hd z x v‖ ≤ 1) →
      let p := U (itemKey q l h r c b.val)
      p.1 ≤ M*N^s+1 ∧ step p (plane τ hd z x v) (plane τ hd z y v) ε

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Loading Dispatch
section

/-! Query either side in parallel, and collect the same side in reverse.
The inverse uses the new slot values and retained marks only. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryScan (Input bits marks)
open InteractionLayerRoute (Head Pick heads roster readRows reverseTable collectRows)
open QueryCapacityPack (Letters)
open BitCircuit (code width)
variable {n z K M N b w : ℕ} {A H Y : DataBank} {v : ℕ → Bool}

def sendCount (M N K b : ℕ) := lookupCount (2*M) (N*K) (width (Pick M)) b
def sendRows (n z M N K b : ℕ) (A H Y : DataBank) (c : Bool) :=
  lookupRows n (2*M) (N*K) (width (Pick M)) b (itemTag z M A) Y (slotTag z M K H c)
def sendFlag (n M N K b : ℕ) := lookupFlag n (2*M) (N*K) (width (Pick M)) b
def sendWord (n M N K b : ℕ) := lookupBank n (2*M) (N*K) (width (Pick M)) b

def pullCount (M N K b : ℕ) := lookupCount (N*K) (2*M) (width (Pick M)) b
def pullRows (n z M N K b : ℕ) (A H Y : DataBank) (c : Bool) :=
  lookupRows n (N*K) (2*M) (width (Pick M)) b (slotTag z M K H c) Y (itemTag z M A)
def pullFlag (n M N K b : ℕ) := lookupFlag n (N*K) (2*M) (width (Pick M)) b
def pullWord (n M N K b : ℕ) := lookupBank n (N*K) (2*M) (width (Pick M)) b

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hh : Available n N (width (Head M)) H)
include hz ha hh

theorem send_safe (hy : Available n (2*M) b Y) (K : ℕ) (c : Bool) :
    Live n (sendCount M N K b) (sendRows n z M N K b A H Y c) :=
  lookup_safe ⟨itemTag_safe hz ha,hy⟩ (slotTag_safe hz hh K c)

theorem send_before (hy : Available n (2*M) b Y) (K : ℕ) :
    Accepts (n+sendCount M N K b) (N*K) (sendFlag n M N K b) ∧
    Available (n+sendCount M N K b) (N*K) b (sendWord n M N K b) :=
  lookup_before ⟨itemTag_safe hz ha,hy⟩ (slotTag_safe hz hh K false)

theorem pull_safe (hy : Available n (N*K) b Y) (c : Bool) :
    Live n (pullCount M N K b) (pullRows n z M N K b A H Y c) :=
  lookup_safe ⟨slotTag_safe hz hh K c,hy⟩ (itemTag_safe hz ha)

theorem pull_before (hy : Available n (N*K) b Y) :
    Accepts (n+pullCount M N K b) (2*M) (pullFlag n M N K b) ∧
    Available (n+pullCount M N K b) (2*M) b (pullWord n M N K b) :=
  lookup_before ⟨slotTag_safe hz hh K false,hy⟩ (itemTag_safe hz ha)

end

section
variable (q : Input (2*M) w) (hz : FixedPair v z) (hk : K ≤ 2*(2*M))
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hh : ∀ i : Fin N, Reads v (H i.val) (code (heads q K N i)))
include hz hk ha hh

theorem send_run (c : Bool) (x : Letters (2*M) b) (hy : Carries v Y x)
    (hr : Runs n (sendCount M N K b) (sendRows n z M N K b A H Y c) v) (i : Fin (N*K)) :
    v (sendFlag n M N K b i.val) = (readRows q K N c x i).1 ∧
    Encodes v b (sendWord n M N K b i.val) (readRows q K N c x i).2.val := by
  refine lookup_run (roster (marks q) (heads q K N) K c x) ?_ ?_ hr i
  · exact fun l => ⟨encoded_addr (itemTag_read q hz ha l), hy l⟩
  · exact fun l => encoded_addr (slotTag_read q hz hk hh c l)

theorem pull_run (c : Bool) (y : Letters (N*K) b) (hy : Carries v Y y)
    (hr : Runs n (pullCount M N K b) (pullRows n z M N K b A H Y c) v) (i : Fin (2*M)) :
    v (pullFlag n M N K b i.val) = (collectRows q K N c y i).1 ∧
    Encodes v b (pullWord n M N K b i.val) (collectRows q K N c y i).2.val := by
  refine lookup_run (reverseTable (marks q) (heads q K N) K c y) ?_ ?_ hr i
  · exact fun l => ⟨encoded_addr (slotTag_read q hz hk hh c l), hy l⟩
  · exact fun l => encoded_addr (itemTag_read q hz ha l)

end

section
variable {n z M N K b : ℕ → ℕ} {A H Y : ℕ → DataBank} {c : ℕ → Bool}

theorem sendCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hb : Fast b) :
    Fast (fun i => sendCount (M i) (N i) (K i) (b i)) :=
  lookupCount_fast (nprod (fast_const 2) hm) (nprod hn hk) (pick_fast hm) hb

theorem pullCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hb : Fast b) :
    Fast (fun i => pullCount (M i) (N i) (K i) (b i)) :=
  lookupCount_fast (nprod hn hk) (nprod (fast_const 2) hm) (pick_fast hm) hb

theorem sendRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (ha : BinaryBank A) (hh : BinaryBank H) (hy : BinaryBank Y)
    (hc : Fast c) : TableRows (fun i =>
      sendRows (n i) (z i) (M i) (N i) (K i) (b i) (A i) (H i) (Y i) (c i)) :=
  lookupRows_fast hu (nprod (fast_const 2) hm) (nprod hn hk) (pick_fast hm) hb
    (itemTag_fast hz hm ha) hy (slotTag_fast hz hm hk hh hc)

theorem pullRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (ha : BinaryBank A) (hh : BinaryBank H) (hy : BinaryBank Y)
    (hc : Fast c) : TableRows (fun i =>
      pullRows (n i) (z i) (M i) (N i) (K i) (b i) (A i) (H i) (Y i) (c i)) :=
  lookupRows_fast hu (nprod hn hk) (nprod (fast_const 2) hm) (pick_fast hm) hb
    (slotTag_fast hz hm hk hh hc) hy (itemTag_fast hz hm ha)

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Site Bank TM
section

/-! Uniform printing for the dynamic multi-lane key panel. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerFlag (letter_fast)
variable {n m d k i : ℕ → ℕ} {P X : ℕ → DataBank}

theorem stride_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => stride (m q) (d q) (k q)) := nplus (windowCount_fast hd hk) (fee_fast hm hd)
theorem keyFee_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => keyFee (m q) (d q) (k q)) :=
  nplus (fast_const 2) (nprod (stride_fast hm hd hk) hm)
theorem atSite_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) (hi : Fast i) :
    Fast (fun q => atSite (n q) (m q) (d q) (k q) (i q)) :=
  nplus (nplus hn (fast_const 2)) (nprod (stride_fast hm hd hk) hi)

theorem keysRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hp : BinaryBank P) (hx : BinaryBank X) :
    TableRows (fun q => keysRows (n q) (m q) (d q) (k q) (P q) (X q)) := by
  intro t ht
  apply concat_fast (fast_const 2) firstPair_fast _ ht
  intro j hj
  apply tile_fast (stride_fast hm hd hk) hj
  intro r s hr hs
  have ha := atSite_fast hn hm hd hk hr
  exact concat_fast (windowCount_fast hd hk) (windowRows_fast ha hn hd (letter_fast hn hd (hx hr)))
    (rows_fast (nplus ha (windowCount_fast hd hk)) hn hm hd hr (hp hr)
      (lowerWord_fast ha hn hd hk) (upperWord_fast ha hn hd hk)) hs

theorem keysBank_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) (hp : BinaryBank P) :
    BinaryBank (fun q => keysBank (n q) (m q) (d q) (k q) (P q)) := by
  intro i hi j hj
  exact cell_fast (nplus (atSite_fast hn hm hd hk hi) (windowCount_fast hd hk)) hm hd (hp hi) hj

theorem signs_fast (hm : Fast m) (hp : BinaryBank P) :
    TableBits (fun q => signs (m q) (P q)) :=
  fun {_} hi => hp hi (nplus (head_fast hm) (fast_const 2))

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Wrap
section

/-! A physical pair-to-block conversion, a compact core, and the exact inverse
conversion. Both adapters are independent of the digit and amplitude data. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext EffectiveLibraryBits QueryPhysical
open InteractionLayerNext.Order (gather gather_printed gather_bound)
open InteractionLayerLength (Amps)
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {X J : Type} [Fintype J]
  {N M d D B a s : ℕ} {H ε : ℝ} {v : Σ n, Circuit n} {l : List ℕ}

def wrap (M d a : ℕ) (c : Σ n, Circuit n) :=
  let u := front a (gather M d)
  chain (chain u c) (Slot.undoCall u)

theorem wrap_print {M d a : ℕ → ℕ}
    (hm : Fast M) (hd : Fast d) (ha : Fast a) (hv : Printed V) :
    Printed (fun i => wrap (M i) (d i) (a i) (V i)) := by
  have hp := front_print (gather_printed hm hd) ha
  exact chain_printed (chain_printed hp hv) (Slot.undoCall_printed hp)

theorem wrap_action (τ : J → Bits a) (hd : 1 ≤ d) (x y : X → J → Amps M d)
    (h : PortAction v.2 (compactPort τ hd x) (compactPort τ hd y) ε) :
    PortAction (wrap M d a v).2 (pairPort τ hd x) (pairPort τ hd y) ε := by
  let u := front a (gather M d)
  have hx := chain_action (c:=u) (c':=v) (load_amplitudes τ hd x) h
  have hy := chain_action (c:=chain u v) (c':=Slot.undoCall u) hx (load_amplitudes τ hd y).symm
  rw [zero_add,add_zero] at hy
  exact hy

theorem wrap_cost (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (hs : 4 ≤ s)
    (h : Trace V lib N M d D B H v l) (a : ℕ) :
    Trace V lib N M d D (a + M*N^s + B + (a + M*N^s)) H (wrap M d a v) l := by
  let u := front a (gather M d)
  obtain ⟨hw,hg⟩ := gather_bound hm hn hd hs
  have hg' : u.2.length ≤ a+M*N^s :=
    (SchurControl.length a (gather M d).2).trans_le (hg.trans (Nat.le_add_left _ _))
  have hu : Trace V lib N M d D (a+M*N^s) H u [] :=
    Trace.gates u.2 (Nat.add_le_add_left hw a) hg'
  have hx := chain_trace (chain_trace hu h) hu.dagger
  simp only [List.reverse_nil,List.nil_append,List.append_nil] at hx
  exact hx

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Visits
section

/-! Every call of the public printer is read at the position where it
is executed. The inverse and conjugate flags are applied to the entire
forward circuit, including its ancilla cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (FullFamily weight)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (before wave reflect output action)
open PhaseLogCalls (Query)
open scoped Classical

variable {N M d w D a b p s r : ℕ} {F U : Family}
  {h : ℝ} [Nonempty (Fin d)]

def nodeAngle (N a b i j : ℕ) :=
  angle (PhaseTaylorSchedule.cuts (-((a:ℝ)/b)) (nLevel N)) (nLevel N+1) (pLevel N) i j

def Unsigned (F : Family) (N M d w D a b p : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  ∀ i j, j < pLevel N →
    let z := nodeAngle N a b i j
    (-1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p) →
    ∀ (x : FullFamily M d (UnitInput M d w)) (c : UnitInput M d w → ℂ),
      (∀ k t, QueryNarrow.Supported w (x k t)) →
      (∀ t, ‖wave hd c x t‖ ≤ 1) →
      ∀ t, step (F (placeKey (request N M d w D a b) i j))
        (packed hd c x t) (packed hd c (advance z x) t) (Real.exp (-5*N))

def Progress (F : Family) (N M d w D a b : ℕ) [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  let q := request N M d w D a b
  let z := -((a:ℝ)/b)
  ∀ x : UnitInput M d w, ∀ r < visitCount N,
    step (issue F q r) (point N hd z x r) (point N hd z x (r+1)) (Real.exp (-5*N))

omit [Nonempty (Fin d)] in
theorem at_visit (hn : 0 < N) (hr : r < visitCount N) (h : ℝ) :
    let q := queryAt (PhaseTaylorSchedule.cuts h (nLevel N)) (nLevel N+1) (pLevel N) r
    (phaseList N h)[r]? = some q ∧
    (phaseList N h).take (r+1) = (phaseList N h).take r ++ [q] := by
  intro q
  have hlen : r < (phaseList N h).length := by rw [phaseList_count]; exact hr
  have hq : (phaseList N h)[r]? = some q := by
    rw [← visits_exact hn,List.getElem?_map,List.getElem?_eq_getElem
      (by simpa using hr : r < (List.range (visitCount N)).length),List.getElem_range]
    rfl
  refine ⟨hq,?_⟩
  rw [List.getElem?_eq_getElem hlen,Option.some.injEq] at hq
  rw [List.take_succ_eq_append_getElem hlen,hq]

theorem progress (hn : 0 < N) (hd : 2 ≤ d)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p)
    (hu : Unsigned F N M d w D a b p (by omega)) :
    Progress F N M d w D a b (by omega) := by
  intro t r hr
  let z := -((a:ℝ)/b)
  let i := indexI (pLevel N) r
  let j := indexJ (pLevel N) r
  let q := queryAt (PhaseTaylorSchedule.cuts z (nLevel N)) (nLevel N+1) (pLevel N) r
  have hp : 0 < pLevel N - 1 := by unfold pLevel; rw [Nat.add_sub_cancel]; positivity
  have hj : j < pLevel N := (Nat.mod_lt _ hp).trans_le (Nat.sub_le _ _)
  obtain ⟨hq,hnext⟩ := at_visit hn hr z
  have hc := current (M:=M) (w:=w) hd hh q hq
  let x : FullFamily M d (UnitInput M d w) :=
    output ((phaseList N z).take r) InteractionLayerLedger.data
  have hs := hu i j hj hc.1 (before q x) (reflect q.conjugate weight) hc.2.1 hc.2.2 t
  have ho := oriented (by omega : 1 ≤ d) q weight x t hs
  rw [point,point,hnext,← packed_output,← packed_output,output_step]
  simp only [issue,reqN_request]
  exact ho

theorem visits (hn : 0 < N) (hd : 2 ≤ d)
    (hh : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p)
    (hu : Unsigned (body U s) N M d w D a b p (by omega)) :
    Visits U N M d w D a b s (by omega) :=
  progress hn hd hh hu

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Machine
section

/-! Both the ledger and the relative error refer to the concrete
ordered word ports. No noncomputable permutation enters the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical

open scoped Classical

def printedLayer (U : Family) (s : ℕ) := machine Order.adapter U s

theorem printedLayer_printed {U : Family} (hu : Printed U) (s : ℕ) :
    Printed (printedLayer U s) :=
  machine_printed Order.adapter_printed hu s

def OrderedAction (T : Family) (N M d w D a b : ℕ) :=
  let v := T (request N M d w D a b)
  let z := -((a:ℝ)/b)
  ∀ hd : 1 ≤ d, PortAction v.2 (Order.column (M:=M) (w:=w) hd 1)
    (Order.column hd (Real.exp (-Real.pi*z))) (Real.exp (-(N:ℝ)))

def OrderedBill (V T : Family) (N M d w D a b e R : ℕ) (lib : Library) :=
  let v := T (request N M d w D a b)
  (∃ l, Trace V lib N M d D (M*N^e) (cap M D N e) v l) ∧
    v.2.length ≤ M*N^e*(1+R)

variable {V U : Family} {lib : Library} {N M d w D a b s G R : ℕ} {δ : ℝ}

theorem ordered_idle (hi : Installed V lib N M D G R δ)
    (h : M = 0 ∨ d = 1 ∨ a = 0) (hd : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N) (s : ℕ) :
    OrderedBill V (printedLayer U s) N M d w D a b (rank s) R lib ∧
      OrderedAction (printedLayer U s) N M d w D a b := by
  obtain ⟨hl,hg,ha⟩ := dispatch_bill (w:=w) (mounted Order.adapter U s) h (rank_min s) hd hD hi
  refine ⟨⟨hl,hg⟩,?_⟩
  unfold OrderedAction printedLayer machine
  dsimp only
  intro hp
  have hv := (ha hp).1
  rw [dispatch_idle _ h,idle_request] at hv ⊢
  exact (Order.acts_iff (Order.pairSize_eq M d).le []).mp hv

theorem ordered_live [Nonempty (Fin d)] (hi : Installed V lib N M D G R δ)
    (hp : phaseCeiling ≤ N) (hs : 4 ≤ s) (hM : 0 < M) (hd : 2 ≤ d) (ha : 0 < a)
    (hm : (M:ℝ) ≤ Real.exp N) (hdD : d ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hu : ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s))
    (hv : Visits U N M d w D a b s (by omega)) :
    OrderedBill V (printedLayer U s) N M d w D a b (rank s) R lib ∧
      OrderedAction (printedLayer U s) N M d w D a b := by
  have hN := (QueryPulseThreshold.base hi.1).1
  have he := (Nat.cast_le.mpr hdD).trans hD
  have hw := (QueryPulseThreshold.digits hi.1 (by simpa using he : (d:ℝ) ≤ Real.exp (1*N))).1
  have hc : Nat.clog 2 d ≤ N^2 := by omega
  have hz := (Order.adapter_trace (V:=V) (lib:=lib) (H:=cap M D N s)
    w D a b hM hN hc hs).1
  have hsize := (Order.gather_right M d).trans ((Order.gather_bound hM hN hc hs).1.trans (Nat.le_succ _))
  obtain ⟨l,hl⟩ := mounted_bound hi (by omega) hdD hm he hp hz hu
  unfold OrderedBill OrderedAction printedLayer machine
  dsimp only
  rw [dispatch_live _ hM hd ha]
  exact ⟨⟨⟨l,hl⟩,hl.length (hi.2.2.1 d (by omega) hdD).prices⟩,
    fun _ => mounted_action hN hp hd hm he hh hsize hv⟩

end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Tray
section

/-! The entry map intertwines the compact sum over both words and
the length-tagged phase bus, even on the isolated vacuum sector. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open Model InteractionLayerNext SmallUniform
open NandCompiler (ket join zeros)

open InteractionLayerShare (Clock Positive widened ordering collect FullFamily)
open AlphabetMask (Pair)
open LabelConversion (Packed)
open SmallCycleControl (off registers)
open InteractionLayerGeneral (packed amplitudes)
open scoped Classical
variable {M d D h : ℕ} {en : Panel.Field} {T : RegisterBus.Clock.Plan}
    {X : Type} {hw : 0 < Nat.clog 2 (M+1)}

theorem zero_word (hd : 1 ≤ d) (u : Pair (0 : Clock M).val d) :
    BitCircuit.code (Packed.mk (Order.bank hd (0 : Clock M) u.1 u.2)) =
      zeros (2*M * Nat.clog 2 d) := by
  funext j
  obtain ⟨⟨i,t⟩,rfl⟩ := (finProdFinEquiv (m:=2*M) (n:=Nat.clog 2 d)).surjective j
  refine (SchurCode.pack_bit (fun i => BitCircuit.code
    (Order.bank hd (0 : Clock M) u.1 u.2 i)) i t).trans ?_
  obtain ⟨⟨b,j⟩,rfl⟩ := (Order.halves M).surjective i
  rw [Order.bank,Order.concat_index,LabelRankBits.code_fin]
  cases b <;> simp [Order.padded,zeros]

theorem quiet_input (hd : 1 ≤ d) (u : Pair (0 : Clock M).val d)
    (ht : RegisterBus.Clock.row T 0 h = zeros h)
    (he : en 0 = false) :
    RegisterBus.bits (RegisterBus.Clock.row T 0 h) (Panel.value M D en 0)
      (widened hd (0 : Clock M) u ∘ ordering M) = zeros (RegisterBus.input h (2*M) d) := by
  have ha : Panel.value M D en 0 = zeros (2*M) := by
    funext i
    simp [Panel.value,he,ExactPanel.empty,zeros]
  rw [RegisterBus.bits,← same_row,zero_word,ht,ha,FlagFourier.join_zero,FlagFourier.join_zero]

theorem tag_basis {t n : ℕ} (b : Bits t) (x : Bits n) :
    ShuffleLift.slot (GridFlagAux.turn (Control.flat t n)) b (ket x) = ket (join b x) :=
  RectShift.front_ket b x

theorem into_live (hd : 1 ≤ d) (x : FullFamily M d X) (i : X)
    (l : Positive M)
    (hin : Order.compactSize M d ≤ (into M d D h en T hw).1)
    (hout : registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1) :
    run (into M d D h en T hw).2 (ReachPad hin
      (∑ u : Pair l.val.val d, x l i ((PrefixCoordinates.β l.val.val d).symm u) •
        ket (Order.compact hd l.val u.1 u.2))) =
    ReachPad hout (RectShift.front (off l.val)
      (RegisterBus.frame hd (fun k => Panel.value M D en k.val.val)
        (RegisterBus.Clock.row T l.val.val h) l (x l i))) := by
  simp only [RectShift.front,RegisterBus.frame,RegisterBus.word,map_sum,map_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [into_word hd l.val u D h en T hw hin hout]
  rw [tag_basis]

theorem into_collect (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X)
    (ht : RegisterBus.Clock.row T 0 h = zeros h)
    (he : en 0 = false)
    (hin : Order.compactSize M d ≤ (into M d D h en T hw).1)
    (hout : registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1) :
    run (into M d D h en T hw).2 (ReachPad hin (packed hd a x i)) =
    ReachPad hout (collect a (RegisterBus.packed hd (fun l => Panel.value M D en l.val.val)
      (fun z => RegisterBus.Clock.row T z.2.val.val h) x) i) := by
  rw [packed,Order.compactLoad,Fintype.sum_sigma,collect,SchurControl.store]
  rw [map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : 0 < l.val
  · simp only [amplitudes,InteractionLayerShare.insert,dif_pos hl]
    exact into_live hd x i ⟨l,hl⟩ hin hout
  · have hz : l = 0 := Fin.ext (Nat.eq_zero_of_not_pos hl)
    subst l
    let _ := emptyUnique M d
    rw [Fintype.sum_unique]
    simp only [amplitudes,InteractionLayerShare.insert,dif_neg hl,map_smul,tag_basis]
    rw [into_word hd 0 default D h en T hw hin hout]
    erw [quiet_input (M:=M) (D:=D) hd default ht he]

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Circuit Printer Frame
section

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

variable {X : Type} {n m l : ℕ} {A F : Family} {z : ℕ} {ε : ℝ}

theorem frame_action {x y : X → Space n} {u v : X → Space m}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (hf : PortAction (F z).2 u v ε) :
    PortAction (frame A F z).2 x y ε := by
  have hh := chain_action (c:=chain (A z) (F z)) (c':=Slot.undoCall (A z))
    (chain_action (c:=A z) (c':=F z) h hf) g.symm
  simpa only [frame,zero_add,add_zero] using hh

theorem unit_action {V B : Family} {w : ℕ → ℕ} {t : ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (RegisterBus.itemPhase w true z).2 u i 0)
    (h₂ : PortAction (RegisterBus.itemPhase w false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : PortAction (itemPulse V (t+2) (retainAt w) z).2 a b ε) :
    PortAction (unit V A B t w z).2 x y ε := by
  let F := frame B (itemPulse V (t+2) (retainAt w))
  let c := RegisterBus.itemPhase w true z
  let d := RegisterBus.itemPhase w false z
  have hm : PortAction (F z).2 i j ε := frame_action ha hb hf
  have hc := chain_action (c:=chain c (F z)) (c':=d)
    (chain_action (c:=c) (c':=F z) h₁ hm) h₂
  rw [zero_add,add_zero] at hc
  exact frame_action (A:=A) (F:=fun r => chain (chain (RegisterBus.itemPhase w true r)
    (F r)) (RegisterBus.itemPhase w false r)) h g hc

theorem packed_step {M d : ℕ} {c : Σ n, Circuit n} {hd : 1 ≤ d}
    {x y : InteractionLayerShare.FullFamily M d X} {a : X → ℂ}
    (h : PortAction c.2 (InteractionLayerGeneral.packed hd a x) (InteractionLayerGeneral.packed hd a y) ε)
    (hε : 0 ≤ ε) (hu : ∀ i, ‖InteractionLayerLedger.wave hd a x i‖ ≤ 1) (i : X) :
    step c (InteractionLayerGeneral.packed hd a x i) (InteractionLayerGeneral.packed hd a y i) ε := by
  obtain ⟨hi,_,ht⟩ := h
  refine ⟨hi,?_⟩
  have he := (ht Unit (fun _ => i) (fun _ => 1)).2
  simp only [Fintype.sum_unique,one_smul,packed_norm] at he
  exact he.trans (mul_le_of_le_one_right hε (hu i))

end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Planes Point
section

/-! Relative errors at individual bit values sum without charging
the number of possible clock values. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open RegisterBus.Schedule (Timing)
open SchurControl (store energy)
open Prepare (payload headSize)
variable [Timing] {V B : Family} {u : ℕ → ℝ} {z : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a} {ε : ℝ}

omit [Timing] in
theorem insert_point {v : Σ n, Circuit n} {x y : Space (b+n)} {s : Bool}
    (h : PortAction v.2 (fun _ : Unit => insert b n s x)
      (fun _ => insert b n s y) ε) :
    ‖y‖ = ‖x‖ ∧ step v (insert b n s x) (insert b n s y) (ε*‖x‖) := by
  obtain ⟨hi,_,ht⟩ := h
  have hh := ht Unit id (fun _ => 1)
  simp only [Fintype.sum_unique,one_smul,LinearIsometry.norm_map] at hh
  exact ⟨hh.1.symm,hi,hh.2⟩

theorem full_point (hτ : Function.Injective τ) (hb : payload z = b) (hn : headSize z = n)
    (hf : ∀ i, (one V B u t (Nat.pair z i)).1 ≤
      RegisterBus.Schedule.limit z * work z ^ (t+20))
    (x : ℕ → J → Space (b+n)) (hx : ‖store τ (x 0)‖ ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ i : Fin a, ∀ j, PortAction (one V B u t (Nat.pair z i.val)).2
      (fun _ : Unit => insert b n (τ j i) (x i.val j))
      (fun _ => insert b n (τ j i) (x (i.val+1) j)) ε) :
    step (full V B u t (Nat.pair z a)) (store τ (x 0)) (store τ (x a)) (a*(2*ε)) := by
  have hv := (room (V:=V) (B:=B) (u:=u) t z 0).trans (hf 0)
  rw [hb,hn] at hv
  refine full_step hτ hb hn (by unfold extent; omega)
    (fun i _ => (Nat.add_le_add_left (hf i) a).trans (Nat.le_succ _)) x ?_ hε
    (fun i j => (insert_point (v:=one V B u t (Nat.pair z i.val)) (he i j)).2)
  intro r hr
  induction r with
  | zero => exact hx
  | succ r ih =>
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (ih (by omega)) 2)
    rw [energy τ hτ,energy τ hτ]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [(insert_point (v:=one V B u t (Nat.pair z r)) (he ⟨r,by omega⟩ j)).1]

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes View
section

/-! A normalized zero-length label also exists at width zero. Family
indices select coherent amplitude vectors and do not consume wires. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed plane)
open PhaseLogCalls (Query)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (output)
open SchurControl (store)
open scoped Classical
variable {M d w a : ℕ} {X J : Type} [Fintype J]

def vacuum (M d w : ℕ) (hd : 1 ≤ d) : UnitInput M d w := by
  let s : Tableaux.Shape 0 := ⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩
  let t : Tableaux.SYT s := Classical.choice (YoungIrrep.nonempty_syt s)
  let v : HeckeEncoding.Labels 0 d := ⟨⟨s,by simp [s,Tableaux.height]⟩,t,t⟩
  have hv : Tableaux.width v.1.val ≤ w := by simp [v,s,Tableaux.width]
  let x : CutWidthProjection.Inputs M d w := ⟨0,⟨v,hv⟩⟩
  refine ⟨fun y => if y = x then 1 else 0,?_⟩
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

def weights (q : Raw J M d) (j : J) (_ : X) := q.1 j

variable [Nonempty (Fin d)]

def frameAt (q : Raw J M d) (l : J → List Query) (j : J) : FullFamily M d X :=
  output (l j) (original q (fun _ => 0) j)

theorem frame_eq (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d)
    (l : J → List Query) (v : J → X) :
    plane τ hd (weights q) (frameAt q l) v = play τ hd q l := rfl

theorem play_zero (τ : J → Bits a) (hd : 1 ≤ d) (q : Raw J M d) :
    play τ hd q (fun _ => []) = register τ hd q (fun _ => 0) := by
  simp only [play,InteractionLayerLedger.output_nil,register]

end FourierSchur.CircuitPrinter.Planes

end
end

-- Retained Registers Aligned
section

/-! Every length, row, cycle, band and retained column is aligned with its
printed action. Idle padding through the last public address is included. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution
open RegisterBus RegisterBus.Schedule
open InteractionLayerGeneral (ScaledTrack)
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (rotations rotation_count rotation_at)
open QueryNarrow
open InteractionLayerNext.BandTree (factor_at)
open InteractionLayerShare (FullFamily Positive)
open InteractionLayerLedger (evolveAll cycles)
open TwoGroupsCoherent (family)
variable {N M d D w k : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ} {h : ℝ}
variable {a : ℕ} {θ : Model.Bits a} {J : Type} {τ : J → Model.Bits a}

theorem chain [Nonempty (Fin d)] (hθ : |gain θ| ≤ 1) (hN : least ≤ N)
    (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hdD : d ≤ D) (hkD : k ≤ D^2) (hw : w ≤ D)
    (hk' : (k:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (x : X → Full k d) (hv : ∀ i, Supported w (x i)) :
    Chain θ N M D w u 0 (N^6) x (fun i => op k d (family k d (h * gain θ)) (x i)) := by
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd.trans_le hdD
  have hc := QueryPulseThreshold.data (k:=k) (d:=d) (w:=w)
    (by norm_num [A] : 1 ≤ A) le_rfl hN h₁ (by exact_mod_cast hkD)
    (Nat.cast_le.mpr hdD) (Nat.cast_le.mpr hw)
    (by simpa using hD) (by simpa using hk') hh.1 hh.2.1 hh.2.2

  obtain ⟨rs,rows,rfl,hn,hr,hz,hlev,hl,htime,hf⟩ := factor_at k d
  obtain ⟨ls,zs,hrot,hmap,hy,hprod⟩ := hf (h * gain θ)
  obtain ⟨_,_,_,hm₀,hy₀,_⟩ := hf 0
  have hcut : ∀ xs ∈ rows, QueryCutLevelRows.Cuts xs :=
    QueryCutLevelRows.cut_rows hm₀ hy₀
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  obtain ⟨hturn,hafter⟩ := turns (r:=0) hk hm hd (hd.trans_le hdD) hθ hc.1 hc.2 ht
    (fun j => original (hv j)) (fun z h => ⟨h,hr z h⟩)
    (fun i hi => by rw [Nat.zero_add]; exact rotation_at _ _ hi) hrot
  have hrows := cuts (r:=2*Nat.clog 2 k) hk hm hθ hc.1 hc.2 ht
    (fun j => guard_initial (hafter j) hcut) hcut hl
    (fun i hi => ⟨i,hi.trans_eq hz,rfl,htime i hi⟩) hmap hy
  rw [hn] at hturn
  rw [hz] at hrows
  have hc' : Chain θ N M D w u 0 (rounds k d) x (fun i => op k d (family k d (h * gain θ)) (x i)) := by
    rw [← hprod]
    apply Steps.join hturn
    rw [Nat.zero_add]
    exact hrows
  have hn' : rounds k d ≤ N^6 := QuerySegmentsBudget.rounds_bound hN (by simpa using hk')
    (by rw [one_mul]; exact (Nat.cast_le.mpr hdD).trans hD)
  have hz' := Steps.join hc' (postpone θ (Nat.le_add_left _ 0) (N^6-rounds k d) u N M D w _)
  rw [Nat.add_sub_of_le hn'] at hz'
  exact hz'

theorem track [Nonempty (Fin d)] (hN : least ≤ N)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (hτ : ∀ j, |clock τ j| ≤ 1)
    (v : J → FullFamily M d X) (hv : ∀ j k i, Supported w (v j k i)) :
    ScaledTrack τ N M d D w u v (fun j => evolveAll (h * clock τ j) (v j)) := by
  intro j
  have all (k : Positive M) : Chain (τ j) N M D w u 0 (N^6) (v j k) (evolveAll (h * clock τ j) (v j) k) := by
    have hk : k.val.val ≤ M := Nat.le_of_lt_succ k.val.isLt
    exact chain (θ:=τ j) (hτ j) hN k.property hk hd hdD (hk.trans hMD) hw
      ((Nat.cast_le.mpr hk).trans hM) hD hh ht _ (hv j k)
  unfold Chain Steps at all
  choose z h₀ h₁ hz using all
  have hrow (k : Positive M) (r : ℕ) (hr : r < N^6) :
      Row N M D w r a (clock τ j) (u r) (z k r) (z k (r+1)) := by
    have e := hz k r hr
    rw [Nat.zero_add] at e
    exact e
  choose f hf using fun (k : Positive M) (r : ℕ) (hr : r < N^6) => (hrow k r hr).2
  let g (r t : ℕ) : FullFamily M d X :=
    fun k => if hr : r < N^6 then f k r hr t else z k r

  refine ⟨fun r k => z k r,g,funext h₀,funext h₁,fun r hr =>
    ⟨?_,?_,?_,fun k => (hrow k r hr).1⟩⟩
  · funext k
    exact (dif_pos hr).trans (hf k r hr).1
  · intro c hc l k
    simp only [g,dif_pos hr]
    exact (hf k r hr).2.1 c hc l
  · intro k i
    simp only [g,dif_pos hr]
    exact (hf k r hr).2.2 i

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Main Physical Order
section

/-! Physical words have consecutive binary fields. The change of coordinates
below is used only in the proof. It is never passed to a printer. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open scoped Classical
variable {V T : Machine} {N M d w D e t K R G a b : ℕ}
  {v : Σ n, Circuit n} {lib : Library} {θ δ ε H : ℝ} {l : List ℕ}

def inModel (M d : ℕ) (v : Σ n, Circuit n) : Circuit v.1 :=
  if h : Order.pairSize M d ≤ v.1 then Order.circuit h v.2 else v.2

def interpret (T : Machine) (q : ℕ) : Σ n, Circuit n :=
  ⟨(T q).1,inModel (reqM q) (reqd q) (T q)⟩

theorem inModel_length (M d : ℕ) (v : Σ n, Circuit n) :
    (inModel M d v).length = v.2.length := by
  by_cases hw : Order.pairSize M d ≤ v.1
  · rw [inModel,dif_pos hw,Order.length]
  · rw [inModel,dif_neg hw]

attribute [local irreducible] inModel

theorem interpret_size (T : Machine) (q : ℕ) :
    (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by
  simp only [interpret,inModel_length,and_self]

theorem interpret_request (T : Machine) (N M d w D a b : ℕ) :
    let q := request N M d w D a b
    interpret T q = ⟨(T q).1,inModel M d (T q)⟩ := by
  intro q
  simp only [interpret,q,reqM_request,reqd_request]

theorem inModel_trace {B : ℕ} (h : Trace V lib N M d D B H v l) :
    Trace V lib N M d D B H ⟨v.1,inModel M d v⟩ l := by
  unfold inModel
  split
  · exact Order.trace ‹_› h
  · exact h

def PhysicalAction (v : Σ n, Circuit n) (M d w : ℕ) (θ ε : ℝ) : Prop :=
  ∀ hd : 1 ≤ d, PortAction v.2 (Order.column (M:=M) (w:=w) hd 1)
    (Order.column hd θ) ε

theorem inModel_acts (ha : PhysicalAction v M d w θ ε) (hd : 1 ≤ d) :
    Acts ⟨v.1,inModel M d v⟩ M d w hd θ ε := by
  obtain ⟨hw,hs⟩ := ha hd
  rw [inModel,dif_pos hw]
  exact (Order.acts_iff hw _).mpr ⟨hw,hs⟩

def Ordered (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ →
    let v := T (request N M d w D a b)
    let B := M*N^e
    (∃ l, Trace V lib N M d D B (max 1 ((M:ℝ)/D)*(N:ℝ)^e) v l) ∧
    PhysicalAction v M d w (Real.exp (-Real.pi*h)) (Real.exp (-(N:ℝ)))

theorem Ordered.layer (h : Ordered V T t K e) : Layer61 V (interpret T) t K e := by
  intro N hn M d w D a b lib G R δ θ c hc hb hb' hg hi
  obtain ⟨⟨l,ht⟩,ha⟩ := h N hn M d w D a b lib G R δ hc hb hb' hg hi
  have hd : 1 ≤ d := hc.2.2.2.2.2.2.2.1
  have hd' : d ≤ D := hc.2.2.2.2.2.2.2.2.1
  have tr := inModel_trace ht
  have hx := billed_change tr hi hd' (inModel_acts ha hd)
  have he := interpret_request T N M d w D a b
  unfold request at he
  dsimp only
  rw [he]
  exact ⟨⟨l,tr⟩,hx.1,fun hd => ⟨inModel_acts ha hd,hx.2⟩⟩

theorem Ordered.rows (h : Ordered V T t K e) : Rows52 V (interpret T) t K e :=
  h.layer.rows52

end FourierSchur.MainPhysical

end
end

-- Register Loading Shelf
section

/-! Run the representative computation once for both arms of a bucket.
The read bank emits one occupancy bit and b little-endian bits per cell
on each side. The two sorted reads use the same retained marks. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryScan (Input marks)
open InteractionLayerRoute (readRows collectRows)
open QueryCapacityPack (Letters)
open QueryCapacity (buckets bucket_spec)
open BitCircuit (code)
variable {n z K M N b w : ℕ} {A Y : DataBank} {v : ℕ → Bool}

def shelfCount (M N K b : ℕ) := indexCount M N + (sendCount M N K b + sendCount M N K b)
def shelfBase (n M N K b : ℕ) (c : Bool) :=
  if c then n+indexCount M N + sendCount M N K b else n+indexCount M N
def shelfRows (n z M N K b : ℕ) (A Y : DataBank) :=
  let H := indexCell n M N
  concatAt (indexCount M N) (indexRows n z M N K A)
    (concatAt (sendCount M N K b)
      (sendRows (shelfBase n M N K b false) z M N K b A H Y false)
      (sendRows (shelfBase n M N K b true) z M N K b A H Y true))
def shelfFlag (n M N K b : ℕ) (c : Bool) := sendFlag (shelfBase n M N K b c) M N K b
def shelfWord (n M N K b : ℕ) (c : Bool) := sendWord (shelfBase n M N K b c) M N K b

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
  (hy : Available n (2*M) b Y)
include hz ha hy

theorem shelf_safe (N K : ℕ) :
    Live n (shelfCount M N K b) (shelfRows n z M N K b A Y) := by
  have hi := index_before hz M N
  have hm := Nat.le_add_right n (indexCount M N)
  have hn := Nat.le_add_right (n+indexCount M N) (sendCount M N K b)
  exact concat_safe (index_safe hz ha N K) (concat_safe
    (send_safe (hz.trans hm) (raiseBank ha hm) hi (raiseBank hy hm) K false)
    (send_safe (hz.trans (hm.trans hn)) (raiseBank ha (hm.trans hn))
      (raiseBank hi hn) (raiseBank hy (hm.trans hn)) K true))

theorem shelf_before (N K : ℕ) (c : Bool) :
    Accepts (n+shelfCount M N K b) (N*K) (shelfFlag n M N K b c) ∧
    Available (n+shelfCount M N K b) (N*K) b (shelfWord n M N K b c) := by
  have hi := index_before hz M N
  have hm : n+indexCount M N ≤ shelfBase n M N K b c := by
    unfold shelfBase
    split <;> omega
  have hn := (Nat.le_add_right n _).trans hm
  have he : shelfBase n M N K b c + sendCount M N K b ≤ n+shelfCount M N K b := by
    unfold shelfBase shelfCount
    split <;> omega
  obtain ⟨hf,hw⟩ := send_before (hz.trans hn) (raiseBank ha hn) (raiseBank hi hm)
    (raiseBank hy hn) K
  exact ⟨hf.weaken he,raiseBank hw he⟩

end

theorem shelf_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (x : Letters (2*M) b) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (hy : Carries v Y x)
    (hr : Runs n (shelfCount M N K b) (shelfRows n z M N K b A Y) v)
    (c : Bool) (i : Fin (N*K)) :
    v (shelfFlag n M N K b c i.val) = (readRows q K N c x i).1 ∧
    Encodes v b (shelfWord n M N K b c i.val) (readRows q K N c x i).2.val := by
  obtain ⟨hi,ht⟩ := concat_run hr
  obtain ⟨hl,hr⟩ := concat_run ht
  have he := index_run q hk hn hz ha hi
  have hs : K ≤ 2*(2*M) := (bucket_spec hk).1.trans (by omega)
  cases c
  · exact send_run q hz hs ha he false x hy hl i
  · exact send_run q hz hs ha he true x hy hr i

section
variable {n z M N K b : ℕ → ℕ} {A Y : ℕ → DataBank} {c : ℕ → Bool}

theorem shelfCount_fast (hm : Fast M) (hn : Fast N) (hk : Fast K) (hb : Fast b) :
    Fast (fun i => shelfCount (M i) (N i) (K i) (b i)) :=
  nplus (indexCount_fast hm hn)
    (nplus (sendCount_fast hm hn hk hb) (sendCount_fast hm hn hk hb))

theorem shelfRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (ha : BinaryBank A) (hy : BinaryBank Y) :
    TableRows (fun i => shelfRows (n i) (z i) (M i) (N i) (K i) (b i) (A i) (Y i)) := by
  have ht := indexCount_fast hm hn
  have hs := sendCount_fast hm hn hk hb
  have hh : BinaryBank (fun q => indexCell (n q) (M q) (N q)) := indexCell_fast hu hm hn
  intro i hi
  refine concat_fast ht (indexRows_fast hu hz hm hn hk ha) ?_ hi
  intro l hl
  exact concat_fast hs
    (sendRows_fast (nplus hu ht) hz hm hn hk hb ha hh hy (fast_const false))
    (sendRows_fast (nplus (nplus hu ht) hs) hz hm hn hk hb ha hh hy (fast_const true)) hl

theorem shelfBase_fast (hu : Fast n) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (hc : Fast c) :
    Fast (fun i => shelfBase (n i) (M i) (N i) (K i) (b i) (c i)) :=
  hc.branch (nplus (nplus hu (indexCount_fast hm hn)) (sendCount_fast hm hn hk hb))
    (nplus hu (indexCount_fast hm hn))

theorem shelfFlag_fast (hu : Fast n) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (hc : Fast c) :
    TableBits (fun i => shelfFlag (n i) (M i) (N i) (K i) (b i) (c i)) :=
  lookupFlag_fast (shelfBase_fast hu hm hn hk hb hc) (nprod (fast_const 2) hm)
    (nprod hn hk) (pick_fast hm) hb

theorem shelfWord_fast (hu : Fast n) (hm : Fast M) (hn : Fast N)
    (hk : Fast K) (hb : Fast b) (hc : Fast c) :
    BinaryBank (fun i => shelfWord (n i) (M i) (N i) (K i) (b i) (c i)) :=
  lookupBank_fast (shelfBase_fast hu hm hn hk hb hc) (nprod (fast_const 2) hm)
    (nprod hn hk) (pick_fast hm) hb

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Restore
section

/-! From the retained row marks and the present slot bank, read the
physical digits and restore their site order. The live result gives
the updated site letter after restoring its alphabet offset. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth clog_fast)
open InteractionLayerRoute (Keys collectRows digit up parts)
open InteractionLayerNext.Slot (payload)
open InteractionLayerUnpack (stripe live_value choose_iff groupAt)
open InteractionLayerEvolve (fiber cutBits)
open QueryScan (marks len)
open QueryCapacity (buckets bucket_spec)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open BitCircuit (code)
variable {n z K M j p d m : ℕ} {A B : DataBank} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def restoreCost (M K j : ℕ) :=
  indexCount M (4*M/K) + pullCount M (4*M/K) K (Nat.clog 2 j)
def restoreRows (n z M K j p : ℕ) (A B : DataBank) (c : Bool) :=
  let N := 4*M/K
  concatAt (indexCount M N) (indexRows n z M N K A)
    (pullRows (n+indexCount M N) z M N K (Nat.clog 2 j) A (indexCell n M N)
      (stripePort p K j B c) c)
def restoreFlag (n M K j : ℕ) :=
  pullFlag (n+indexCount M (4*M/K)) M (4*M/K) K (Nat.clog 2 j)
def restoreWord (n M K j : ℕ) :=
  pullWord (n+indexCount M (4*M/K)) M (4*M/K) K (Nat.clog 2 j)

section
variable (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hb : Available n (4*M/K) (InteractionLayerNext.Slot.width p K j) B)
include hz ha hb

theorem restore_safe (c : Bool) :
    Live n (restoreCost M K j) (restoreRows n z M K j p A B c) := by
  have he := Nat.le_add_right n (indexCount M (4*M/K))
  exact concat_safe (index_safe hz ha _ _)
    (pull_safe (hz.trans he) (raiseBank ha he) (index_before hz M _)
      (raiseBank (stripe_safe hb c) he) c)

theorem restore_before :
    Accepts (n+restoreCost M K j) (2*M) (restoreFlag n M K j) ∧
    Available (n+restoreCost M K j) (2*M) (Nat.clog 2 j) (restoreWord n M K j) := by
  rw [restoreCost,← Nat.add_assoc]
  have he := Nat.le_add_right n (indexCount M (4*M/K))
  exact pull_before (hz.trans he) (raiseBank ha he) (index_before hz M _)
    (raiseBank (stripe_safe hb false) he)

end

theorem restore_run (e : Fin (2*M) ≃ Sites M) (rs : Layer (Sites M) d) (m : ℕ)
    (q : Keys (2*M) d) (x : Sites M → Fin d) (s : Bool → ℝ)
    (hk : K ∈ buckets M) (hj : 0 < j) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩)) (c : Bool)
    (hr : Runs n (restoreCost M K j) (restoreRows n z M K j p A B c) v) (i : Fin (2*M)) :
    let y := collectRows q K (4*M/K) c (stripe p M K hj c (cutBits p s e Prod.fst rs m q x)) i
    v (restoreFlag n M K j i.val) = y.1 ∧
      Encodes v (Nat.clog 2 j) (restoreWord n M K j i.val) y.2.val := by
  obtain ⟨ht,hf⟩ := concat_run hr
  have h := index_run q hk (Nat.div_le_self (4*M) K) hz ha ht
  exact pull_run q hz ((bucket_spec hk).1.trans (by omega)) ha h c _
    (stripe_reads e rs m q x s hj hb c) hf i

theorem restored_letter (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ) (hd : 0 < d)
    (hk : K ∈ buckets M) (hj : 0 < j) (hjd : j ≤ d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩)) (c : Bool)
    (hr : Runs n (restoreCost M K j) (restoreRows n z M K j p A B c) v)
    (i : Fin (2*M)) (hi : (q i).1 ≠ idle d i) (hg : groupAt d q i = (K,j,c)) :
    v (restoreFlag n M K j i.val) = true ∧
      ∃ y : RoutingRecord.Word (Nat.clog 2 j),
      Encodes v (Nat.clog 2 j) (restoreWord n M K j i.val) y.val ∧
        up hd (digit hj y) (parts d q i).2.1 = x (e i) := by
  obtain ⟨hf,he⟩ := restore_run e rs m q x s hk hj hz ha hb c hr i
  have hv := (choose_iff hl hs hx hq hk hjd c i
    (stripe p M K hj c (cutBits p s e Prod.fst rs m q x))).mpr ⟨hi,hg⟩
  simp only [Bool.and_eq_true] at hv
  exact ⟨hf.trans hv.2,_,he,
    live_value hl hs hx hq hu hd hj p s i c hi hg⟩

end FourierSchur.RegisterLoading

end
end

-- Register Loading Pass
section

/-! A single chronological tape for all cut sites. The keys stay live for
the whole loading pass, including the final transparent idle letters. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow
open QueryKey (keyBits bits Layer Static)
open CircuitPrinter.Channel
open BitCircuit (code)
open InteractionLayerRoute (panel Keys shifts)
open InteractionLayerEvolve (fiber decode_site idleLetter)
open QueryCutLevel (Level)
variable {n m d k M : ℕ} {P X : DataBank} {v : ℕ → Bool}

def passFee (m d k : ℕ) := keyFee m d k + (markCount m (keyBits m d) +
  (shiftCount m d + keepCost d*m))
def keyEnd (n m d k : ℕ) := n + keyFee m d k
def markEnd (n m d k : ℕ) := keyEnd n m d k + markCount m (keyBits m d)
def shiftEnd (n m d k : ℕ) := markEnd n m d k + shiftCount m d
def passRows (n m d k : ℕ) (P X : DataBank) :=
  let q := keysBank n m d k P
  concatAt (keyFee m d k) (keysRows n m d k P X)
    (concatAt (markCount m (keyBits m d)) (markRows (keyEnd n m d k) n m (keyBits m d) q)
      (concatAt (shiftCount m d) (shiftRows (markEnd n m d k) m d q X)
        (keepRows (shiftEnd n m d k) n d q X)))

def flags (n m d k : ℕ) (P : DataBank) :=
  markBank (keyEnd n m d k) n m (keyBits m d) (keysBank n m d k P)

theorem pass_ready (hp : Available n m (head m+3) P) (hx : Available n m (Nat.clog 2 d) X)
    (k : ℕ) : Live n (passFee m d k) (passRows n m d k P X) ∧
    let t := n+passFee m d k
    n+2 ≤ t ∧ Available t m (keyBits m d+1) (keysBank n m d k P) ∧
    Available t m (markWidth m) (flags n m d k P) ∧
    Available t m (bits d) (shiftBank (markEnd n m d k) d) ∧
    Available t m (Nat.clog 2 (d+1)) (keepBank (shiftEnd n m d k) d) := by
  have h₁ : n+2 ≤ keyEnd n m d k := by unfold keyEnd keyFee; omega
  have h₂ : keyEnd n m d k ≤ markEnd n m d k := Nat.le_add_right _ _
  have h₃ : markEnd n m d k ≤ shiftEnd n m d k := Nat.le_add_right _ _
  have h₄ : shiftEnd n m d k ≤ n+passFee m d k := by
    unfold passFee shiftEnd markEnd keyEnd
    omega
  have h₂' := h₁.trans h₂
  have h₃' := h₂'.trans h₃
  have hq := keys_before hp d k
  have ha := mark_safe h₁ hq
  have hq' := raiseBank hq h₂
  refine ⟨concat_safe (keys_safe hp hx k) (concat_safe ha.1 (concat_safe
    (shift_safe hq' (raiseBank hx (by omega)))
    (keep_safe h₃' (raiseBank hq' h₃) (raiseBank hx (by omega))))),
    h₃'.trans h₄,raiseBank hq (h₂.trans (h₃.trans h₄)),raiseBank ha.2 (h₃.trans h₄),
    raiseBank (shift_before _ _ _) h₄,?_⟩
  exact raiseBank (keep_before _ _ _) (by unfold passFee shiftEnd markEnd keyEnd; omega)

theorem pass_run {S : Type} [Fintype S] [DecidableEq S] {e : Fin (2*M) ≃ S}
    {rs : Layer S d} {x : S → Fin d} {q : Keys (2*M) d} {o : S → Bool}
    (hl : Level k rs) (hs : Static rs) (hf : fiber e rs k q x)
    (hp : ∀ i : Fin (2*M), Reads v (P i.val) (code (panel e o rs i)))
    (hx : ∀ i : Fin (2*M), Reads v (X i.val) (code (x (e i))))
    (hr : Runs n (passFee (2*M) d k) (passRows n (2*M) d k P X) v) :
    FixedPair v n ∧ (∀ i, Reads v (keysBank n (2*M) d k P i.val) (code (q i))) ∧
    (∀ i, Reads v (flags n (2*M) d k P i.val) (code (QueryScan.marks q i))) ∧
    Carries v (shiftBank (markEnd n (2*M) d k) d) (shifts q (x ∘ e)) ∧
    (∀ i, Reads v (keepBank (shiftEnd n (2*M) d k) d i.val) (code (idleLetter e q x i))) := by
  obtain ⟨hk,ht⟩ := concat_run hr
  obtain ⟨ha,ht⟩ := concat_run ht
  obtain ⟨hh,hi⟩ := concat_run ht
  have hz := firstPair_run (concat_run hk).1
  have hq := keys_run e o rs (x ∘ e) hp hx hk
  rw [show QueryKey.encode e rs k (x ∘ e) = q from hf] at hq
  exact ⟨hz,hq,mark_run q hz hq ha,
    shift_run (x:=q) (y:=x ∘ e) hq (decode_site hf)
      (fun i => (reads_word (fin_numbered (x (e i)))).mp (hx i)) hh,
    keep_run hl hs hf hz hq hx hi⟩

theorem pass_bound (hm : 1 < m) (hk : k ≤ Nat.clog 2 d) :
    passFee m d k ≤ m*(10000*QueryKey.size m d^3+2+(19*bits d+4)+keepCost d) := by
  have h := keys_bound hm hk
  unfold passFee
  rw [shift_count,Nat.mul_add m _ (keepCost d),Nat.mul_add m _ (19*bits d+4),
    Nat.mul_comm m (keepCost d),Nat.mul_comm m (19*bits d+4)]
  have he : (19*bits d+4)*m = (19*bits d+2)*m+2*m := by ring
  omega

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Walk
section

/-! Error composition across physical registers of different widths. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext SmallUniform
open InteractionLayerNext.Order (gather)
open InteractionLayerLength (Amps)
open CircuitPrinter (step)
variable {X J : Type} [Fintype J] {M d a n m p : ℕ} {u v : Σ n, Circuit n}
  {x : Space n} {y : Space m} {z : Space p} {ε δ : ℝ}

def walk (u : Σ k, Circuit k) (x : Space n) (y : Space m) (ε : ℝ) : Prop :=
  ∃ hn : n ≤ u.1, ∃ hm : m ≤ u.1, ‖run u.2 (ReachPad hn x) - ReachPad hm y‖ ≤ ε

theorem walk_pad (h : walk u x y ε) {k : ℕ} (hw : u.1 ≤ k) :
    walk ⟨k,SmallUniform.widen hw u.2⟩ x y ε := by
  obtain ⟨hx,hy,he⟩ := h
  refine ⟨hx.trans hw,hy.trans hw,?_⟩
  change ‖run (SmallUniform.widen hw u.2) (ReachPad (hx.trans hw) x) - ReachPad (hy.trans hw) y‖ ≤ ε
  rw [← ReachPad_comp hx hw,← ReachPad_comp hy hw,SmallUniform.widen_run,
    ← map_sub,LinearIsometry.norm_map]
  exact he

theorem walk_seq {k : ℕ} {c d : Circuit k} (h : walk ⟨k,c⟩ x y ε)
    (g : walk ⟨k,d⟩ y z δ) : walk ⟨k,c++d⟩ x z (ε+δ) := by
  obtain ⟨hx,hy,he⟩ := h
  obtain ⟨_,hz,hg⟩ := g
  refine ⟨hx,hz,?_⟩
  change ‖run (c++d) (ReachPad hx x) - ReachPad hz z‖ ≤ ε+δ
  rw [Model.run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run d (ReachPad hy y)) _).trans (add_le_add ?_ hg)
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact he

theorem walk_chain (h : walk u x y ε) (g : walk v y z δ) :
    walk (chain u v) x z (ε+δ) :=
  walk_seq (walk_pad h (le_max_left _ _)) (walk_pad g (le_max_right _ _))

theorem walk_exact {f : X → Space n} {g : X → Space m}
    (h : PortAction u.2 f g 0) (i : X) :
    walk u (f i) (g i) 0 ∧ ‖f i‖ = ‖g i‖ := by
  obtain ⟨hn,hm,hs⟩ := h
  refine ⟨⟨hn,hm,?_⟩,?_⟩
  · simpa using (hs Unit (fun _ => i) (fun _ => 1)).2
  · simpa using (hs Unit (fun _ => i) (fun _ => 1)).1

theorem walk_conj {f g : X → Space n} {s t : X → Space m}
    (hf : PortAction u.2 f s 0) (hg : PortAction u.2 g t 0) (i : X)
    (h : step v (s i) (t i) ε) :
    step (chain (chain u v) (Slot.undoCall u)) (f i) (g i) ε := by
  have h₁ := (walk_exact (u:=u) hf i).1
  have h₂ := (walk_exact (u:=Slot.undoCall u) hg.symm i).1
  obtain ⟨hv,hs⟩ := h
  have hv' : walk v (s i) (t i) ε := ⟨hv,hv,hs⟩
  have hx := walk_chain (walk_chain h₁ hv') h₂
  rw [zero_add,add_zero] at hx
  obtain ⟨hn,_,he⟩ := hx
  exact ⟨hn,he⟩

theorem wrap_step (τ : J → Bits a) (hd : 1 ≤ d) (f g : X → J → Amps M d) (i : X)
    (h : step v (compactPort τ hd f i) (compactPort τ hd g i) ε) :
    step (wrap M d a v) (pairPort τ hd f i) (pairPort τ hd g i) ε :=
  walk_conj (u:=front a (gather M d)) (v:=v)
    (load_amplitudes τ hd f) (load_amplitudes τ hd g) i h

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Line
section

/-! Relative analytic defects are combined over the direct sum of
lengths in the compact physical layout. An actual table entry is
charged once even for a superposition of all positive lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLength (UnitInput load_dist)
open InteractionLayerShare (FullFamily Positive stacked fullBox_norm collect_mass)
open InteractionLayerLedger (wave wave_norm err)
open QueryPulseThreshold (threshold callExponent)
open PrefixCoordinates (β)
open scoped Classical

variable {X : Type} {U : Family} {N H M d w D a b p s i j : ℕ} {δ ε : ℝ}

theorem packed_relative (hd : 2 ≤ d) (a : X → ℂ) {x y z : FullFamily M d X}
    (he : 0 ≤ ε) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1)
    (h : ∀ k i, ‖y k i - z k i‖ ≤ ε*‖x k i‖) (i : X) :
    ‖packed (by omega : 1 ≤ d) a y i - packed (by omega) a z i‖ ≤ ε := by
  let hd' : 1 ≤ d := by omega
  have ht := (collect_mass a (stacked hd' x) i).trans (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
  rw [one_pow] at ht
  apply (sq_le_sq₀ (norm_nonneg _) he).mp
  rw [packed,packed,compact_dist,load_dist hd,
    ← Fintype.sum_subtype_add_sum_subtype (fun k : Fin (M+1) => 0 < k.val)]
  have hv (k : {k : Fin (M+1) // ¬ 0 < k.val}) :
      ∑ u, ‖amplitudes a y i k.val u - amplitudes a z i k.val u‖^2 = 0 := by
    simp [amplitudes,k.property]
  simp only [hv,Finset.sum_const_zero,add_zero]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg ε) ht)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [stacked,fullBox_norm hd,← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (h k i) 2)
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Fintype.sum_equiv (β k.val.val d).symm _ _ (fun u => ?_))
  simp only [amplitudes,dif_pos k.property,PiLp.sub_apply]

/-- The physical chronological condition. Width and action both
refer to the actual item pulled from the binary table at (r,c,k). -/
def Cells (U : Family) (q i j N p s : ℕ) (hd : 1 ≤ d) (ε : ℝ)
    (a : X → ℂ) (y : ℕ → ℕ → FullFamily M d X) :=
  ∀ r < N^6, ∀ c < iterations N p, ∀ k < bandSize M d,
    let v := U (itemKey q i j r c k)
    let t := c*bandSize M d+k
    v.1 ≤ M*N^s+1 ∧ ∀ x, step v (packed hd a (y r t) x) (packed hd a (y r (t+1)) x) ε

/-- One endpoint between adjacent rows and the internal states of all
bands, including idle cells. This predicate is independent of any gates. -/
def Rows (N p : ℕ) (x z : FullFamily M d X) (f : ℕ → FullFamily M d X)
    (y : ℕ → ℕ → FullFamily M d X) :=
  f 0 = x ∧ f (N^6) = z ∧
  ∀ r < N^6, y r 0 = f r ∧ (∀ k i, ‖f (r+1) k i‖ = ‖f r k i‖) ∧
    ∀ k i, ‖y r (iterations N p * bandSize M d) k i - f (r+1) k i‖ ≤
      err N (1+4) * ‖f r k i‖

theorem row_bound {x z : FullFamily M d X} {f : ℕ → FullFamily M d X}
    {y : ℕ → ℕ → FullFamily M d X} (hd : 2 ≤ d) (a : X → ℂ)
    (h : Rows N p x z f y) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1) :
    ∀ r ≤ N^6, ∀ i, ‖wave (by omega : 1 ≤ d) a (f r) i‖ ≤ 1 := by
  intro r hr i
  induction r with
  | zero => rw [h.1]; exact hx i
  | succ r ih =>
    exact (wave_norm hd a (h.2.2 r hr).2.1 i).trans (ih (by omega))

theorem per_query {x z : FullFamily M d X} {f : ℕ → FullFamily M d X}
    {y : ℕ → ℕ → FullFamily M d X} (hd : 2 ≤ d) (a₀ : X → ℂ)
    (hn : threshold target 1 p ≤ N) (hh : Sufficient N H p)
    (hm : (M:ℝ) ≤ Real.exp N) (hl : (d:ℝ) ≤ Real.exp N) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10*H))
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hr : Rows N p x z f y) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a₀ x i‖ ≤ 1)
    (hc : Cells U (request N M d w D a b) i j N p s (by omega)
      (slotError H M d D δ) a₀ y) (t : X) :
    step (sweep U p s (placeKey (request N M d w D a b) i j))
      (packed (by omega : 1 ≤ d) a₀ x t) (packed (by omega) a₀ z t) (Real.exp (-5*N)) := by
  let hd' : 1 ≤ d := by omega
  have he := slab_run (q:=request N M d w D a b) (i:=i) (j:=j)
    (U:=U) (times:=iterations N p) (groups:=bandSize M d) (rows:=N^6)
    (δ:=err N (1+4)) (ε:=slotError H M d D δ)
    (fun r => packed hd' a₀ (f r) t) (fun r l => packed hd' a₀ (y r l) t) hw
    (fun r h => by rw [(hr.2.2 r h).1])
    (fun r h => packed_relative hd a₀ (by unfold err; positivity)
      (row_bound hd a₀ hr hx r h.le) (hr.2.2 r h).2.2 t)
    (fun r h c g k l => ⟨(hc r h c g k l).1,(hc r h c g k l).2 t⟩)
  rw [hr.1,hr.2.1] at he
  rw [sweep_at]
  obtain ⟨hu,he⟩ := he
  exact ⟨hu,he.trans (total_error hn hh hm hl hD hδ)⟩

variable [Nonempty (Fin d)]

def Grid (U : Family) (N H M d w D a b p s : ℕ) (δ : ℝ)
    [Nonempty (Fin d)] (hd : 1 ≤ d) :=
  ∀ i j, j < pLevel N →
    let z := nodeAngle N a b i j
    (-1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^p) →
    ∀ (x : FullFamily M d (UnitInput M d w)) (c : UnitInput M d w → ℂ),
      (∀ k t, QueryNarrow.Supported w (x k t)) →
      (∀ t, ‖wave hd c x t‖ ≤ 1) →
      ∃ f y, Rows N p x (advance z x) f y ∧
        Cells U (request N M d w D a b) i j N p s hd (slotError H M d D δ) c y

theorem unsigned (hd : 2 ≤ d) (hn : threshold target 1 p ≤ N) (hh : Sufficient N H p)
    (hm : (M:ℝ) ≤ Real.exp N) (hl : (d:ℝ) ≤ Real.exp N) (hD : 0 < D)
    (hδ : δ ≤ Real.exp (-callExponent target 1 10*H))
    (hw : Order.compactSize M d ≤ M*N^s+1) (hg : Grid U N H M d w D a b p s δ (by omega)) :
    Unsigned (sweep U p s) N M d w D a b p (by omega) := by
  intro i j hj z hz x c hx hnrm
  obtain ⟨f,y,hr,hc⟩ := hg i j hj hz x c hx hnrm
  exact per_query hd c hn hh hm hl hD hδ hw hr hnrm hc

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Emission
section

/-! Resource accumulation and action for the explicit binary emitter.
Only the inner table positions depend on the time-degree parameter.
Public interpolation and the port circuit retain their original keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerLength (UnitInput)
open QueryPulseThreshold (threshold pulseDegree)
open InteractionLayerLedger.Comb (band_price)
open InteractionLayerNext.Order (compactSize compactColumn adapter)
open scoped Classical

def degreeAt (p : ℕ) := pulseDegree (1+4+6) 1 p
def amount (p s : ℕ) := (((s+8+2)+degreeAt p+2)+6+2)+3+2
def estimate (p s : ℕ) := amount p s+1

variable {U V : Family} {p s N M d w D a b H G R : ℕ} {δ : ℝ} {lib : Library}

theorem amount_bound (hn : threshold (1+4+6) 1 p ≤ N) (hM : 1 ≤ M)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N) (hp : phaseCeiling ≤ N) (s : ℕ) :
    cost N M d p s (M*N^s) ≤ M*N^amount p s := by
  have hN := (QueryPulseThreshold.base hn).1
  have hn₀ : 0 < N := by omega
  have hk : bandSize M d ≤ N^8 := (size_eq M d).trans_le
    (band_price (A:=(1:ℝ)+4) hn hm hd)
  have ht : iterations N p ≤ N^degreeAt p := le_rfl
  have hr : N^6 ≤ N^6 := le_rfl
  have h₁ := fee_bound (w:=M*N^s) (e:=s) hN hM le_rfl hk le_rfl
  have h₂ := fee_bound hN hM (lift_bound hn₀ (by omega : s ≤ s+8+2)) ht h₁
  have h₃ := fee_bound hN hM (lift_bound hn₀ (by omega : s ≤ s+8+2+degreeAt p+2)) hr h₂
  exact fee_bound (a:=3) (w:=M*N^s) (e:=s+8+2+degreeAt p+2+6+2) hN hM
    (lift_bound hn₀ (by omega)) (visitCount_bound hp) h₃

theorem mounted_bill (hn : threshold (1+4+6) 1 p ≤ N) (hM : 1 ≤ M)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hp : phaseCeiling ≤ N) (hs : 4 ≤ s)
    (hu : Bill V U lib H p N M d w D a b s (M*N^s) (cap M D N s)) :
    ∃ l, Trace V lib H M d D (M*N^estimate p s) (cap M D N (estimate p s))
      (mountedScript adapter U p s (request N M d w D a b)) l := by
  have hN := (QueryPulseThreshold.base hn).1
  have hw := (QueryPulseThreshold.digits hn (by simpa using hd : (d:ℝ) ≤ Real.exp (1*N))).1
  have hc : Nat.clog 2 d ≤ N^2 := by omega
  have hg := Order.gather_bound hM hN hc hs
  have ha : Trace V lib H M d D (M*N^s) (cap M D N s) (adapter (request N M d w D a b)) [] := by
    rw [Order.adapter_request]
    exact Trace.gates _ hg.1 hg.2
  obtain ⟨l,hl⟩ := bill_script hu
  have he := amount_bound hn hM hm hd hp s
  have hr : M*N^s ≤ M*N^amount p s := lift_bound (by omega) (by unfold amount; omega)
  have hq := chain_trace (chain_trace ha hl) ha.dagger
  refine ⟨_,hq.mono ?_ (cap_bound hN (by unfold estimate amount; omega))⟩
  calc
    _ ≤ M*N^amount p s * 3 := by omega
    _ ≤ M*N^amount p s * N := Nat.mul_le_mul_left _ (by omega)
    _ = M*N^estimate p s := by rw [estimate,pow_succ,mul_assoc]

section
variable [Nonempty (Fin d)]

theorem script_action (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : Order.compactSize M d ≤ M*N^s+1)
    (hv : Progress (sweep U p s) N M d w D a b (by omega)) :
    PortAction (script U p s (request N M d w D a b)).2
      (Order.compactColumn (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.compactColumn (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by
  let hd₁ : 1 ≤ d := by omega
  let q := request N M d w D a b
  let f := issue (sweep U p s) q
  let P := fun v : Σ n, Circuit n => PortAction v.2
    (Order.compactColumn (M:=M) (w:=w) hd₁ 1)
    (Order.compactColumn hd₁ (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ)))
  change P (script U p s q)
  have ht : script U p s q = stream (M*N^s) (visitCount N) f := by
    simp only [script,f,q,reqN_request,reqM_request]
  rw [ht]
  refine stream_normalized (v:=M*N^s) (r:=visitCount N) (f:=f) (ε:=Real.exp (-5*N))
    (δ:=Real.exp (-5*N)) hw (Order.compact_norm hd zero_lt_one)
    (Order.compact_norm hd (Real.exp_pos _))
    (point N (by omega) (-((a:ℝ)/b)) (w:=w) (M:=M)) (point_zero _ _ _)
    (point_last (by omega) hd hm hd' hh) ?_ hv (visit_tolerance hn hp)
  intro r
  exact (issue_width U p s N M d w D a b r).le

theorem mounted_run (hn : 4 ≤ N) (hp : phaseCeiling ≤ N) (hd : 2 ≤ d)
    (hm : (M:ℝ) ≤ Real.exp N) (hd' : (d:ℝ) ≤ Real.exp N)
    (hh : -((a:ℝ)/b) ∈ Set.Icc (-1:ℝ) 0)
    (hw : compactSize M d ≤ M*N^s+1)
    (hv : Progress (sweep U p s) N M d w D a b (by omega)) :
    PortAction (mountedScript adapter U p s (request N M d w D a b)).2
      (Order.column (M:=M) (w:=w) (by omega : 1 ≤ d) 1)
      (Order.column (by omega) (Real.exp (-Real.pi*(-((a:ℝ)/b))))) (Real.exp (-(N:ℝ))) := by
  let hd₁ : 1 ≤ d := by omega
  let t := Real.exp (-Real.pi*(-((a:ℝ)/b)))
  have h₁ := (Order.adapter_columns N M w D a b hd₁ 1).1
  have h₂ := (Order.adapter_columns N M w D a b hd₁ t).2
  have he := script_action hn hp hd hm hd' hh hw hv
  have h₃ := chain_action (chain_action h₁ he) h₂
  rw [zero_add,add_zero] at h₃
  exact h₃

end

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Public
section

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

namespace Prepare
open BitCircuit (code)
open NandCompiler (join zeros)
open RegisterBus.Schedule (enabled limit width table)
open InteractionLayerShare (Positive collect FullFamily)
open SmallCycleControl (registers)
open FlagFourier (join_zero)
variable {X : Type}

theorem enough {M : ℕ} (hm : 0 < M) : 0 < Nat.clog 2 (M+1) := by
  by_contra! hn
  have h := Nat.le_pow_clog (by decide : 1 < 2) (M+1)
  rw [Nat.eq_zero_of_le_zero hn,pow_zero] at h
  omega

variable [RegisterBus.Schedule.Timing]
attribute [local irreducible] limit alphabet width RegisterBus.Schedule.table path work

theorem height_eq {z : ℕ} (hm : 0 < limit z) (T : RegisterBus.Clock.Plan) :
    feeder z T = into (limit z) (alphabet z) (path z) (width z) (mask z) T (enough hm) := by
  let B := fun w (hw : 0 < w) =>
    pack (armInput (payload z) w (limit z) (path z) (mask z)) T (limit z) (width z) hw
  have he (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : i = j) : B i hi = B j hj := by
    subst j
    rfl
  exact he _ _ (headSize_pos z) (enough hm) (max_eq_right (enough hm))

def presented (u : ℕ → ℝ) (z : ℕ) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :=
  collect a (RegisterBus.packed hd
    (fun l => Panel.value (limit z) (path z) (mask z) l.val.val)
    (fun r => RegisterBus.Clock.row (table funded u (extend z)) r.2.val.val (width z)) x)

theorem ready_action (u : ℕ → ℝ) (z : ℕ) (hm : 0 < limit z) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :
    PortAction (ready u z).2 (InteractionLayerGeneral.packed hd a x) (presented u z hd a x) 0 := by
  rw [ready,height_eq hm]
  have he : mask z 0 = false := by simp only [mask,RegisterBus.Schedule.enabled_zero,ite_self]
  have ht : RegisterBus.Clock.row (table funded u (extend z)) 0 (width z) = zeros (width z) := by
    exact RegisterBus.Schedule.vacuum u z
  obtain ⟨hi,ho⟩ := fits (limit z) (alphabet z) (path z) (width z) (mask z)
    (table funded u (extend z)) (enough hm)
  exact PortAction.of_exact hi ho (fun i => into_collect hd a x i ht he hi ho)

theorem ready_budget (u : ℕ → ℝ) (z : ℕ)
    (hN : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ work z)
    (hp : Slot.bits 1 ≤ work z)
    (hm : 0 < limit z) (hM : (limit z:ℝ) ≤ Real.exp (work z))
    (hd : (alphabet z:ℝ) ≤ Real.exp (work z)) :
    width z ≤ limit z * work z ^ 10 ∧
    (ready u z).1 ≤ limit z * work z ^ 10 ∧
    (ready u z).2.length ≤ limit z * work z ^ 10 := by
  have hn := (QueryPulseThreshold.base hN).1
  obtain ⟨h₁,h₂⟩ := QueryPulseThreshold.digits hN (by rw [one_mul]; exact hM :
    (limit z:ℝ) ≤ Real.exp (1*work z))
  have h₃ := (QueryPulseThreshold.digits hN (by rw [one_mul]; exact hd :
    (alphabet z:ℝ) ≤ Real.exp (1*work z))).1
  have hw := (Nat.clog_mono_right 2 (by omega :
    limit z+1 ≤ 2*(2*limit z))).trans h₂
  have hl : 1 ≤ work z ^ 2 := Nat.pow_pos (by omega)
  have ht : RegisterBus.Schedule.digits z ≤ work z ^ 2 := by
    rw [RegisterBus.Schedule.digits,Slot.bits_linear,pow_two]
    unfold work
    unfold work at hp
    exact Nat.mul_le_mul_right _ hp
  have hh : width z ≤ 14*work z^2 := by
    unfold width RegisterBus.Clock.header RegisterBus.Clock.span
    omega
  have hb : payload z ≤ 2*limit z*work z^2 :=
    Nat.mul_le_mul_left _ (by omega)
  have hv : headSize z ≤ work z^2 := max_le hl hw
  have he := budget (n:=Nat.clog 2 (limit z)) (a:=program z)
    (T:=table funded u (extend z)) (headSize_pos z) hn hm hb hv h₁ hh
  exact ⟨(pack_floor (program z) (table funded u (extend z)) (headSize_pos z)).trans he.2,he⟩

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Retained Registers Wire
section

/-! One switchable length table on the actual compact word layout. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model CircuitPrinter InteractionLayerNext
open NandCompiler (ket join zeros)
open InteractionLayerShare (Clock Positive widened ordering collect FullFamily)
open AlphabetMask (Pair)
open LabelConversion (Packed)
open SmallCycleControl (off registers)
open InteractionLayerGeneral (packed amplitudes)
open scoped Classical
variable {M d D h : ℕ} {en : Panel.Field} {T Z : RegisterBus.Clock.Plan} {X : Type}

def adapter (M d D h : ℕ) (en : Panel.Field) (T Z : RegisterBus.Clock.Plan) :=
  Choice.router (2*M*Nat.clog 2 d) (Nat.clog 2 (M+1)) M D h en T Z

def pre (M d : ℕ) := 2*M*Nat.clog 2 d + (1+Nat.clog 2 (M+1))
def post (M d h : ℕ) := 1+(registers M + RegisterBus.input h (2*M) d)

theorem bounds (M d D h : ℕ) (en : Panel.Field) (T Z : RegisterBus.Clock.Plan) :
    pre M d ≤ (adapter M d D h en T Z).1 ∧ post M d h ≤ (adapter M d D h en T Z).1 := by
  let t := Panel.cost M (Nat.clog 2 (M+1)) 1
  let b := 2*M*Nat.clog 2 d
  let w := Nat.clog 2 (M+1)
  change b+(1+w) ≤ Prepare.bank b (1+w) (2*M) h (2*M+1) t ∧
    1+((w+1)+((h+2*M)+b)) ≤ Prepare.bank b (1+w) (2*M) h (2*M+1) t
  unfold Prepare.bank Prepare.source Prepare.target
  constructor <;> omega

def line (M d : ℕ) (s : Bool) :=
  Planes.insert (2*M*Nat.clog 2 d) (Nat.clog 2 (M+1)) s

def row (T Z : RegisterBus.Clock.Plan) (s : Bool) (k h : ℕ) :=
  if s then RegisterBus.Clock.row T k h else RegisterBus.Clock.row Z k h

theorem into_word (s : Bool) (hd : 1 ≤ d) (l : Clock M) (u : Pair l.val d)
    (hin : pre M d ≤ (adapter M d D h en T Z).1)
    (hout : post M d h ≤ (adapter M d D h en T Z).1) :
    run (adapter M d D h en T Z).2 (ReachPad hin
      (line M d s (ket (Order.compact hd l u.1 u.2)))) =
      ReachPad hout (RectShift.front (fun _ : Fin 1 => s) (ket (join (off l)
        (RegisterBus.bits (row T Z s l.val h) (Panel.value M D en l.val)
          (widened hd l u ∘ ordering M))))) := by
  have hm : M < 2^(Nat.clog 2 (M+1)) := Nat.le_pow_clog (by decide) (M+1)
  have hi := Nat.le_of_lt_succ l.isLt
  let b := 2*M*Nat.clog 2 d
  let w := Nat.clog 2 (M+1)
  have ho : Prepare.target b (1+w) (2*M) h ≤ (adapter M d D h en T Z).1 := by
    change 1+((w+1)+((h+2*M)+b)) ≤ _ at hout
    unfold Prepare.target
    omega
  rw [line,Order.compact,Planes.insert_ket,RectShift.front_ket,off,RectOne.pair_code,
    RegisterBus.bits,← Prepare.same_row]
  let x : Bits b := BitCircuit.code (Packed.mk (Order.bank hd l u.1 u.2))
  let y : Bits w := BitCircuit.code l
  have hc := Choice.run_router (h:=h) (D:=D) (en:=en) T Z s x y (LabelRankBits.code_fin l)
    hi hm hin ho
  exact hc.trans (regroup _ _ _ _ ho hout)

end FourierSchur.RetainedRegisters.Selection

end
end

-- Circuit Printer Planes Orient
section

/-! Conjugation affects every retained sector including the vacuum.
The inverse reverses the complete physical list at unchanged width. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed plane)
open PhaseLogCalls (Query)
open PhaseLogRetained (scale)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (output before action reflect)
open SchurControl (store energy)
open scoped Classical ComplexConjugate
variable {N M d w a : ℕ} {X J : Type} [Fintype J]
  {τ : J → Bits a} {ε : ℝ} {c : Σ m, Circuit m}

open QuerySegmentsFlags (mirror gate_start family_unitary)
open QuerySegmentsConjugate (bar bar_twice)
open InteractionLayerGeneral (packed_bar reflected undo advance)
open QueryCapacityPack (bar_sum)
open InteractionLayerLedger (bar_slot)

theorem mirror_step (hd : 1 ≤ d) (flag : Bool) (z : J → X → ℂ)
    (x y : J → FullFamily M d X) (v : J → X)
    (h : step c
      (plane τ hd (fun j => reflect flag (z j)) (fun j k i => mirror flag (x j k i)) v)
      (plane τ hd (fun j => reflect flag (z j)) (fun j k i => mirror flag (y j k i)) v) ε) :
    step (if flag then Slot.reflectCall c else c) (plane τ hd z x v) (plane τ hd z y v) ε := by
  cases flag
  · exact h
  · have hr := reflected h
    simp only [plane,store,bar_sum,bar_slot,reflect,mirror,if_true,packed_bar,bar_twice,
      starRingEnd_apply,star_star] at hr ⊢
    exact hr

variable [Nonempty (Fin d)]

def starting (f : J → ℝ) (q : Query) (x : J → FullFamily M d X) (j : J) :=
  before (scale (f j) q) (x j)

def ending (f : J → ℝ) (q : Query) (x : J → FullFamily M d X) (j : J) :=
  action (scale (f j) q) (x j)

theorem orient (hd : 1 ≤ d) (q : Query) (f : J → ℝ) (z : J → X → ℂ)
    (x : J → FullFamily M d X) (v : J → X)
    (h : step c
      (plane τ hd (fun j => reflect q.conjugate (z j)) (starting f q x) v)
      (plane τ hd (fun j => reflect q.conjugate (z j))
        (fun j => advance (q.parameter * f j) (starting f q x j)) v) ε) :
    step (Slot.selectCall c q.conjugate q.inverse)
      (plane τ hd z x v) (plane τ hd z (ending f q x) v) ε := by
  have e : starting f q x = fun j k i => mirror q.conjugate
      (if q.inverse then ending f q x j k i else x j k i) := rfl
  have g : (fun j => advance (q.parameter * f j) (starting f q x j)) =
      fun j k i => mirror q.conjugate
        (if q.inverse then x j k i else ending f q x j k i) := by
    funext j k i
    rw [mul_comm q.parameter]
    exact gate_start (scale (f j) q) _ (family_unitary _ _ _) _
  rw [g,e] at h
  unfold Slot.selectCall
  cases hi : q.inverse
  · simp only [hi,Bool.false_eq_true,if_false] at h
    exact mirror_step hd q.conjugate z x (ending f q x) v h
  · simp only [hi,if_true] at h
    exact undo (mirror_step hd q.conjugate z (ending f q x) x v h)

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Physical Ports
section

/-! The four binary rows of Algorithm 5.2 in the coordinates used by
the gate descriptions. All forward and reverse actions here refer to
the listed circuit itself, including at heights one and two. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Ports
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Rows
open RowRecursionPrice (Change Input changes deformation tolerance delta)
open RowHalvingScale (Bounded)
open TransformReduction (Machine)
open scoped Classical
variable {V T : Machine} {v : Σ n, Circuit n} {lib : Library}
    {t N₀ N e L M u s w D d B R G : ℕ} {hd : 1 ≤ d}
    {H A ε θ δ : ℝ} {l : List ℕ}

def acts (v : Σ n, Circuit n) (M d w : ℕ) (hd : 1 ≤ d) (θ ε : ℝ) : Prop :=
  let n := Order.pairSize M d
  ∃ h : n ≤ v.1, ∀ (I : Type) [Fintype I] (f : I → CutWidthProjection.Inputs M d w)
    (a : I → ℂ),
    let x := ∑ i, a i • Order.column hd 1 (f i)
    let y := ∑ i, a i • Order.column hd θ (f i)
    ‖x‖ = ‖y‖ ∧
    ‖run v.2 (ReachPad h x) - ReachPad h y‖ ≤ ε*‖x‖ ∧
    ‖run (dagger v.2) (ReachPad h y) - ReachPad h x‖ ≤ ε*‖y‖

theorem both {ε' : ℝ} (h : PhysicalAction v M d w θ ε) (he : ε ≤ ε') :
    acts v M d w hd θ ε' := by
  obtain ⟨hw,_,hf⟩ := h hd
  obtain ⟨_,_,hb⟩ := (h hd).symm
  refine ⟨hw,?_⟩
  intro I inst f a
  exact ⟨(hf I f a).1,(hf I f a).2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    (hb I f a).2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem occurrence (hT : Ordered V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ)
    (c : Change) (hc : c ∈ changes L M u s w) :
    ∃ l, Trace V lib N M c.alphabet (s+w) (M*N^e)
        (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (T (key N L M u s w c)) l ∧
      cost T N L M u s w c ≤ M*N^e*(1+R) ∧
      ∀ hd : 1 ≤ c.alphabet, acts (T (key N L M u s w c)) M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L u)) (tolerance A L) := by
  have hl' : (L:ℝ) ≤ N := by
    linarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) L)]
  have hl : L ≤ N := by exact_mod_cast hl'
  obtain ⟨hv,hb,hb'⟩ := Rows.valid h hl hm hs c hc
  obtain ⟨⟨l,ht⟩,hact⟩ :=
    hT N hn M c.alphabet c.limit (s+w) (L^2) (delta L u) lib G R δ hv hb hb' hg hi
  have hg' := ht.length (hi.2.2.1 c.alphabet hv.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1).prices
  refine ⟨l,ht,by rw [cost_eq]; exact hg',fun hd => ?_⟩
  rw [Nat.cast_pow] at hact
  exact both hact (Real.exp_le_exp.mpr (neg_le_neg hA))

def Flow (v : Σ n, Circuit n) (M d w : ℕ) (hd : 1 ≤ d) (θ ε : ℝ) (b : Bool) : Prop :=
  let n := Order.pairSize M d
  ∃ h : n ≤ v.1, ∀ (I : Type) [Fintype I] (f : I → CutWidthProjection.Inputs M d w)
    (a : I → ℂ),
    let x := ∑ i, a i • Order.column hd 1 (f i)
    let y := ∑ i, a i • Order.column hd θ (f i)
    let source := if b then y else x
    let target := if b then x else y
    ‖source‖ = ‖target‖ ∧
    ‖run v.2 (ReachPad h source) - ReachPad h target‖ ≤ ε*‖source‖ ∧
    ‖run (dagger v.2) (ReachPad h target) - ReachPad h source‖ ≤ ε*‖target‖

theorem directed_flow (h : acts v M d w hd θ ε) (b : Bool) :
    Flow (directed v b) M d w hd θ ε b := by
  cases b with
  | false => exact h
  | true =>
    obtain ⟨hp,ha⟩ := h
    refine ⟨hp,?_⟩
    intro I inst f a
    obtain ⟨he,hf,hr⟩ := ha I f a
    simp only [directed,if_true,TMAdjoint.involutive]
    exact ⟨he.symm,hr,hf⟩

def Entry (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D B : ℕ) (H θ ε : ℝ)
    (bills : Change → List ℕ) (c : Change) (v : Σ n, Circuit n) : Prop :=
  Trace V lib N M c.alphabet D B H v (orient c.inverse (bills c)) ∧
  ∀ hd : 1 ≤ c.alphabet, Flow v M c.alphabet c.limit hd θ ε c.inverse

theorem audit (ht : Printed T) (hT : Ordered V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ) :
    let B := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let z := pack N L M u s w
    let cs := changes L M u s w
    let wires := [0,1,2,3].map (fun i => execute T i z)
    (∀ i, Printed (execute T i)) ∧
    (wires.map (fun v => v.2.length)).sum ≤ 4*B*(1+R) ∧
    4 * tolerance A L ≤ Real.exp (-A*L) ∧
    ∃ bills : Change → List ℕ,
      let ledger := cs.flatMap (fun c => orient c.inverse (bills c))
      Bounded (4*B) H ledger ∧ Bounded (4*B) H ledger.reverse ∧
      List.Forall₂ (Entry V lib N M (s+w) B H (Real.exp (-Real.pi*deformation L u))
        (tolerance A L) bills) cs wires := by
  intro B H z cs wires
  choose! bills hb using occurrence hT hn h ha hA hm hs hg hi
  obtain ⟨he,hl⟩ := Rows.aggregate (bills:=bills) (g:=cost T N L M u s w)
    (changes L M u s w) (fun c hc => ⟨(hb c hc).1.bounded,(hb c hc).2.1⟩)
  rw [(RowRecursionPrice.changes_budget h).1] at he hl
  rw [← Nat.mul_assoc] at hl
  refine ⟨execute_printed ht,?_,error_four A h.scale,bills,he,he.flip,?_⟩
  · unfold wires
    rw [List.map_map]
    exact (execute_cost T N L M u s w).trans_le hl
  · let get := fun c : Change => directed (T (key N L M u s w c)) c.inverse
    have aux (xs : List Change) (hx : ∀ c ∈ xs, c ∈ cs) :
        List.Forall₂ (Entry V lib N M (s+w) B H (Real.exp (-Real.pi*deformation L u))
          (tolerance A L) bills) xs (xs.map get) := by
      induction xs with
      | nil => exact .nil
      | cons c xs ih =>
        obtain ⟨ht',_,ha'⟩ := hb c (hx c List.mem_cons_self)
        exact .cons ⟨directed_trace ht' c.inverse,fun hd => directed_flow (ha' hd) c.inverse⟩
          (ih (fun x hy => hx x (List.mem_cons_of_mem c hy)))
    unfold wires z
    rw [execute_eq]
    exact aux cs (fun _ hc => hc)

end FourierSchur.MainPhysical.Ports

end
end

-- Register Loading Read
section

/-! Read the two sorted arms in the physical row-major slot order.
The live mask has one bit per position, even when letters use no bits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open Model OriginalAlphabet NandCompiler
open BitCircuit (code)
open InteractionLayerEvolve (lane)
open RectMark (digits)
variable {n w K N b : ℕ} {A : DataBank} {v : ℕ → Bool}

theorem digits_read {X : ℕ → ℕ} {x : RoutingRecord.Word w} (h : Encodes v w X x.val) :
    Reads v X (digits w x) := by
  intro j
  exact readWord h (Fin.cast (SortedJoin.width_word w).symm j)

theorem hot_read {x : Fin n → Bits w} (h : ∀ i : Fin n, Reads v (A i.val) (x i)) :
    Reads v (interleave w A) ((GridTensorCore.read (Hot.rows n w)).symm x) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w)).surjective i
  change v (interleave w A (l.val+w*j.val)) =
    GridTensorCore.read (Hot.rows n w) ((GridTensorCore.read (Hot.rows n w)).symm x) j l
  rw [Equiv.apply_symm_apply,Nat.add_comm,interleave_position A j.val l.val l.isLt,h j l]

def dual (a K : ℕ) (D : Bool → DataBank) :=
  mixBanks K (fun i => D false (i+K*a)) (fun i => D true (i+K*a))

theorem dual_at (a : Fin N) (D : Bool → DataBank) (l : Fin (K+K)) :
    dual a.val K D l.val = D (lane K l).1 (finProdFinEquiv (a,(lane K l).2)).val := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin K ⊕ Fin K ≃ Fin (K+K)).surjective l
  simp only [lane,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    change mixBanks K _ _ i.val = _
    rw [mixBanks,if_pos i.isLt]
    rfl
  | inr i =>
    change mixBanks K _ _ (K+i.val) = _
    rw [mixBanks,if_neg (Nat.not_lt_of_le (Nat.le_add_right K _)),Nat.add_sub_cancel_left]
    rfl

def maskPort (a K : ℕ) (F : Bool → ℕ → ℕ) :=
  interleave 1 (dual a K (fun c i _ => F c i))

def digitPort (a K b : ℕ) (D : Bool → DataBank) := interleave b (dual a K D)

theorem mask_read (a : Fin N) {F : Bool → ℕ → ℕ} {f : Bool → Fin (N*K) → Bool}
    (h : ∀ c (i : Fin (N*K)), v (F c i.val) = f c i) :
    Reads v (maskPort a.val K F) (masks
      (fun i => f false (finProdFinEquiv (a,i))) (fun i => f true (finProdFinEquiv (a,i)))) := by
  apply hot_read
  intro l i
  rw [dual_at a]
  obtain ⟨r,rfl⟩ := (finSumFinEquiv : Fin K ⊕ Fin K ≃ Fin (K+K)).surjective l
  simp only [lane,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  cases r with
  | inl r =>
    change v (F false _) = join _ _ (left K K r)
    rw [join_left]
    exact h false (finProdFinEquiv (a,r))
  | inr r =>
    change v (F true _) = join _ _ (right K K r)
    rw [join_right]
    exact h true (finProdFinEquiv (a,r))

theorem digit_read (a : Fin N) {D : Bool → DataBank} {f : Bool → Fin (N*K) → RoutingRecord.Word b}
    (h : ∀ c (i : Fin (N*K)), Encodes v b (D c i.val) (f c i).val) :
    Reads v (digitPort a.val K b D)
      ((GridTensorCore.read (Hot.rows (K+K) b)).symm
        (fun l => digits b (f (lane K l).1 (finProdFinEquiv (a,(lane K l).2))))) := by
  apply hot_read
  intro l
  rw [dual_at a]
  exact digits_read (h _ _)

theorem dual_safe {D : Bool → DataBank} (a : Fin N) (h : ∀ c, Available n (N*K) b (D c)) :
    Available n (K+K) b (dual a.val K D) := by
  have hs (c : Bool) : Available n K b (fun i => D c (i+K*a.val)) := by
    intro i hi
    exact h c _ (finProdFinEquiv (a,(⟨i,hi⟩ : Fin K))).isLt
  exact mixBanks_ready (hs false) (hs true)

theorem maskPort_safe {F : Bool → ℕ → ℕ} (a : Fin N) (h : ∀ c, Accepts n (N*K) (F c)) :
    Accepts n ((K+K)*1) (maskPort a.val K F) :=
  interleave_safe (dual_safe (D:=fun c i _ => F c i) a (fun c i hi _ _ => h c i hi))

theorem digitPort_safe {D : Bool → DataBank} (a : Fin N) (h : ∀ c, Available n (N*K) b (D c)) :
    Accepts n ((K+K)*b) (digitPort a.val K b D) :=
  interleave_safe (dual_safe a h)

section
variable {K a b : ℕ → ℕ} {D : ℕ → Bool → DataBank} {F : ℕ → Bool → ℕ → ℕ}

theorem dual_fast (ha : Fast a) (hk : Fast K)
    (hd : ∀ c, BinaryBank (fun q => D q c)) :
    BinaryBank (fun q => dual (a q) (K q) (D q)) := by
  have hs (c : Bool) : BinaryBank (fun q i => D q c (i+K q*a q)) :=
    fun {_} hi => hd c (nplus hi (nprod hk ha))
  intro i hi j hj
  exact mixBanks_fast (B:=fun q i => D q false (i+K q*a q))
    (D:=fun q i => D q true (i+K q*a q)) hk (hs false) (hs true) hi hj

theorem maskPort_fast (ha : Fast a) (hk : Fast K)
    (hf : ∀ c, TableBits (fun q => F q c)) :
    TableBits (fun q => maskPort (a q) (K q) (F q)) :=
  interleave_fast (fast_const 1) (dual_fast (D:=fun q c i _ => F q c i) ha hk
    (fun c {_} hi {_} _ => hf c hi))

theorem digitPort_fast (ha : Fast a) (hk : Fast K) (hb : Fast b)
    (hd : ∀ c, BinaryBank (fun q => D q c)) :
    TableBits (fun q => digitPort (a q) (K q) (b q) (D q)) :=
  interleave_fast hb (dual_fast ha hk hd)

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Cost
section

/-! A common near-linear price for all bucket ranks, arm reads and
inverse gathers. Here s bounds the sum of key and payload widths. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow
open SmallValid (bits)
variable {M N K m k a b s : ℕ}

def sorting (M s : ℕ) :=
  6*M*(2*(1+11*(s+2*bits (6*M+1)+2))*bits (6*M+1)^2)
def price (M s : ℕ) := 2 + sorting M s + (60*(s+1))*(6*M)
def extent (M t : ℕ) := 2*QueryScan.bits (2*M) + 2 + t

theorem sort_rate (hm : 1 < m) (hu : m ≤ 6*M) (hw : a+b ≤ s+bits (6*M+1)+1) :
    stableCost m a b ≤ price M s := by
  have hf : bits m ≤ bits (6*M+1) := Nat.clog_mono_right _ (by omega)
  have hg : bits (m+1) ≤ bits (6*M+1) := Nat.clog_mono_right _ (by omega)
  have h : sortSteps m (packedSize a b m+1) ≤ sorting M s :=
    (sort_limit hm _).trans (Nat.mul_le_mul hu (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (by unfold packedSize; omega)) (Nat.pow_le_pow_left hf 2)))
  unfold stableCost price
  omega

theorem lookup_rate (hm : 1 < m+k) (hu : m+k ≤ 6*M) (hw : a+b ≤ s) :
    lookupCount m k a b ≤ 6*price M s := by
  have hf : bits (m+k+1) ≤ bits (6*M+1) := Nat.clog_mono_right _ (by omega)
  have h₁ := sort_rate (a:=a+1) (b:=b) (s:=s) hm hu (by omega)
  have h₂ := sort_rate (a:=bits (m+k+1)) (b:=reportWidth a b) (s:=s) hm hu
    (by unfold reportWidth; omega)
  have h₃ : 4*reportWidth a b*(m+k) ≤ price M s :=
    (Nat.mul_le_mul (by unfold reportWidth; omega : 4*reportWidth a b ≤ 60*(s+1)) hu).trans
      (Nat.le_add_left _ _)
  have h₄ : exactCost a*(m+k) ≤ price M s :=
    (Nat.mul_le_mul (by unfold exactCost; omega : exactCost a ≤ 60*(s+1)) hu).trans
      (Nat.le_add_left _ _)
  have h₅ : 4*b*k ≤ price M s :=
    (Nat.mul_le_mul (by omega : 4*b ≤ 60*(s+1)) (by omega : k ≤ 6*M)).trans (Nat.le_add_left _ _)
  have h₆ : 4 ≤ price M s := by
    unfold price
    have he' := Nat.mul_le_mul (by omega : 2 ≤ 60*(s+1)) hu
    omega
  unfold lookupCount answerCost historyCost archiveCost recentCost scanCost
  omega

theorem book_rate (hm : 0 < M) (hn : N ≤ 4*M) (hw : 1+QueryScan.bits (2*M)+b ≤ s) :
    bookCount M N b ≤ 7*price M s := by
  have hl := lookup_rate (M:=M) (a:=1+QueryScan.bits (2*M)) (b:=b) (s:=s)
    (m:=2*M) (k:=N) (by omega) (by omega) hw
  have ht : ticketCost (2*M) ≤ price M s := by
    rw [ticket_cost]
    exact (Nat.mul_le_mul (by omega : 51*QueryScan.bits (2*M)+15 ≤ 60*(s+1))
      (by omega : 2*M ≤ 6*M)).trans (Nat.le_add_left _ _)
  unfold bookCount requestCount
  omega

theorem shelf_rate (hm : 0 < M) (hn : N ≤ 4*M) (hk : N*K ≤ 4*M)
    (hw : extent M b ≤ s) :
    shelfCount M N K b ≤ 19*price M s := by
  unfold extent at hw
  have hu := book_rate (b:=QueryScan.bits (2*M)) (s:=s) hm hn (by omega)
  have hs : sendCount M N K b ≤ 6*price M s := by
    apply lookup_rate (by omega) (by omega)
    rw [pick_width]
    omega
  unfold shelfCount indexCount
  omega

theorem gather_rate (hm : 0 < M) (hn : N ≤ 4*M) (hk : N*K ≤ 4*M)
    (hw : extent M b ≤ s) :
    indexCount M N + (pullCount M N K b + pullCount M N K b) ≤ 19*price M s := by
  unfold extent at hw
  have hu := book_rate (b:=QueryScan.bits (2*M)) (s:=s) hm hn (by omega)
  have hs : pullCount M N K b ≤ 6*price M s := by
    apply lookup_rate (by omega) (by omega)
    rw [pick_width]
    omega
  unfold indexCount
  omega

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Return
section

/-! Reconstruct every original alphabet digit from its retained key and
the contents of a signed bucket. The final bit tests both the bucket
and the exact size, excluding false hits and inactive lanes. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.CircuitPrinter.Channel
open SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (markWidth clog_fast bits_fast)
open InteractionLayerRoute (Keys collectRows parts fitsCard owner collect_hit)
open InteractionLayerNext.Slot (payload)
open InteractionLayerUnpack (stripe choose_iff groupAt stripe_at)
open InteractionLayerEvolve (fiber cutBits decode_site)
open QueryScan (marks len)
open QueryCapacity (buckets bucket_spec)
open QueryCutLevel (Level)
open QueryKey (Layer Static idle keyBits bits)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open RegisterLoading (conjunction conj_safe conj_run raiseBank restoreCost restoreWord restoreFlag)
variable {n z K M j p d m : ℕ} {A B X : DataBank} {v : ℕ → Bool}
    {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {x : Sites M → Fin d}
    {q : Keys (2*M) d}

def returnCount (M K j d : ℕ) := restoreCost M K j +
  (noticeCount (2*M) d + (restoreCount (2*M) d + 2*(2*M)))
def returnMid (n M K j d : ℕ) := n+restoreCost M K j+noticeCount (2*M) d
def returnEnd (n M K j d : ℕ) := returnMid n M K j d + restoreCount (2*M) d
def returnBank (n M K j d : ℕ) := restoreBank (returnMid n M K j d) d
def returnFlag (n M K j d i : ℕ) := returnEnd n M K j d + 2*i + 1

def noticeFlag (n d i : ℕ) := testOut (n+2+fee (bits d)*i+diffFee (bits d)) (bits d)
def returnRows (n z M K j d p : ℕ) (A B X : DataBank) (c : Bool) :=
  let t := n+restoreCost M K j
  concatAt (restoreCost M K j) (RegisterLoading.restoreRows n z M K j p A B c)
    (concatAt (noticeCount (2*M) d) (noticeRows t (2*M) d j X)
      (concatAt (restoreCount (2*M) d)
        (restoreRows (returnMid n M K j d) (2*M) d j X (restoreWord n M K j))
        (tile 2 fun i => conjunction (returnEnd n M K j d+2*i)
          (noticeFlag t d i) (restoreFlag n M K j i))))

theorem noticeFlag_before {i : ℕ} (hi : i < m) (n d : ℕ) :
    noticeFlag n d i < n+noticeCount m d := by
  apply (test_before _ _).trans_le
  rw [Nat.add_assoc _ (diffFee _),← fee,Nat.add_assoc _ (_*_),← Nat.mul_succ,
    noticeCount,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem return_safe (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hb : Available n (4*M/K) (InteractionLayerNext.Slot.width p K j) B)
    (hx : Available n (2*M) (keyBits (2*M) d+1) X) (c : Bool) :
    Live n (returnCount M K j d) (returnRows n z M K j d p A B X c) := by
  have hm := Nat.le_add_right n (restoreCost M K j)
  have hu := Nat.le_add_right (n+restoreCost M K j) (noticeCount (2*M) d)
  obtain ⟨hf,hw⟩ := RegisterLoading.restore_before hz ha hb
  refine concat_safe (RegisterLoading.restore_safe hz ha hb c)
    (concat_safe (notice_safe (raiseBank hx hm) j)
      (concat_safe (restore_safe (raiseBank hx (hm.trans hu)) (raiseBank hw hu)) (tile_safe ?_)))
  intro i hi
  have ht := noticeFlag_before hi (n+restoreCost M K j) d
  exact conj_safe (ht.trans_le (by omega)) ((hf _ hi).trans_le (by omega))

theorem return_before (n M K j d : ℕ) :
    Accepts (n+returnCount M K j d) (2*M) (returnFlag n M K j d) ∧
    Available (n+returnCount M K j d) (2*M) (Nat.clog 2 d) (returnBank n M K j d) := by
  constructor
  · intro i hi
    unfold returnFlag returnEnd returnMid returnCount
    omega
  · exact raiseBank (restore_before _ (2*M) d) (by unfold returnCount returnMid; omega)

theorem restored_sum (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (hj : 0 < j) (p : ℕ)
    (s : Bool → ℝ) (i : Fin (2*M)) (c : Bool)
    (hi : (q i).1 ≠ idle d i) (hg : groupAt d q i = (K,j,c)) :
    (collectRows q K (4*M/K) c (stripe p M K hj c (cutBits p s e Prod.fst rs m q x)) i).2.val +
      (parts d q i).2.1.toNat = (x (e i)).val := by
  obtain ⟨hk,hj',hc⟩ : InteractionLayerRoute.box q i = K ∧
      (parts d q i).2.2.toNat - (parts d q i).2.1.toNat = j ∧ (q i).2 = c := by
    simpa only [groupAt,Prod.mk.injEq] using hg
  subst K j c
  obtain ⟨_,hp,a,l,hcard,howner,haddr,he⟩ := InteractionLayerEvolve.recover_site hl hs hx hq i hi
  let b : Fin (4*M/InteractionLayerRoute.box q i) := ⟨_,(InteractionLayerRoute.allotted hq i).2.2⟩
  let u : Fin (InteractionLayerRoute.box q i) := ⟨_,hp⟩
  rw [collect_hit (a:=b) (p:=u) (l:=i) hq (InteractionLayerRoute.allotted hq i).1 le_rfl _ rfl rfl rfl]
  rw [stripe_at p M (InteractionLayerRoute.box q i) hj (q i).2 _ b u]
  have hb : owner q ⟨InteractionLayerRoute.box q i,
      (parts d q i).2.2.toNat - (parts d q i).2.1.toNat,b.val⟩ l := howner
  rw [InteractionLayerEvolve.cutBits_hit p s x hq hl hs hu hj hb haddr hcard,
    InteractionLayerUnpack.extract_code]
  exact he

theorem return_run (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ)
    (hk : K ∈ buckets M) (hj : 0 < j) (hjd : j ≤ d) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (BitCircuit.code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (cutBits p s e Prod.fst rs m q x) ⟨K,j,i.val⟩))
    (hX : ∀ i : Fin (2*M), Reads v (X i.val) (BitCircuit.code (q i))) (c : Bool)
    (hr : Runs n (returnCount M K j d) (returnRows n z M K j d p A B X c) v)
    (i : Fin (2*M)) :
    (v (returnFlag n M K j d i.val) = true ↔ (q i).1 ≠ idle d i ∧ groupAt d q i = (K,j,c)) ∧
    (v (returnFlag n M K j d i.val) = true →
      Reads v (returnBank n M K j d i.val) (BitCircuit.code (x (e i)))) := by
  obtain ⟨h₀,h⟩ := concat_run hr
  obtain ⟨h₁,h⟩ := concat_run h
  obtain ⟨h₂,h₃⟩ := concat_run h
  obtain ⟨hf,hy⟩ := RegisterLoading.restore_run e rs m q x s hk hj hz ha hb c h₀ i
  obtain ⟨hc,hL,hU⟩ := key_reads i (hX i) (decode_site hx i)
  obtain ⟨hz',ht⟩ := concat_run h₁
  have hn := checks_run (firstPair_run hz') (parts d q i) hc hL hU hjd (tile_run ht i.val i.isLt)
  have he := conj_run (tile_run h₃ i.val i.isLt)
  have hh : v (returnFlag n M K j d i.val) = true ↔
      (q i).1 ≠ idle d i ∧ groupAt d q i = (K,j,c) := by
    erw [he,hn,hf]
    exact choose_iff hl hs hx hq hk hjd c i _
  refine ⟨hh,fun h => ?_⟩
  obtain ⟨hi,hg⟩ := hh.mp h
  have hs' := restored_sum hl hs hx hq hu hj p s i c hi hg
  let y := (collectRows q K (4*M/K) c (stripe p M K hj c (cutBits p s e Prod.fst rs m q x)) i).2
  have hy' : Stores v (restoreWord n M K j i.val) (BitVec.ofNat (Nat.clog 2 j) y.val) := by
    rw [stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt y.isLt]
    exact hy
  obtain ⟨hz'',ht'⟩ := concat_run h₂
  have hp := zeroHigh_stores (firstPair_run hz'') hy' (bits d)
  have hv := stores_nat.mp (sum_run hp hL (tile_run ht' i.val i.isLt))
  have hbound := QueryKey.capacity d
  have hletter := (x (e i)).isLt
  change y.val + (parts d q i).2.1.toNat = (x (e i)).val at hs'
  rw [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt y.isLt,
    Nat.mod_eq_of_lt (by omega : y.val < 2^bits d),hs',
    Nat.mod_eq_of_lt (by omega : (x (e i)).val < 2^bits d)] at hv
  apply (reads_word (fin_numbered _)).mpr
  exact fun k hk => hv k (by change k < Nat.clog 2 d at hk; unfold bits; omega)

end FourierSchur.CircuitPrinter.Channel

end
end

-- Ordering Inverse Read
section

/-! Read physical letters for a full-alphabet turn, with no assumption
that the time, its sign or the choice of blank is fixed by the address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
open scoped Classical
namespace FourierSchur.OrderingInverse
open Model SmallUniform RegisterLoading
open BitCircuit (code)
open QueryScan (marks Input len)
open QueryCapacity (buckets bucket_spec)
open InteractionLayerRoute (Loaded fullBits owner fullBits_hit timeCtrl)
open InteractionLayerNext.Slot (payload payload_at code₀)
open InteractionLayerReturn (stripe probe arm probe_hit probe_miss)
open InteractionLayerLayout (off firstWord idle_code)
open InteractionLayerEvolve (lane word)
variable {S : Type} {n z M K p d w : ℕ} {v : ℕ → Bool} {A B : DataBank}
    {q : Input (2*M) w}

theorem full_slot (hq : ∀ i, len q i ≤ M) (p : ℕ) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d) (K j : ℕ) :
    ∃ y : Loaded p K d, fullBits p s q e blank neg x ⟨K,d,j⟩ = code y := by
  by_cases h : ∃ i, owner q ⟨K,d,j⟩ i
  · exact ⟨(timeCtrl p s q h.choose K neg,word q h.choose e K blank x),
      fullBits_hit _ _ _ _ _ _ hq h.choose_spec⟩
  · have hd : 0 < d := Nat.zero_lt_of_lt blank.isLt
    refine ⟨(off p K,firstWord K hd),?_⟩
    rw [fullBits,dif_neg h,idle_code]

theorem turn_read (hq : ∀ i, len q i ≤ M) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d)
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (fullBits p s q e blank neg x) ⟨K,d,i.val⟩)) (c : Bool) :
    Carries v (stripePort p K d B c) (stripe M d K c (fullBits p s q e blank neg x)) := by
  intro i l hl
  let a := (finProdFinEquiv : Fin (4*M/K) × Fin K ≃ Fin (4*M/K*K)).symm i
  let u := (lane K).symm (c,a.2)
  obtain ⟨y,hy⟩ := full_slot hq p s e blank neg x K a.1.val
  have ht : Reads v (B a.1.val) (code₀ y) := by
    rw [← payload_at (fullBits p s q e blank neg x) ⟨K,d,a.1.val⟩ y hy]
    exact hb a.1
  change v (stripePort p K d B c i.val l) =
    (InteractionLayerReturn.payload p K d u (fullBits p s q e blank neg x ⟨K,d,a.1.val⟩)).val.testBit l
  rw [hy,InteractionLayerReturn.payload_code,stripePort,
    show stripeLane K c (i.val%K) = u.val from stripe_index c a.2]
  exact stripe_cell ht u hl

theorem turn_one (hq : ∀ i, len q i ≤ M) (s : Bool → ℝ)
    (e : Fin (2*M) ≃ S) (blank : Fin d) (neg : Fin (2*M) → Bool) (x : S → Fin d)
    (hk : K ∈ buckets M) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hb : ∀ i : Fin (4*M/K), Reads v (B i.val)
      (payload (fullBits p s q e blank neg x) ⟨K,d,i.val⟩)) (c : Bool)
    (hr : Runs n (restoreCost M K d) (restoreRows n z M K d p A B c) v) (i : Fin (2*M)) :
    (v (restoreFlag n M K d i.val) = true ↔ arm q i = (K,c)) ∧
      (v (restoreFlag n M K d i.val) = true → Reads v (restoreWord n M K d i.val) (code (x (e i)))) := by
  obtain ⟨ht,hf⟩ := concat_run hr
  have h := index_run q hk (Nat.div_le_self (4*M) K) hz ha ht
  have hh := pull_run q hz ((bucket_spec hk).1.trans (by omega)) ha h c _
    (turn_read hq s e blank neg x hb c) hf i
  change v (restoreFlag n M K d i.val) =
      (probe d q (fullBits p s q e blank neg x) (K,c) i).1 ∧
    Encodes v (Nat.clog 2 d) (restoreWord n M K d i.val)
      (probe d q (fullBits p s q e blank neg x) (K,c) i).2.val at hh
  by_cases he : arm q i = (K,c)
  · have hh' := probe_hit hq p s e blank neg x i
    rw [he] at hh'
    rw [hh'] at hh
    exact ⟨iff_of_true hh.1 he,fun _ => (reads_word (fin_numbered _)).mpr hh.2⟩
  · rw [probe_miss hq d _ hk he] at hh
    simp [hh.1,he]

end FourierSchur.OrderingInverse

end
end

-- Register Loading Pass TM
section

/-! Random access to the site pass, without expanding its table. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryKey (keyBits)
open CircuitPrinter.Channel
variable {n m d k : ℕ → ℕ} {P X : ℕ → DataBank}

theorem passFee_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => passFee (m q) (d q) (k q)) :=
  nplus (keyFee_fast hm hd hk) (nplus (markCount_fast hm (keyBits_fast hm hd))
    (nplus (shiftCount_fast hm hd) (nprod (keepCost_fast hd) hm)))

theorem keyEnd_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => keyEnd (n q) (m q) (d q) (k q)) :=
  nplus hn (keyFee_fast hm hd hk)

theorem markEnd_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => markEnd (n q) (m q) (d q) (k q)) :=
  nplus (keyEnd_fast hn hm hd hk) (markCount_fast hm (keyBits_fast hm hd))

theorem shiftEnd_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => shiftEnd (n q) (m q) (d q) (k q)) :=
  nplus (markEnd_fast hn hm hd hk) (shiftCount_fast hm hd)

theorem flags_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hp : BinaryBank P) :
    BinaryBank (fun q => flags (n q) (m q) (d q) (k q) (P q)) := by
  intro i hi j hj
  exact markBank_fast (keyEnd_fast hn hm hd hk) hn hm (keyBits_fast hm hd)
    (keysBank_fast hn hm hd hk hp) hi hj

theorem passRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hp : BinaryBank P) (hx : BinaryBank X) :
    TableRows (fun q => passRows (n q) (m q) (d q) (k q) (P q) (X q)) := by
  have hq : BinaryBank (fun q => keysBank (n q) (m q) (d q) (k q) (P q)) :=
    keysBank_fast hn hm hd hk hp
  have hw := keyBits_fast hm hd
  intro i hi
  refine concat_fast (keyFee_fast hm hd hk) (keysRows_fast hn hm hd hk hp hx) ?_ hi
  intro j hj
  refine concat_fast (markCount_fast hm hw)
    (markRows_fast (keyEnd_fast hn hm hd hk) hn hm hw hq) ?_ hj
  intro l hl
  exact concat_fast (shiftCount_fast hm hd) (shiftRows_fast (markEnd_fast hn hm hd hk) hm hd hq hx)
    (keepRows_fast (shiftEnd_fast hn hm hd hk) hn hd hq hx) hl

end FourierSchur.RegisterLoading.Site

end
end

-- Main Physical Raw
section

/-! Conversion of arbitrary width-supported amplitudes from the two
ordered word registers, preserving the stored binary clock. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open InteractionLayerLength (Amps)
open CircuitPrinter (step)
open CircuitPrinter.Planes (original register)
open SchurControl (store)
open InteractionLayerGeneral (amplitudes packed)
variable {N M d D B w a n m k : ℕ} {v : Σ n, Circuit n}
    {J : Type} [Fintype J] {τ : J → Bits a} {ε : ℝ}

def weights (x : Raw J M d) (f : J → ℝ) (_ : Unit) (j : J) : Amps M d :=
  amplitudes (fun _ : Unit => x.1 j) (original x f j) ()

def ordered (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f : J → ℝ) :=
  pairPort τ hd (weights x f) ()

theorem gather_norm (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f : J → ℝ) :
    ‖ordered τ hd x f‖ = ‖register τ hd x f‖ :=
  (walk_exact (u:=front a (Order.gather M d))
    (load_amplitudes τ hd (weights x f)) ()).2

theorem spin_norm (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f : J → ℝ) (k : ℕ) :
    ‖register (fun j => τ j ∘ spin a k) hd x f‖ = ‖ordered τ hd x f‖ := by
  have he := congrArg (fun z => ‖z‖) (store_perm (spin a k) τ
    (fun j => Order.compactLoad hd (weights x f () j)))
  rw [LinearIsometryEquiv.norm_map] at he
  exact he.trans (gather_norm τ hd x f).symm

theorem arrange (τ : J → Bits a) (hd : 1 ≤ d) (x : Raw J M d) (f g : J → ℝ) (k : ℕ)
    (h : let ρ := fun j => τ j ∘ spin a k
         step v (register ρ hd x f) (register ρ hd x g) ε) :
    step (wrap M d a (rotor a k v)) (ordered τ hd x f) (ordered τ hd x g) ε := by
  have he := rotor_step (v:=v) (ε:=ε) τ k
    (fun j => Order.compactLoad hd (weights x f () j))
    (fun j => Order.compactLoad hd (weights x g () j)) h
  exact wrap_step (v:=rotor a k v) τ hd (weights x f) (weights x g) () he

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Fire
section

/-! A physical item has one clock value and one enable predicate.
Conversion from the indexed pulse trajectory preserves those choices
at every positive input length. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLedger (wave wave_norm)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open InteractionLayerShare (FullFamily Positive)
open RegisterBus (Fired)
open RegisterBus.Schedule (Timing lanes active prec Track)
open scoped Classical

variable [Timing] {X : Type} {U : Family} {N M d w D p s i j q r : ℕ} {ε z : ℝ}

theorem trace_norm {u : ℕ → ℕ → ℝ} {f : ℕ → FullFamily M d X}
    (h : RegisterBus.Schedule.Trace N M d D w r u f)
    {t : ℕ} (ht : t ≤ iterations N Timing.power * lanes M d) (k : Positive M) (x : X) :
    ‖f t k x‖ = ‖f 0 k x‖ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : 0 < lanes M d := (size_pos M d).trans_eq (size_eq M d)
    have hc : t / lanes M d < iterations N Timing.power := (Nat.div_lt_iff_lt_mul hn).mpr ht
    have hs := (h _ hc ⟨t % lanes M d,Nat.mod_lt _ hn⟩ k).norm x
    have he : t / lanes M d * lanes M d + t % lanes M d = t := by
      rw [Nat.mul_comm,Nat.div_add_mod]
    dsimp only at hs
    rw [he] at hs
    exact hs.trans (ih (by omega))

def UnitStep (U : Family) (q i j N M w D s : ℕ) (hd : 1 ≤ d)
    (ε : ℝ) (u : ℕ → ℕ → ℕ → ℝ) (X : Type) : Prop :=
  ∀ r < N^6, ∀ c < iterations N Timing.power, ∀ b : Fin (lanes M d),
    ∀ x y : FullFamily M d X, ∀ a : X → ℂ,
      (∀ k, Fired D w (prec N) ((enumerate M d).symm b)
        (active N M d r c b.val k.val.val) (u r c b.val) (x k) (y k)) →
      (∀ t, ‖wave hd a x t‖ ≤ 1) →
      let v := U (itemKey q i j r c b.val)
      v.1 ≤ M*N^s+1 ∧ ∀ t, step v (packed hd a x t) (packed hd a y t) ε

theorem execute_track {u : ℕ → ℕ → ℕ → ℝ} {x y : FullFamily M d X}
    (hd : 2 ≤ d) (a : X → ℂ) (hx : ∀ t, ‖wave (by omega : 1 ≤ d) a x t‖ ≤ 1)
    (h : Track N M d D w z u x y)
    (hu : UnitStep (d:=d) U q i j N M w D s (by omega) ε u X) :
    ∃ f g, Rows N Timing.power x y f g ∧ Cells (d:=d) U q i j N Timing.power s (by omega) ε a g := by
  obtain ⟨_,f,g,hstart,hend,hrow⟩ := h
  have hsize : bandSize M d = lanes M d := size_eq M d
  have hr : Rows N Timing.power x y f g := by
    refine ⟨hstart,hend,?_⟩
    intro r h
    obtain ⟨h₀,_,he,hn⟩ := hrow r h
    rw [hsize]
    exact ⟨h₀,hn,he⟩
  refine ⟨f,g,hr,?_⟩
  intro r h c hc l hl
  rw [hsize] at hl
  obtain ⟨hh,ht,_⟩ := hrow r h
  have hp : c*lanes M d+l ≤ iterations N Timing.power*lanes M d := by
    have hq := Nat.mul_le_mul_right (lanes M d) hc
    rw [Nat.succ_mul] at hq
    omega
  have hv : ∀ k t, ‖g r (c*lanes M d+l) k t‖ = ‖f r k t‖ := by
    intro k t
    exact (trace_norm ht hp k t).trans (by rw [hh])
  have hw := hu r h c hc ⟨l,hl⟩ _ _ a (ht c hc ⟨l,hl⟩)
    (fun t => (wave_norm hd a hv t).trans (row_bound hd a hr hx r h.le t))
  dsimp only
  rw [hsize]
  exact hw

end FourierSchur.InteractionLayerGeneral

end
end

-- Row Recursion Print Planes Bound
section

/-! Add squared sector errors over the length and clock registers.
The input mass is spent just once, including the leftover vacuum mass. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open SchurControl (store energy)
open InteractionLayerLedger (wave_norm)
open InteractionLayerShare (FullFamily Positive stacked fullBox_norm collect_mass)
open InteractionLayerLength (load_dist)
open PrefixCoordinates (β)
open scoped Classical

variable {J X : Type} {a M d : ℕ} {ε : ℝ}

theorem packed_relative_sq (hd : 2 ≤ d) (c : X → ℂ) {x y z : FullFamily M d X}
    (h : ∀ k i, ‖y k i - z k i‖ ≤ ε * ‖x k i‖) (i : X) :
    ‖packed (by omega : 1 ≤ d) c y i - packed (by omega) c z i‖^2 ≤
      ε^2 * ‖packed (by omega) c x i‖^2 := by
  let hd' : 1 ≤ d := by omega
  rw [packed_norm hd' c x i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (collect_mass c (stacked hd' x) i)
    (sq_nonneg ε))
  rw [packed,packed,compact_dist,load_dist hd,
    ← Fintype.sum_subtype_add_sum_subtype (fun k : Fin (M+1) => 0 < k.val)]
  have hv (k : {k : Fin (M+1) // ¬ 0 < k.val}) :
      ∑ u, ‖amplitudes c y i k.val u - amplitudes c z i k.val u‖^2 = 0 := by
    simp [amplitudes,k.property]
  simp only [hv,Finset.sum_const_zero,add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [stacked,fullBox_norm hd,← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (h k i) 2)
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Fintype.sum_equiv (β k.val.val d).symm _ _ (fun u => ?_))
  simp only [amplitudes,dif_pos k.property,PiLp.sub_apply]

variable [Fintype J] {τ : J → Bits a} {x y z : J → FullFamily M d X}

theorem plane_norm_le (ht : Function.Injective τ) (hd : 2 ≤ d) (c : J → X → ℂ) (v : J → X)
    (h : ∀ j k i, ‖y j k i‖ = ‖x j k i‖) :
    ‖plane τ (by omega : 1 ≤ d) c y v‖ ≤ ‖plane τ (by omega) c x v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane,plane,energy τ ht,energy τ ht]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [packed_norm,packed_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (wave_norm hd (c j) (h j) (v j)) 2

theorem plane_relative (ht : Function.Injective τ) (hd : 2 ≤ d) (c : J → X → ℂ) (v : J → X)
    (he : 0 ≤ ε) (hx : ‖plane τ (by omega : 1 ≤ d) c x v‖ ≤ 1)
    (h : ∀ j k i, ‖y j k i - z j k i‖ ≤ ε * ‖x j k i‖) :
    ‖plane τ (by omega : 1 ≤ d) c y v - plane τ (by omega) c z v‖ ≤ ε := by
  let hd' : 1 ≤ d := by omega
  have eq : plane τ hd' c y v - plane τ hd' c z v =
      store τ (fun j => packed hd' (c j) (y j) (v j) - packed hd' (c j) (z j) (v j)) := by
    simp only [plane,store,map_sub,Finset.sum_sub_distrib]
  apply (sq_le_sq₀ (norm_nonneg _) he).mp
  rw [eq,energy τ ht]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [one_pow,plane,energy τ ht] at hh
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg ε) hh)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => packed_relative_sq hd (c j) (h j) (v j)

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Planes Rate
section

/-! For any fixed clock degree and address length budget, the
polynomial number of bit visits fits in one extra exponential factor. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open InteractionLayerGeneral (total_error degreeAt iterations slotError)
open InteractionLayerLedger (err)
open QueryPhysical (Library)
variable {V : Family} {lib : Library} {δ : ℝ}
    {N M d D w G R r c j k α β a t p : ℕ}

def perPlane (N M d D a : ℕ) (δ : ℝ) :=
  (a:ℝ)*(2*slotError N M d D δ)

def defect (N M d D a p : ℕ) (δ : ℝ) :=
  (N:ℝ)^6 * (iterations N p * (bandSize M d * perPlane N M d D a δ) + err N (1+4))

def precision (p t : ℕ) := (2*(3+(degreeAt p+t+1)))^2

theorem relative_bill {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hN : 4 ≤ N) (ha : a ≤ N^t) :
    iterations N p * ((a:ℝ)*(2*x)) + y ≤
      (N:ℝ)^(degreeAt p+t+1) * (y + iterations N 10 * x) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hi : 1 ≤ (iterations N 10:ℝ) := by
    exact_mod_cast (Nat.pow_pos (by omega : 0 < N) : 1 ≤ N^degreeAt 10)
  have hh : (a:ℝ) ≤ (N:ℝ)^t := by exact_mod_cast ha
  have h₁ : (iterations N p:ℝ)*(a:ℝ)*2 ≤ (N:ℝ)^(degreeAt p+t+1) := by
    rw [pow_succ,pow_add]
    have he : (iterations N p:ℝ) = (N:ℝ)^degreeAt p := Nat.cast_pow _ _
    rw [he]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity))
      (by exact_mod_cast (by omega : 2 ≤ N)) (by norm_num) (by positivity)
  rw [mul_add,add_comm (_*y)]
  refine add_le_add ?_ (le_mul_of_one_le_left hy (one_le_pow₀ hn))
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul h₁ (le_mul_of_one_le_left hx hi) hx (by positivity)

theorem defect_bound (hi : Installed V lib N M D G R δ)
    (hN : phaseCeiling ≤ N) (hh : precision p t ≤ N) (ha : a ≤ N^t)
    (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hd₁ : 1 ≤ d) (hD : d ≤ D) :
    visitCount N * defect N M d D a p δ + Real.exp (-5*N) ≤ Real.exp (-3*N) := by
  have hn := (QueryPulseThreshold.base hi.1).1
  have hδ := (hi.2.2.1 d hd₁ hD).tolerance
  have hx : 0 ≤ slotError N M d D δ := by unfold slotError QueryPhysical.roundoff; positivity
  have hy : 0 ≤ err N (1+4) := by unfold err; positivity
  have hr := relative_bill (p:=p) (mul_nonneg (Nat.cast_nonneg (bandSize M d)) hx) hy hn ha
  have he := total_error (r:=10) hi.1 (Or.inl ⟨rfl,rfl⟩) hm hd (hd₁.trans hD) hi.2.1
  rw [Nat.cast_pow] at he
  have hd' : defect N M d D a p δ ≤ (N:ℝ)^(degreeAt p+t+1) * Real.exp (-5*N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    rw [mul_left_comm _ ((N:ℝ)^6)]
    unfold defect
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold perPlane
    rw [mul_left_comm (bandSize M d:ℝ) (a:ℝ),mul_left_comm (bandSize M d:ℝ) 2]
    exact hr
  have hc : (visitCount N:ℝ) ≤ (N:ℝ)^3 := by exact_mod_cast visitCount_bound hN
  have hk : 0 ≤ defect N M d D a p δ := by unfold defect perPlane; positivity
  have hf : visitCount N * defect N M d D a p δ ≤ Real.exp (-4*N) := by
    refine (mul_le_mul hc hd' hk (by positivity)).trans ?_
    rw [← mul_assoc,← pow_add]
    refine (mul_le_mul_of_nonneg_right (PaddedTime.power_exp (e:=3+(degreeAt p+t+1)) (by omega : 1 ≤ N) hh)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hg : Real.exp (-5*(N:ℝ)) ≤ Real.exp (-4*N) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  refine (add_le_add hf hg).trans ?_
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  rw [← two_mul,show -3*(N:ℝ) = N + -4*N by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (N:ℝ)]) (by positivity)

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Deploy
section

/-! The two clocks appear in distinct places on the tape. Every phase
node is computed at the analytic precision. Every slot has the larger
device precision. Only the explicit ordered circuit is printed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open MainPhysical (PhysicalAction interpret inModel inModel_trace inModel_acts)
open QueryPulseThreshold (threshold)
open InteractionLayerNext.Order (adapter)
open EffectiveLibraryBits (Fast fast_const)
open scoped Classical

variable {V U : Family} {lib : Library} {A C p δ : ℝ}
  {N H M d w D a b G R s r L : ℕ}

def keyAt (A C : ℝ) (q : ℕ) :=
  request (analytic A (sizeRate C) (reqN q)) (reqM q) (reqd q) (reqw q) (reqD q)
    (reqa q) (reqb q)

def machineAt (A C p : ℝ) (s : ℕ) (U : Family) (q : ℕ) :=
  emitter adapter U ⌈p⌉₊ s (keyAt A C q)

theorem keyAt_fast (A C : ℝ) : Fast (keyAt A C) :=
  request_fast (SmallUniform.nprod (fast_const (dilation A (sizeRate C))) reqN_fast)
    reqM_fast reqd_fast reqw_fast reqD_fast reqa_fast reqb_fast

theorem printed (hu : Printed U) (A C p : ℝ) (s : ℕ) :
    Printed (machineAt A C p s U) :=
  (emitter_printed Order.adapter_printed hu ⌈p⌉₊ s).reindex (keyAt_fast A C)

theorem on_request (A C p : ℝ) (s : ℕ) (U : Family) (L M d w D a b : ℕ) :
    machineAt A C p s U (request L M d w D a b) =
      emitter adapter U ⌈p⌉₊ s (request (analytic A (sizeRate C) L) M d w D a b) := by
  simp only [machineAt,keyAt,reqN_request,reqM_request,reqd_request,reqw_request,reqD_request,
    reqa_request,reqb_request]

def SlotTable (V U : Family) (lib : Library) (N H M d w D a b r s : ℕ)
    (δ : ℝ) (hd : 1 ≤ d) [Nonempty (Fin d)] : Prop :=
  Bill V U lib H r N M d w D a b s (M*N^s) (cap M D N s) ∧
    Grid U N H M d w D a b r s δ hd

/-- Ordered action and both transcripts of the circuit returned by the
printer. Digit addresses at all orientations refer to the same table. -/
theorem ordered (hn : threshold target 1 r ≤ N) (hp : phaseCeiling ≤ N) (hs : 4 ≤ s)
    (hh : Sufficient N H r) (hd : 1 ≤ d) (hj : d ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hz : let z := -((a:ℝ)/b); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^r)
    (avail : 0 < M → 2 ≤ d → 0 < a → ∀ [Nonempty (Fin d)],
      Installed V lib H M D G R δ ∧ SlotTable V U lib N H M d w D a b r s δ hd) :
    let v := emitter adapter U r s (request N M d w D a b)
    (∃ l, Trace V lib H M d D (M*N^estimate r s) (cap M D N (estimate r s)) v l) ∧
      PhysicalAction v M d w (Real.exp (-Real.pi*(-((a:ℝ)/b)))) (Real.exp (-(N:ℝ))) := by
  have hN := (QueryPulseThreshold.base hn).1
  have he := (Nat.cast_le.mpr hj).trans hD
  have hw := (QueryPulseThreshold.digits hn (by simpa using he : (d:ℝ) ≤ Real.exp (1*N))).1
  have hc : Nat.clog 2 d ≤ N^2 := by omega
  dsimp only [emitter]
  by_cases idle' : M = 0 ∨ d = 1 ∨ a = 0
  · rw [dispatch_idle _ idle',idle_request]
    have hh' := idle_layer V lib N M d w D a b R (estimate r s)
      (by unfold estimate amount; omega) hN hc idle'
    refine ⟨⟨[],idle_trace hh'.1.1⟩,fun hx => ?_⟩
    exact (Order.acts_iff (Order.pairSize_eq M d).le []).mp (hh'.2.2 hx).1
  have hm' : 0 < M := by omega
  have hd' : 2 ≤ d := by omega
  have ha : 0 < a := by omega
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨hi,hb,hg⟩ := avail hm' hd' ha
  rw [dispatch_live _ hm' hd' ha]
  have hsize := (Order.gather_right M d).trans ((Order.gather_bound hm' hN hc hs).1.trans
    (Nat.le_succ _))
  have hfor := unsigned hd' hn hh hm he (hd.trans hj) hi.2.1 hsize hg
  have hrun := progress (by omega) hd' hz hfor
  exact ⟨mounted_bill hn hm' hm he hp hs hb,
    fun _ => mounted_run hN hp hd' hm he ⟨hz.1,hz.2.1⟩ hsize hrun⟩

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Register
section

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

namespace Prepare.Wide
open BitCircuit (code)
open NandCompiler (join zeros)
open RegisterBus.Schedule (Timing enabled limit registerWidth slots deviceTable steps active least)
open InteractionLayerShare (Positive collect FullFamily)
open SmallCycleControl (registers)
open FlagFourier (join_zero)
variable {X : Type}

variable [Timing] (L : ℕ)
attribute [local irreducible] limit alphabet registerWidth deviceTable path work

theorem height_eq {z : ℕ} (hm : 0 < limit z) (T : RegisterBus.Clock.Plan) :
    feeder L z T = into (limit z) (alphabet z) (path z) (registerWidth L z) (mask z) T (enough hm) := by
  let B := fun w (hw : 0 < w) =>
    pack (armInput (payload z) w (limit z) (path z) (mask z)) T (limit z) (registerWidth L z) hw
  have he (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : i = j) : B i hi = B j hj := by
    subst j
    rfl
  exact he _ _ (headSize_pos z) (enough hm) (max_eq_right (enough hm))

def presented (u : ℕ → ℝ) (z : ℕ) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :=
  collect a (RegisterBus.packed hd
    (fun l => Panel.value (limit z) (path z) (mask z) l.val.val)
    (fun r => RegisterBus.Clock.row (deviceTable L funded u (extend z)) r.2.val.val (registerWidth L z)) x)

theorem ready_action (u : ℕ → ℝ) (z : ℕ) (hm : 0 < limit z) (hd : 1 ≤ alphabet z)
    (a : X → ℂ) (x : FullFamily (limit z) (alphabet z) X) :
    PortAction (ready L u z).2 (InteractionLayerGeneral.packed hd a x) (presented L u z hd a x) 0 := by
  rw [ready,height_eq L hm]
  have he : mask z 0 = false := by simp only [mask,RegisterBus.Schedule.enabled_zero,ite_self]
  have ht : RegisterBus.Clock.row (deviceTable L funded u (extend z)) 0 (registerWidth L z) = zeros (registerWidth L z) := by
    exact RegisterBus.Schedule.device_vacuum L u z
  obtain ⟨hi,ho⟩ := fits (limit z) (alphabet z) (path z) (registerWidth L z) (mask z)
    (deviceTable L funded u (extend z)) (enough hm)
  exact PortAction.of_exact hi ho (fun i => into_collect hd a x i ht he hi ho)

theorem ready_budget (u : ℕ → ℝ) (z : ℕ)
    (hN : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 Timing.power ≤ work z)
    (hp : Slot.bits 1 * L ≤ work z)
    (hm : 0 < limit z) (hM : (limit z:ℝ) ≤ Real.exp (work z))
    (hd : (alphabet z:ℝ) ≤ Real.exp (work z)) :
    registerWidth L z ≤ limit z * work z ^ 10 ∧
    (ready L u z).1 ≤ limit z * work z ^ 10 ∧
    (ready L u z).2.length ≤ limit z * work z ^ 10 := by
  have hn := (QueryPulseThreshold.base hN).1
  obtain ⟨h₁,h₂⟩ := QueryPulseThreshold.digits hN (by rw [one_mul]; exact hM :
    (limit z:ℝ) ≤ Real.exp (1*work z))
  have h₃ := (QueryPulseThreshold.digits hN (by rw [one_mul]; exact hd :
    (alphabet z:ℝ) ≤ Real.exp (1*work z))).1
  have hw := (Nat.clog_mono_right 2 (by omega :
    limit z+1 ≤ 2*(2*limit z))).trans h₂
  have hl : 1 ≤ work z ^ 2 := Nat.pow_pos (by omega)
  have ht : slots L z ≤ work z ^ 2 := by
    rw [slots,Slot.bits_linear,← Nat.mul_assoc,pow_two]
    unfold work at hp ⊢
    exact Nat.mul_le_mul_right _ hp
  have hh : registerWidth L z ≤ 14*work z^2 := by
    unfold registerWidth RegisterBus.Clock.header RegisterBus.Clock.span
    omega
  have hb : payload z ≤ 2*limit z*work z^2 :=
    Nat.mul_le_mul_left _ (by omega)
  have hv : headSize z ≤ work z^2 := max_le hl hw
  have he := budget (n:=Nat.clog 2 (limit z)) (a:=program z)
    (T:=deviceTable L funded u (extend z)) (headSize_pos z) hn hm hb hv h₁ hh
  exact ⟨(pack_floor (program z) (deviceTable L funded u (extend z)) (headSize_pos z)).trans he.2,he⟩

theorem mask_item {N : ℕ} (M d w D a b i j r c s : ℕ) (hN : least ≤ N) :
    mask (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then (fun _ => false) else active N M d r c s := by
  funext k
  by_cases h : isTurn M d s = true <;>
    simp [mask,enabled,steps,limit,alphabet,h,max_eq_right hN]

omit [Timing] in
theorem width_item (N M d w D a b i j r c s : ℕ) :
    registerWidth L (itemKey (request N M d w D a b) i j r c s) =
      RegisterBus.Clock.header (Slot.bits (L*N)) M := by
  simp [registerWidth,slots,limit]

end Prepare.Wide
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Unit
section

/-! Printing and accounting on the same list used by the middle pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

open QueryPhysical (Library)
open RegisterBus.Schedule (width width_fast)
open Prepare (ready ready_budget)
variable {V B : Family} {lib : Library} {N M d D w a b t G R : ℕ} {δ : ℝ}
  {u : ℕ → ℝ}

def current (V B : Family) (u : ℕ → ℝ) (t : ℕ) :=
  unit V (ready u) B t width

theorem current_print {V B : Family} (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧ Printed (current V B u t) := by
  obtain ⟨u,hu,ht⟩ := Prepare.available
  exact ⟨u,hu,unit_printed hv ht hb t width_fast⟩

theorem current_trace (hi : Installed V lib N M D G R δ)
    (ht : 10 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hb : ∀ i j r c k, boundedAt B (itemKey (request N M d w D a b) i j r c k) (M*N^t)) :
    ItemTrace V (current V B u t) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by
  apply unit_trace hi (by omega) hM hm hd hD hd' hg
  intro i j r c k
  let z := itemKey (request N M d w D a b) i j r c k
  have hr : work z = N := by simp [work,z]
  have ha : RegisterBus.Schedule.limit z = M := by simp [RegisterBus.Schedule.limit,z]
  have he : Prepare.alphabet z = d := by simp [Prepare.alphabet,z]
  have hx := ready_budget u z (by rw [hr]; exact hi.1) (by rw [hr]; exact hp)
    (by rw [ha]; exact hM) (by rw [ha,hr]; exact hm) (by rw [he,hr]; exact hd')
  rw [ha,hr] at hx
  have hh := (QueryPulseThreshold.base hi.1).1
  have hl := lift_bound (M:=M) (N:=N) (by omega) ht
  exact ⟨hx.1.trans hl,⟨hx.2.1.trans hl,hx.2.2.trans hl⟩,hb i j r c k⟩

end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Meter
section

/-! Decode the actual padded clock address into the length, time,
enable and arm bits consumed at the two loaded ports. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (least active rowClock width)
open InteractionLayerLedger.Comb (enumerate)
open scoped Classical

variable {M d N : ℕ} {X : Type}

attribute [local irreducible] RegisterBus.Schedule.active RegisterBus.Schedule.rowClock
  RegisterBus.Schedule.table RegisterBus.Schedule.limit Prepare.alphabet RegisterBus.Schedule.width

theorem prepare (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c s : ℕ) (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    PortAction (Prepare.ready u z).2 (packed hd α x)
      (bus N (cell M d s / Nat.clog 2 d) (if isTurn M d s then fun _ => false else en)
        en τ hd α x) 0 := by
  let q := request N M d w D a b
  let z := itemKey q i j r c s
  have hp := Prepare.ready_action (X:=X) u z (by simpa only [z,q,Prepare.limit_item] using hM)
  unfold Prepare.presented at hp
  dsimp only [z,q] at hp
  rw [Prepare.limit_item,Prepare.alphabet_item,Prepare.path_item,Prepare.width_item,
    Prepare.mask_item M d w D a b i j r c s hN] at hp
  have he := hp hd α x
  simp only [RegisterBus.Schedule.item_row u hN] at he
  exact he

theorem prep_turn (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M))
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.ready u z).2 (packed hd α x)
      (turnBus N (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by
  let s := (enumerate M d (g,.inl (side,e,l))).val
  have ht := (turn_eq (d:=d) g side e l).1
  have hc : cell M d s = 0 := by
    have h : code M d s < turns M := of_decide_eq_true ht
    simp only [cell,Nat.sub_eq_zero_of_le h.le,Nat.zero_div]
  have hp := prepare u hN hM hd w D a b i j r c s α x
  simp only [hc,Nat.zero_div,show isTurn M d s = true from ht,if_true] at hp
  exact hp

theorem prep_cut (u : ℕ → ℝ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d)
    (w D a b i j r c : ℕ) (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (α : X → ℂ) (x : FullFamily M d X) :
    let q := request N M d w D a b
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    PortAction (Prepare.ready u z).2 (packed hd α x)
      (cutBus N l.val (active N M d r c s) (rowClock u q i j r c s) hd α x) 0 := by
  have hp := prepare u hN hM hd w D a b i j r c (enumerate M d (g,.inr (l,p))).val α x
  simp only [(cut_eq g l p).1,(cut_eq g l p).2.1,Bool.false_eq_true,if_false] at hp
  exact hp

end FourierSchur.InteractionLayerGeneral

end
end

-- Retained Registers Channel
section

/-! The selected pulse is loaded coherently on the whole length sum,
including the one-dimensional vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model CircuitPrinter InteractionLayerNext
open NandCompiler (ket join zeros)
open InteractionLayerShare (Clock Positive widened ordering collect FullFamily)
open AlphabetMask (Pair)
open SmallCycleControl (off registers)
open InteractionLayerGeneral (packed amplitudes)
open scoped Classical
variable {M d D h : ℕ} {en : Panel.Field} {T Z : RegisterBus.Clock.Plan} {X : Type}

def compactLine (M d : ℕ) (s : Bool) :
    Space (Order.compactSize M d) →ₗᵢ[ℂ] Space (pre M d) := line M d s

theorem into_live (s : Bool) (hd : 1 ≤ d) (x : FullFamily M d X) (i : X)
    (l : Positive M)
    (hin : pre M d ≤ (adapter M d D h en T Z).1)
    (hout : post M d h ≤ (adapter M d D h en T Z).1) :
    run (adapter M d D h en T Z).2 (ReachPad hin (compactLine M d s
      (∑ u : Pair l.val.val d, x l i ((PrefixCoordinates.β l.val.val d).symm u) •
        ket (Order.compact hd l.val u.1 u.2)))) =
    ReachPad hout (RectShift.front (fun _ : Fin 1 => s)
      (RectShift.front (off l.val) (RegisterBus.frame hd (fun k => Panel.value M D en k.val.val)
        (row T Z s l.val.val h) l (x l i)))) := by
  unfold post at hout ⊢
  simp only [RectShift.front,RegisterBus.frame,RegisterBus.word,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Prepare.tag_basis (off l.val)]
  exact congrArg (fun v => x l i ((PrefixCoordinates.β l.val.val d).symm u) • v)
    (into_word s hd l.val u hin hout)

theorem into_collect (s : Bool) (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X)
    (ht : row T Z s 0 h = zeros h)
    (he : en 0 = false)
    (hin : pre M d ≤ (adapter M d D h en T Z).1)
    (hout : post M d h ≤ (adapter M d D h en T Z).1) :
    run (adapter M d D h en T Z).2 (ReachPad hin (compactLine M d s (packed hd a x i))) =
    ReachPad hout (RectShift.front (fun _ : Fin 1 => s)
      (collect a (RegisterBus.packed hd (fun l => Panel.value M D en l.val.val)
        (fun z => row T Z s z.2.val.val h) x) i)) := by
  unfold post at hout ⊢
  rw [packed,Order.compactLoad,Fintype.sum_sigma,collect,SchurControl.store]
  unfold RectShift.front
  rw [map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : 0 < l.val
  · simp only [amplitudes,InteractionLayerShare.insert,dif_pos hl]
    exact into_live s hd x i ⟨l,hl⟩ hin hout
  · have hz : l = 0 := Fin.ext (Nat.eq_zero_of_not_pos hl)
    subst l
    let _ := emptyUnique M d
    rw [Fintype.sum_unique]
    simp only [amplitudes,InteractionLayerShare.insert,dif_neg hl,map_smul,Prepare.tag_basis]
    have hh := into_word s hd 0 default hin hout
    rw [RectShift.front_ket] at hh
    have hz' : RegisterBus.bits (row T Z s 0 h) (Panel.value M D en 0)
        (widened hd 0 default ∘ ordering M) = zeros (RegisterBus.input h (2*M) d) := by
      cases s
      · exact Prepare.quiet_input (T:=Z) hd default ht he
      · exact Prepare.quiet_input (T:=T) hd default ht he
    erw [hz'] at hh
    exact congrArg (fun v => a i • v) hh

theorem prepare (s : Bool) (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X)
    (ht : row T Z s 0 h = zeros h) (he : en 0 = false) :
    PortAction (adapter M d D h en T Z).2 (fun i => line M d s (packed hd a x i))
      (fun i => RectShift.front (fun _ : Fin 1 => s)
        (collect a (RegisterBus.packed hd (fun l => Panel.value M D en l.val.val)
          (fun z => row T Z s z.2.val.val h) x) i)) 0 := by
  obtain ⟨hi,ho⟩ := bounds M d D h en T Z
  exact PortAction.of_exact hi ho (fun i => into_collect s hd a x i ht he hi ho)

end FourierSchur.RetainedRegisters.Selection

end
end

-- Circuit Printer Planes Prefix
section

/-! Each query in a common prefix is legal on its scaled branch. The
norm estimate is relative to that branch, including its vacuum sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open MainPhysical.Digital (Raw)
open InteractionLayerShare (FullFamily)
open InteractionLayerGeneral (packed plane)
open PhaseLogCalls (Query)
open PhaseLogRetained (scale)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (output before action reflect)
open SchurControl (store energy)
open scoped Classical ComplexConjugate
variable {N M d w a : ℕ} {X J : Type} [Fintype J]
  {τ : J → Bits a} {ε : ℝ} {c : Σ m, Circuit m}

open InteractionLayerLedger (Admissible wave action_norm wave_norm before_norm)
open QuerySegmentsFlags (scaled)
variable [Nonempty (Fin d)] {h : ℝ} {r : ℕ}

theorem valid (hd : 2 ≤ d) (hh : h ∈ Set.Icc (-1:ℝ) 0)
    (l : List Query) (hl : PhaseLogCalls.Inside (-1) l)
    (x : FullFamily M d X) (z : X → ℂ) (hr : Admissible h w l x)
    (q : Query) (hq : (l.map (scale (-h)))[r]? = some q) :
    let y := before q (output ((l.map (scale (-h))).take r) x)
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    ∀ i, ‖wave (by omega : 1 ≤ d) (reflect q.conjugate z) y i‖ ≤
      ‖wave (by omega : 1 ≤ d) z x i‖ := by
  induction l generalizing r x with
  | nil => simp at hq
  | cons p l ih =>
    have hp : (scale (-h) p).parameter ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hh.2) (hl p List.mem_cons_self).2
    cases r with
    | zero =>
      simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at hq
      subst q
      simp only [List.take_zero,InteractionLayerLedger.output_nil]
      refine ⟨?_,before_norm hd _ hp x z⟩
      intro k i
      have hk := hr k
      rw [QuerySegmentsFlags.Ready] at hk
      exact hk.1 i ()
    | succ r =>
      rw [List.map_cons,List.getElem?_cons_succ] at hq
      simp only [List.map_cons,List.take_succ_cons,InteractionLayerLedger.output_cons]
      have hh' : Admissible h w l (action (scale (-h) p) x) := by
        intro k
        have hk := hr k
        rw [QuerySegmentsFlags.Ready] at hk
        exact hk.2
      obtain ⟨hs,hn⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _ hh' hq
      exact ⟨hs,fun i => (hn i).trans (wave_norm hd z (action_norm _ hp x) i)⟩

omit [Nonempty (Fin d)] in
theorem mapped (N : ℕ) (h f : ℝ) :
    phaseList N (h*f) = (phaseList N h).map (scale f) := by
  rw [phaseList_retained N (h*f),phaseList_retained N h,List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply,scale]
  congr 1
  ring

def history (N : ℕ) (h : ℝ) (f : J → ℝ) (r : ℕ) (j : J) :=
  (phaseList N (h*f j)).take r

omit [Fintype J] [Nonempty (Fin d)] in
theorem next_call (f : J → ℝ) {q : Query}
    (hq : (phaseList N h).take (r+1) = (phaseList N h).take r ++ [q]) (j : J) :
    history N h f (r+1) j = history N h f r j ++ [scale (f j) q] := by
  simp only [history,mapped N h (f j),← List.map_take,hq,List.map_append,List.map_cons,
    List.map_nil]

theorem valid_raw (hd : 2 ≤ d) (f : J → ℝ)
    (hf : ∀ j, h*f j ∈ Set.Icc (-1:ℝ) 0)
    (q : Query) (hq : (phaseList N h)[r]? = some q)
    (x : Raw J M d) (hw : ∀ (k : InteractionLayerShare.Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (j : J) :
    let y := starting f q (frameAt (X:=X) x (history N h f r)) j
    (∀ k i, QueryNarrow.Supported w (y k i)) ∧
    ∀ i, ‖packed (by omega : 1 ≤ d) (reflect q.conjugate (weights x j)) y i‖ ≤
      ‖packed (by omega : 1 ≤ d) (weights x j) (original x (fun _ => 0) j) i‖ := by
  have hp : (phaseList N (h*f j))[r]? = some (scale (f j) q) := by
    rw [mapped,List.getElem?_map,hq]
    rfl
  have hr : Admissible (h*f j) w (phaseList N (-1))
      (original (X:=X) x (fun _ => 0) j) := by
    intro k
    exact QueryNarrow.all_queries (fun _ => h*f j) (fun _ => hf j)
      (nLevel N) (pLevel N) (fun _ _ => x.2 k j) (fun _ _ => hw k j)
  rw [phaseList_retained] at hp
  obtain ⟨hs,hn⟩ := valid hd (hf j) _ (phaseList_inside N (by norm_num : (-1:ℝ) ≤ 0))
    _ (weights x j) hr _ hp
  rw [← phaseList_retained] at hs hn
  refine ⟨hs,fun i => ?_⟩
  rw [packed_norm,packed_norm]
  exact hn i

theorem entrance (hd : 2 ≤ d) (ht : Function.Injective τ)
    (f : J → ℝ) (hf : ∀ j, h*f j ∈ Set.Icc (-1:ℝ) 0)
    (q : Query) (hq : (phaseList N h)[r]? = some q)
    (x : Raw J M d) (hw : ∀ (k : InteractionLayerShare.Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width p.1.val → x.2 k j p = 0)
    (hx : ‖register τ (by omega : 1 ≤ d) x (fun _ => 0)‖ ≤ 1)
    (v : J → X) :
    let y := starting f q (frameAt (X:=X) x (history N h f r))
    (∀ j k i, QueryNarrow.Supported w (y j k i)) ∧
    ‖plane τ (by omega : 1 ≤ d) (fun j => reflect q.conjugate (weights x j)) y v‖ ≤ 1 := by
  intro y
  have hv := valid_raw (X:=X) hd f hf q hq x hw
  refine ⟨fun j => (hv j).1,?_⟩
  refine le_trans ?_ hx
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane,register,energy τ ht,energy τ ht]
  exact Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((hv j).2 (v j)) 2

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Physical Script
section

/-! Only the consecutive fields are used by the forward and adjoint
printers. One key generator also handles the two inactive cases. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical InteractionLayerNext CircuitPrinter
open TransformReduction (Machine)
open scoped Classical
variable {V U : Machine} {N M d w D a b t K s G R : ℕ} {lib : Library} {δ : ℝ}

def steps (V U : Machine) (t K s : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], ∀ lib G R δ,
    let h := -((a:ℝ)/b)
    let c : RowHalvingScale.Call := ⟨⟨M,d,w,false⟩,D,h⟩
    RowHalvingScale.Valid M 1 N c → 0 < b → (b:ℝ) ≤ 2*Real.exp N →
    G ≤ N^t → Installed V lib N M D G R δ → 0 < a → ∀ hd : 2 ≤ d,
    ItemTrace V U lib N M d w D a b s (M*N^s) (cap M D N s) ∧
    Visits U N M d w D a b s (by omega)

theorem script (hs : 4 ≤ s) (h : steps V U t K s) :
    Ordered V (printedLayer U s) t (max K phaseCeiling) (rank s) := by
  intro N hn M d w D a b lib G R δ θ c hv hb hb' hg hi
  obtain ⟨hK,hN⟩ := max_le_iff.mp hn
  have hc := hv
  obtain ⟨_,hM,hm,_,_,_,_,hd,hdD,hD,hlo,hhi,_⟩ := hv
  change 0 < d at hd
  change d ≤ D at hdD
  change (D:ℝ) ≤ Real.exp N at hD
  by_cases hx : d = 1 ∨ a = 0
  · have hh := ordered_idle (U:=U) (w:=w) (a:=a) (b:=b) hi (.inr hx) hdD hD s
    exact ⟨hh.1.1,hh.2⟩
  have hd' : 2 ≤ d := by omega
  have ha : 0 < a := by omega
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨ht,hu⟩ := h N hK M d w D a b lib G R δ hc hb hb' hg hi ha hd'
  have hh := ordered_live hi hN hs hM hd' ha hm hdD hD ⟨hlo,hhi⟩ ht hu
  exact ⟨hh.1.1,hh.2⟩

theorem output (hu : Printed U) (hs : 4 ≤ s) (h : steps V U t K s) :
    let T := printedLayer U s
    let B := max K phaseCeiling
    Printed T ∧ Ordered V T t B (rank s) ∧ Printed (Rows.dynamic T) ∧
    Layer61 V (interpret T) t B (rank s) ∧ Rows52 V (interpret T) t B (rank s) ∧
    ∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length := by
  have hp := printedLayer_printed hu s
  have hc := script hs h
  exact ⟨hp,hc,Rows.dynamic_printed hp,hc.layer,hc.rows,interpret_size _⟩

end FourierSchur.MainPhysical

end
end

-- Register Loading Echo
section

/-! The exact address layout of the reordered spectator, with no
padding between the variable key and the idle letter blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading
open Model OriginalAlphabet SmallUniform InteractionLayerWindow
open BitCircuit (code width)
open QueryKey (keyBits)
open InteractionLayerRoute (Keys)
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
variable {S : Type} {n M d t : ℕ} {v : ℕ → Bool}
    {Z : ℕ → ℕ} {Q I : DataBank}

theorem site_width (M d : ℕ) : width (SiteKey M d) = keyBits (2*M) d + 1 :=
  congrArg (·+1) (SortedJoin.width_word _)

theorem tag_width (t M d : ℕ) :
    cutWidth t M d = t + (2*M*(keyBits (2*M) d+1) + 2*M*Nat.clog 2 (d+1)) := by
  rw [← visible_eq,visible,site_width]
  rfl

def echo (t M d : ℕ) (Z : ℕ → ℕ) (Q I : DataBank) :=
  joinAt t Z (joinAt (2*M*width (SiteKey M d))
    (interleave (width (SiteKey M d)) Q) (interleave (Nat.clog 2 (d+1)) I))

theorem echo_before (hz : Accepts n t Z) (hq : Available n (2*M) (keyBits (2*M) d+1) Q)
    (hi : Available n (2*M) (Nat.clog 2 (d+1)) I) :
    Accepts n (cutWidth t M d) (echo t M d Z Q I) := by
  rw [tag_width,echo,site_width]
  exact join_safe hz (join_safe (interleave_safe hq) (interleave_safe hi))

theorem echo_read {e : Fin (2*M) ≃ S} {q : Keys (2*M) d} {x : S → Fin d} {z : Bits t}
    (hz : Reads v Z z) (hq : ∀ i : Fin (2*M), Reads v (Q i.val) (code (q i)))
    (hi : ∀ i : Fin (2*M), Reads v (I i.val) (code (idleLetter e q x i))) :
    Reads v (echo t M d Z Q I) (retag t M d (cutTag e q x z)) := by
  have hh : Reads v (echo t M d Z Q I) (hotTag e q x z) :=
    hz.joined ((hot_read (x:=fun i => code (q i)) hq).joined
      (hot_read (x:=fun i => code (idleLetter e q x i)) hi))
  change Reads v _ (tag z q (idleLetter e q x))
  rw [tag_eq]
  intro i
  exact hh ((finCongr (visible_eq t M d)).symm i)

theorem unpack_echo {e : Fin (2*M) ≃ S} {q : Keys (2*M) d} {x : S → Fin d} {z : Bits t}
    {a : ℕ} (hh : AtBits v a (retag t M d (cutTag e q x z))) :
    AtBits v a (hotTag e q x z) := by
  change AtBits v a (tag z q (idleLetter e q x)) at hh
  rw [tag_eq] at hh
  intro i
  have h := hh (finCongr (visible_eq t M d) i)
  rw [Function.comp_apply,Equiv.symm_apply_apply] at h
  exact h

section
open A2TM EffectiveLibraryBits
variable {M d t : ℕ → ℕ} {Z : ℕ → ℕ → ℕ} {Q I : ℕ → DataBank}

theorem tag_width_fast (ht : Fast t) (hm : Fast M) (hd : Fast d) :
    Fast (fun q => cutWidth (t q) (M q) (d q)) := by
  have hh := nprod (fast_const 2) hm
  simp only [tag_width]
  exact nplus ht (nplus (nprod hh (nplus (keyBits_fast hh hd) (fast_const 1)))
    (nprod hh (clog_fast.comp (nplus hd (fast_const 1)))))

theorem echo_fast (ht : Fast t) (hm : Fast M) (hd : Fast d)
    (hz : TableBits Z) (hq : BinaryBank Q) (hi : BinaryBank I) :
    TableBits (fun q => echo (t q) (M q) (d q) (Z q) (Q q) (I q)) := by
  have hh := nprod (fast_const 2) hm
  have hw := nplus (keyBits_fast hh hd) (fast_const 1)
  simp only [echo,site_width]
  intro i hf
  exact joinAt_fast ht hz (joinAt_fast (nprod hh hw) (interleave_fast hw hq)
    (interleave_fast (clog_fast.comp (nplus hd (fast_const 1))) hi)) hf

end
end FourierSchur.RegisterLoading

end
end
