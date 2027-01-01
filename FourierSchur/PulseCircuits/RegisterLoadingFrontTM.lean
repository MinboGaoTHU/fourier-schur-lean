import FourierSchur.PulseCircuits.RegisterLoadingPatch
import FourierSchur.PulseCircuits.CircuitPrinterAssemble
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.PulseCircuits.RegisterLoadingCut
import FourierSchur.PulseCircuits.CircuitPrinterCells
import FourierSchur.CircuitAssembly.PhysicalIdle
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.PulseCircuits.RetainedRegistersPath
import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Interactions.LayoutReady
import FourierSchur.Interactions.PriceChecked
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.RowOperations.RowCutBound

-- Register Loading Front TM
section

/-! The printed addresses of both channels and all spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterLoading.Front
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open CircuitPrinter.Channel (shiftBank_fast)
open Site
open A2TM EffectiveLibraryBits
variable {n M p d m t : ℕ → ℕ} {P W : ℕ → DataBank} {X Y Z : ℕ → ℕ → ℕ}

theorem fee_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    Fast (fun q => fee (M q) (p q) (d q) (m q)) :=
  nplus (passFee_fast (nprod (fast_const 2) hm) hd he) (Rack.pairFee_fast hm hp hd)

theorem out_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m)
    (ht : Fast t) (hP : BinaryBank P) (hz : TableBits Z) :
    TableBits (fun q => out (n q) (M q) (p q) (d q) (m q) (t q) (P q) (Z q)) := by
  have hM := nprod (fast_const 2) hm
  have hB := nplus hn (passFee_fast hM hd he)
  intro i hi
  exact Rack.pairOut_fast hB hm hp hd (lowerSize_fast hd he) (upperSize_fast hd he)
    (echo_fast ht hm hd hz (keysBank_fast hn hM hd he hP)
      (keepBank_fast (shiftEnd_fast hn hM hd he) hd)) hi

theorem rows_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m)
    (hP : BinaryBank P) (hw : BinaryBank W) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => rows (n q) (M q) (p q) (d q) (m q) (P q) (W q) (X q) (Y q)) := by
  have hM := nprod (fast_const 2) hm
  have h := passFee_fast hM hd he
  intro i hi
  exact concat_fast h (passRows_fast hn hM hd he hP hw)
    (Rack.pairRows_fast (nplus hn h) hn hm hp hd (lowerSize_fast hd he) (upperSize_fast hd he)
      (keysBank_fast hn hM hd he hP) (flags_fast hn hM hd he hP)
      (shiftBank_fast (markEnd_fast hn hM hd he) hd)
      (signs_fast hM hP) hx hy) hi

end FourierSchur.RegisterLoading.Front

end
end

-- Main Swap Load Budget
section

/-! Linear in the number of sites and polynomial in the public
precision, including all padded slots rather than just active ones. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open InteractionLayerNext (bandCount)
open RegisterLoading.Rack (reserve timeline stageFee pairFee)
open CircuitPrinter.Channel (noticeCount)
open SmallCycleControl (registers)
variable {M H p d m : ℕ}

theorem radix (hH : 4 ≤ H) (hm : (M : ℝ) ≤ Real.exp H) :
    Nat.clog 2 (6*M+1) + 2 ≤ H^2 := by
  have h := QueryPulseThreshold.binary (C:=1) (L:=H) (M:=M) (by simpa using hm)
  norm_num at h
  have ha : 6*M+1 ≤ 2^(3+2*H) := by
    have h₀ := Nat.two_pow_pos (2*H)
    rw [pow_add]
    omega
  have hb := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ha
  nlinarith

structure Scale (M d p H : ℕ) : Prop where
  level : 4 ≤ H
  positive : 0 < M
  sites : Nat.clog 2 (6*M+1)+2 ≤ H^2
  alphabet : Nat.clog 2 (6*d+1)+2 ≤ H^2
  clock : p ≤ H^2

theorem Scale.bits (h : Scale M d p H) :
    registers M ≤ H^2 ∧ bandCount M ≤ H^2 ∧ QueryScan.bits (2*M) ≤ H^2 ∧
    QueryKey.bits d ≤ H^2 ∧ Nat.clog 2 (d+1) ≤ H^2 ∧ QueryKey.size (2*M) d ≤ 2*H^2 := by
  have hs := h.sites
  have hd := h.alphabet
  have h₁ := Nat.clog_mono_right 2 (show M+1 ≤ 6*M+1 by omega)
  have h₂ := Nat.clog_mono_right 2 (show M ≤ 6*M+1 by omega)
  have h₃ := Nat.clog_mono_right 2 (show 2*(2*M)+1 ≤ 6*M+1 by omega)
  have h₄ := Nat.clog_mono_right 2 (show d ≤ 6*d+1 by omega)
  have h₅ := Nat.clog_mono_right 2 (show d+1 ≤ 6*d+1 by omega)
  have h₆ := Nat.clog_mono_right 2 (show 2*M+1 ≤ 6*M+1 by omega)
  change Nat.clog 2 (M+1)+1 ≤ _ ∧ _
  unfold bandCount QueryScan.bits QueryKey.bits QueryKey.size
  omega

theorem lift_degree {c s t : ℕ} (hh : 4 ≤ H) (hc : c ≤ 4^s) :
    c*H^t ≤ H^(s+t) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hh _))

theorem Scale.sort_cost (h : Scale M d p H) :
    RegisterLoading.price M (extent M (2*p+4+QueryKey.bits d)) ≤ M*H^13 := by
  obtain ⟨_,_,ha,hb,_⟩ := h.bits
  have hc := h.clock
  have hm := h.positive
  have hn : 16 ≤ H^2 := Nat.pow_le_pow_left h.level 2
  let s := extent M (2*p+4+QueryKey.bits d)
  have hs : s ≤ 6*H^2 := by unfold s extent; omega
  have hu : SmallValid.bits (6*M+1) + 2 ≤ H^2 := h.sites
  have he : 2*(1+11*(s+2*SmallValid.bits (6*M+1)+2)) ≤ 200*H^2 := by omega
  have hf := Nat.mul_le_mul_left (6*M) (Nat.mul_le_mul he
    (Nat.pow_le_pow_left (show SmallValid.bits (6*M+1) ≤ H^2 by omega) 2))
  have hk : 60*(s+1) ≤ 420*H^6 :=
    (show 60*(s+1) ≤ 420*H^2 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := h.level; omega) (by decide)))
  have hw : 1 ≤ M*H^6 := Nat.mul_pos hm (Nat.pow_pos (by have := h.level; omega))
  have hh := Nat.mul_le_mul_left M (lift_degree (t:=6) (s:=7) (c:=4096) h.level (by decide))
  change RegisterLoading.price M s ≤ _
  unfold RegisterLoading.price sorting
  norm_num only [Nat.reduceAdd] at hh
  linarith only [hf,hw,hh,Nat.mul_le_mul_right (6*M) hk]

theorem Scale.tape (h : Scale M d p H) :
    timeline M p d ≤ M*H^20 := by
  obtain ⟨_,hb,_,hd,_⟩ := h.bits
  have hc := h.clock
  have hn : 16 ≤ H^2 := Nat.pow_le_pow_left h.level 2
  have hh := h.level
  unfold QueryKey.bits at hd
  have hx : 4*(17+6*p)+16*(1+Nat.clog 2 d) ≤ 50*H^13 :=
    (show 4*(17+6*p)+16*(1+Nat.clog 2 d) ≤ 50*H^2 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hr : reserve M p d ≤ M*H^18 := by
    have hh' := Nat.mul_le_mul_left M (lift_degree (t:=13) (s:=5) (c:=76) hh (by decide))
    unfold reserve
    norm_num only [Nat.reduceAdd] at hh'
    linarith only [hh',h.sort_cost,Nat.mul_le_mul_left M hx]
  exact (Nat.mul_le_mul hr hb).trans_eq (by rw [Nat.mul_assoc,← pow_add])

theorem Scale.notice (h : Scale M d p H) :
    noticeCount (2*M) d ≤ M*H^7 := by
  have hm := h.positive
  have hd := h.bits.2.2.2.1
  have hn : 16 ≤ H^2 := Nat.pow_le_pow_left h.level 2
  have hf : CircuitPrinter.Channel.fee (QueryKey.bits d) ≤ 50*H^2 := by
    unfold CircuitPrinter.Channel.fee CircuitPrinter.Channel.testFee SmallUniform.diffFee SmallUniform.sumFee
    omega
  have hh := Nat.mul_le_mul_left M (lift_degree (t:=2) (s:=5) (c:=102) h.level (by decide))
  have hw : 1 ≤ M*H^2 := Nat.mul_pos hm (by omega)
  unfold noticeCount
  norm_num only [Nat.reduceAdd] at hh
  linarith only [hw,hh,Nat.mul_le_mul_right (2*M) hf]

theorem Scale.pass_cost (h : Scale M d p H) (hm : m ≤ Nat.clog 2 d) :
    Site.passFee (2*M) d m ≤ M*H^16 := by
  obtain ⟨_,_,_,hd,hd',hk⟩ := h.bits
  have hh := h.level
  have hh₀ := h.positive
  have hn : 16 ≤ H^2 := Nat.pow_le_pow_left hh 2
  have hu : 2+(19*QueryKey.bits d+4)+Site.keepCost d ≤ 30*H^6 := by
    unfold Site.keepCost
    apply le_trans _ (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_right
      (by omega : 0 < H) (show 2 ≤ 6 by decide)))
    omega
  have he : 10000*QueryKey.size (2*M) d^3+2+(19*QueryKey.bits d+4)+Site.keepCost d ≤
      80030*H^6 := by
    linarith only [hu,Nat.pow_le_pow_left hk 3]
  refine (Site.pass_bound (by omega : 1 < 2*M) hm).trans ((Nat.mul_le_mul_left _ he).trans ?_)
  have hs := Nat.mul_le_mul_left M
    (lift_degree (c:=160060) (s:=10) (t:=6) hh (by decide))
  norm_num only [Nat.reduceAdd] at hs
  linarith only [hs]

theorem Scale.front (h : Scale M d p H) (hm : m ≤ Nat.clog 2 d) :
    Front.fee M p d m ≤ M*H^22 := by
  have hH := h.level
  have hl : 0 < H := by omega
  have ht := h.tape
  have hp := (h.pass_cost hm).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hl (by decide : 16 ≤ 20)))
  have hn := h.notice.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hl (by decide : 7 ≤ 20)))
  have hs := Nat.mul_le_mul_left M
    (lift_degree (c:=5) (s:=2) (t:=20) hH (by decide))
  unfold Front.fee pairFee stageFee
  norm_num only [Nat.reduceAdd] at hs
  linarith only [ht,hp,hn,hs]

theorem Scale.gates {n k t u s : ℕ} (h : Scale M d p H)
    (hs : 2 ≤ s) (hn : n ≤ M*H^s) (hk : k ≤ M*H^s) (ht : t ≤ M*H^s) (hu : u ≤ M*H^s) :
    fee M n k t u ≤ M*H^(6+s) := by
  have hh := h.level
  have hr := h.bits.1.trans ((Nat.pow_le_pow_right (by omega : 0 < H) hs).trans
    (Nat.le_mul_of_pos_left _ h.positive))
  have hw := Nat.mul_le_mul_left M (lift_degree (c:=1280) (s:=6) (t:=s) hh (by decide))
  unfold fee
  linarith only [hw,hr,hn,hk,ht,hu]

end FourierSchur.RegisterLoading.Guard

end
end

-- Ordering Inverse Rule
section

/-! A complete inverse wire table. The scan marks are recomputed on the
physical input. The two retained fields and all slot addresses are read
directly, without a supplied permutation, flags or precomputed keys. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.OrderingInverse.Back
open Model OriginalAlphabet SmallUniform RegisterLoading
open InteractionLayerNext InteractionLayerNext.Slot
open InteractionLayerRoute (Keys)
open InteractionLayerEvolve (cutTag cutBits fiber)
open QueryKey (keyBits Static Layer)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open PrefixCoordinates (Sites)
open QueryScan (len)
open BitCircuit (code)
open NandCompiler (join)
variable {M p d m t : ℕ} {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d}
    {q : Keys (2*M) d} {x : Sites M → Fin d}

def steps (M p d : ℕ) :=
  2+(markCount (2*M) (keyBits (2*M) d)+recoverCount M p d)
def rule (p m t : ℕ) (hm : 0 < M) (hd : 0 < d) :
    WireRule (start M p d m t) (finish M d t) (steps M p d) :=
  let a := start M p d m t
  let b := a+2+markCount (2*M) (keyBits (2*M) d)
  let Q := keysAt M p d m t
  let I := idleAt M p d m t
  let A := markBank (a+2) a (2*M) (keyBits (2*M) d) Q
  have h := ports M p d m t
  have hab : a ≤ b := (Nat.le_add_right _ 2).trans (Nat.le_add_right _ _)
  have hr := mark_safe (z:=a) le_rfl (raiseBank h.2.2.1 (Nat.le_add_right a 2))
  { rows := concatAt 2 firstPair
      (concatAt (markCount (2*M) (keyBits (2*M) d))
        (markRows (a+2) a (2*M) (keyBits (2*M) d) Q)
        (recoverRows b a M p d m id A Q I))
    taps := joinAt t (prefixAt M p d m)
      (interleave (Nat.clog 2 d) (recovered b M p d))
    live := concat_safe (firstPair_safe a)
      (concat_safe hr.1 (recover_safe hm hd (Nat.le_add_right _ _) hr.2
        (h.1.weaken hab) (raiseBank h.2.2.1 hab) (raiseBank h.2.2.2 hab)))
    before := by
      rw [steps,← Nat.add_assoc,← Nat.add_assoc]
      exact join_safe (h.2.1.weaken (hab.trans (Nat.le_add_right _ _)))
        (interleave_safe (recover_before b M p d)) }

theorem rule_maps (hm : 0 < M) (hd : 0 < d) (hm' : m ≤ Nat.clog 2 d)
    (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m q x)
    (hq : ∀ i, len q i ≤ M) (hu : Regular Prod.fst rs) (s : Bool → ℝ)
    (tag : Bits t) :
    (rule p m t hm hd).Maps
      (rows₀ p (payload (cutBits p s e Prod.fst rs m q x)) (retag t M d (cutTag e q x tag))
        (orderedTable M (two (lowerSize d m) (upperSize d m))))
      (join tag ((GridTensorCore.read (Hot.rows (2*M) (Nat.clog 2 d))).symm
        (fun i => code (x (e i))))) := by
  intro v hi hr
  obtain ⟨hf,hg,ht,hX,hY⟩ := ports_read (m:=m) (e:=e) (q:=q) (x:=x) (tag:=tag) hi
  obtain ⟨h₀,h⟩ := concat_run hr
  obtain ⟨h₁,h₂⟩ := concat_run h
  have hz := firstPair_run h₀
  have ha := mark_run q hz hX h₁
  exact ht.joined (hot_read (x:=fun i => code (x (e i)))
    (recover_run hm hd hm' hl hs hx hq hu s hz ha hf hg hX hY h₂))

theorem rule_encode (hm : 0 < M) (hd : 0 < d) (hm' : m ≤ Nat.clog 2 d)
    (e : Fin (2*M) ≃ Sites M) (hl : Level m rs) (hc : QueryCutLevelRows.Cuts rs)
    (s : Bool → ℝ) (tag : Bits t) (x : Sites M → Fin d) :
    let z := QueryKey.encode e rs m (x ∘ e)
    (rule p m t hm hd).Maps
      (rows₀ p (payload (cutBits p s e Prod.fst rs m z x)) (retag t M d (cutTag e z x tag))
        (orderedTable M (two (lowerSize d m) (upperSize d m))))
      (join tag ((GridTensorCore.read (Hot.rows (2*M) (Nat.clog 2 d))).symm
        (fun i => code (x (e i))))) := by
  obtain ⟨_,_,_,ha,hb⟩ := hc.2.2
  have hs := QueryKey.of_batch ha hb
  exact rule_maps (e:=e) (x:=x) hm hd hm' hl hs rfl
    (InteractionLayerEvolve.cut_bound e hl hs hc.1 x) hc.1 s tag

theorem steps_bound (hm : 0 < M) (p d : ℕ) :
    steps M p d ≤ 2 + (2*M*(10000*QueryKey.size (2*M) d^3+2)+9*Rack.timeline M p d) := by
  have h := RegisterLoading.Site.keys_bound (m:=2*M) (k:=0) (d:=d) (by omega) (Nat.zero_le _)
  exact Nat.add_le_add_left (Nat.add_le_add ((Nat.le_add_left _ _).trans h) (recover_rate M p d)) 2

section
open A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast keyBits_fast)
variable {M p d m t : ℕ → ℕ}

theorem steps_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => steps (M q) (p q) (d q)) := by
  have hh := nprod (fast_const 2) hm
  exact nplus (fast_const 2) (nplus (markCount_fast hh (keyBits_fast hh hd))
    (recoverCount_fast hm hp hd))

theorem rule_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t)
    (hM : ∀ q, 0 < M q) (hD : ∀ q, 0 < d q) :
    WireRule.Printed (fun q => rule (p q) (m q) (t q) (hM q) (hD q)) := by
  have h₁ := hm.comp TMPair.unpair.fst
  have h₂ := hp.comp TMPair.unpair.fst
  have h₃ := hd.comp TMPair.unpair.fst
  have h₄ := he.comp TMPair.unpair.fst
  have h₅ := ht.comp TMPair.unpair.fst
  have ha := start_fast h₁ h₂ h₃ h₄ h₅
  have hu := nplus ha (fast_const 2)
  have hh := nprod (fast_const 2) h₁
  have hw := keyBits_fast hh h₃
  have hs := markCount_fast hh hw
  have hb := nplus hu hs
  have hx : BinaryBank (fun q : ℕ => keysAt (M q.unpair.1) (p q.unpair.1) (d q.unpair.1)
      (m q.unpair.1) (t q.unpair.1)) := keysAt_fast h₁ h₂ h₃ h₄ h₅
  have hy : BinaryBank (fun q : ℕ => idleAt (M q.unpair.1) (p q.unpair.1) (d q.unpair.1)
      (m q.unpair.1) (t q.unpair.1)) := idleAt_fast h₁ h₂ h₃ h₄ h₅
  have hi : TableBits (fun _ : ℕ => id) := fun {_} h => h
  constructor
  · intro i h
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} hj => concat_fast hs (markRows_fast hu ha hh hw hx)
        (recoverRows_fast hb ha h₁ h₂ h₃ h₄ hi (markBank_fast hu ha hh hw hx) hx hy) hj) h
  · intro i h
    exact joinAt_fast h₅ (prefixAt_fast h₁ h₂ h₃ h₄)
      (interleave_fast (clog_fast.comp h₃) (recovered_fast hb h₁ h₂ h₃)) h
end

end FourierSchur.OrderingInverse.Back

end
end

-- Main Swap Turn Print
section

/-! A single binary-addressed turn program for every cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPort
open Model SmallUniform A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast)
open InteractionLayerNext (Printed Trace)
open RegisterLoading.Bus (keep size)
open RegisterLoading.Rack (timeline)
open OrderingInverse (backCount)

def charge (M p d g : ℕ) :=
  Guard.fee M (size p M d) (space M p d)
    (cost M g+timeline M p d) (cost M g+backCount M p d)

theorem trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {M N D : ℕ} {δ : ℝ}
    (hM : 0 < M) (p d g e j : ℕ) (c : Bool) :
    Trace V lib N M d D (charge M p d g) δ (gates hM p d g e j c) [] :=
  Guard.trace M (encode hM p d g e j c) (recover hM p d g e j c)

variable {n a M p d g e j : ℕ → ℕ} {c : ℕ → Bool}

theorem cost_fast (hm : Fast M) (hg : Small g) :
    Fast (fun z => cost (M z) (g z)) :=
  nplus (nplus (fast_const 2) (turnCost_fast hm hg))
    (markCount_fast (nprod (fast_const 2) hm) (TurnPair.width_fast hm hg))

theorem space_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun z => space (M z) (p z) (d z)) :=
  InteractionLayerNext.Slot.two_span_fast hp (Bus.keep_fast hp hm) hm hd hd

theorem marks_fast (hn : Fast n) (hm : Fast M) (hg : Small g) :
    BinaryBank (fun z => bank (n z) (M z) (g z)) := by
  have hv := nplus hn (fast_const 2)
  intro i hi
  exact markBank_fast (nplus hv (turnCost_fast hm hg)) hn
    (nprod (fast_const 2) hm) (TurnPair.width_fast hm hg) (turnBank_fast hv hm hg) hi

theorem steps_fast (hn : Fast n) (ha : Fast a) (hm : Fast M) (hg : Small g) (he : Small e)
    (hj : Fast j) (hc : Fast c) :
    TableRows (fun z => rows (n z) (a z) (M z) (g z) (e z) (j z) (c z)) := by
  have hv := nplus hn (fast_const 2)
  have hu := fun {l : ℕ → ℕ} (hl : Fast l) => turnKeys_fast hv hm hg he hj hc (Bus.seqAt_fast ha) (Bus.enable_fast ha hm) hl
  have ht := turnCost_fast hm hg
  have h := fun {l : ℕ → ℕ} (hl : Fast l) => markRows_fast (nplus hv ht) hn (nprod (fast_const 2) hm)
    (TurnPair.width_fast hm hg) (turnBank_fast hv hm hg) hl
  intro i hi
  exact concat_fast (nplus (fast_const 2) ht)
    (fun {_} hk => concat_fast (fast_const 2) firstPair_fast hu hk) h hi

theorem encode_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hg : Small g)
    (he : Small e) (hj : Fast j) (hc : Fast c) (hM : ∀ z, 0 < M z) :
    WireRule.Printed (fun q => encode (hM q) (p q) (d q) (g q) (e q) (j q) (c q)) := by
  have f := TMPair.unpair.fst
  have h₁ := hm.comp f
  have h₂ := hp.comp f
  have h₃ := hd.comp f
  have h₄ := hg.comp f
  have hn := Bus.size_fast h₂ h₁ h₃
  have hx := cost_fast h₁ h₄
  have ht := nplus hn hx
  have hz := fast_const (α:=ℕ) 0
  constructor
  · intro i hi
    exact concat_fast hx
      (steps_fast hn hz h₁ h₄ (he.comp f) (hj.comp f) (hc.comp f))
      (Rack.roundRows_fast ht hn h₁ h₂ h₃ (marks_fast hn h₁ h₄)
        (Bus.minus_fast hz h₂ h₁) (Bus.letters_fast h₂ h₁ h₃)) hi
  · intro i hi
    have h := fun {l : ℕ → ℕ} (hl : Fast l) => Rack.roundOut_fast ht hn h₁ h₂ h₃ hl
    exact Rack.links_fast h₂ h₁ h₃ h₃ h h (Z:=fun _ => id) (fun {_} h' => h') hi

theorem recover_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hg : Small g)
    (he : Small e) (hj : Fast j) (hc : Fast c) (hM : ∀ z, 0 < M z) :
    WireRule.Printed (fun q => recover (hM q) (p q) (d q) (g q) (e q) (j q) (c q)) := by
  have f := TMPair.unpair.fst
  have h₁ := hm.comp f
  have h₂ := hp.comp f
  have h₃ := hd.comp f
  have h₄ := hg.comp f
  have hn := space_fast h₁ h₂ h₃
  have hx := cost_fast h₁ h₄
  have ht := nplus hn hx
  have hz := fast_const (α:=ℕ) 0
  have ho := Rack.pair_fast h₂ h₁ h₃ h₃
  constructor
  · intro i hi
    have hs : TableBits (fun _ : ℕ => id) := fun {_} h => h
    exact concat_fast hx
      (steps_fast hn ho h₁ h₄ (he.comp f) (hj.comp f) (hc.comp f))
      (OrderingInverse.turnRows_fast ht hn hz h₁ h₂ h₃ hs (marks_fast hn h₁ h₄)) hi
  · exact joinAt_fast (Bus.keep_fast h₂ h₁) (Bus.seqAt_fast ho)
      (interleave_fast (clog_fast.comp h₃) (OrderingInverse.backWord_fast ht h₁ h₂ h₃))

theorem printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hg : Small g) (he : Small e)
    (hj : Fast j) (hc : Fast c) (hM : ∀ z, 0 < M z) :
    Printed (fun z => gates (hM z) (p z) (d z) (g z) (e z) (j z) (c z)) :=
  Guard.printed (r:=fun z => encode (hM z) (p z) (d z) (g z) (e z) (j z) (c z))
    (s:=fun z => recover (hM z) (p z) (d z) (g z) (e z) (j z) (c z))
    hm (Bus.size_fast hp hm hd) (space_fast hm hp hd)
    (nplus (cost_fast hm hg) (Rack.timeline_fast hm hp hd))
    (nplus (cost_fast hm hg) (OrderingInverse.backCount_fast hm hp hd))
    (encode_printed hm hp hd hg he hj hc hM)
    (recover_printed hm hp hd hg he hj hc hM)

end FourierSchur.RegisterLoading.TurnPort

end
end

-- Register Loading Forward
section

/-! A concrete forward WireRule. The threshold network sees the
header length; its dynamically selected panel drives the cut tape. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Front
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open CircuitPrinter
open CircuitPrinter.Panel (Field Matches)
open BitCircuit (code)
open QueryScan (len)
open InteractionLayerRoute (Keys panel)
open InteractionLayerEvolve (fiber cutBits cutWidth cutTag clocks)
open QueryKey (Layer Static)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
open Bus (size keep prefixBits letters clock)
variable {M p d m D : ℕ} {on : Field}

def headFee (M : ℕ) := Panel.cost M (Nat.clog 2 (M+1)) (Panel.head M+3)
def headEnd (M p d : ℕ) := size p M d+headFee M
def steps (M p d m : ℕ) := headFee M + fee M p d m
def finish (M p d m : ℕ) :=
  Slot.span p (cutWidth (keep p M) M d) (orderedTable M (two (lowerSize d m) (upperSize d m)))

theorem start (M p d : ℕ) : Accepts (size p M d) (Nat.clog 2 (M+1)) id :=
  (seq_safe _).weaken ((show Nat.clog 2 (M+1) ≤ keep p M by
    unfold Bus.keep RegisterBus.Clock.header; omega).trans (Bus.front_safe _ _ _))

def headTape (M p d D : ℕ) (on : Field) :=
  Panel.bank (size p M d) (Nat.clog 2 (M+1)) M D id (start M p d) on

def headBank (M p d D : ℕ) (on : Field) : DataBank := fun i j =>
  (headTape M p d D on).taps (j+(Panel.head M+3)*i)

theorem head_before (M p d D : ℕ) (on : Field) :
    Available (headEnd M p d) (2*M) (Site.head (2*M)+3) (headBank M p d D on) := by
  intro i hi j hj
  exact (headTape M p d D on).before _
    (finProdFinEquiv ((⟨i,hi⟩ : Fin (2*M)),(⟨j,hj⟩ : Fin (Panel.head M+3)))).isLt

theorem head_read {v : ℕ → Bool} {k : Fin (M+1)}
    {f : Fin (2*M) → InteractionLayerRoute.Instruction (2*M)}
    (hk : Reads v id (code k)) (ha : Matches M D k.val on f)
    (hr : Runs (size p M d) (headFee M) (headTape M p d D on).rows v) (i : Fin (2*M)) :
    Reads v (headBank M p d D on i.val) (code (f i)) := by
  have hb : M < 2^Nat.clog 2 (M+1) := Nat.le_pow_clog (by decide) (M+1)
  have h := Panel.bank_run (start M p d) (Nat.le_of_lt_succ k.isLt) hb ha
    ((reads_word (fin_numbered k)).mp hk) hr
  intro j
  let e := GridTensorCore.read (OriginalAlphabet.Hot.rows (2*M) (Panel.head M+3))
  exact (h (finProdFinEquiv (i,j))).trans
    (congrFun (congrFun (e.apply_symm_apply (fun r => code (f r))) i) j)

def rule (p m D : ℕ) (on : Field) (hm : 0 < M) (hd : 0 < d) :
    WireRule (size p M d) (finish M p d m) (steps M p d m) :=
  let n := headEnd M p d
  let P := headBank M p d D on
  have h : size p M d ≤ n := Nat.le_add_right _ _
  have ht : 0 + keep p M ≤ n := by rw [Nat.zero_add]; exact (Bus.front_safe p M d).trans h
  have hh := (Bus.prefix_safe ht).2.2
  have hh' := ready hm hd m (head_before M p d D on) (raiseBank (Bus.letters_safe p M d) h)
    hh.2 hh.1 ((seq_safe (keep p M)).weaken ((Bus.front_safe p M d).trans h))
  { rows := concatAt (headFee M) (headTape M p d D on).rows
      (rows n M p d m P (Bus.letters p M d) (Bus.minus 0 p M) (Bus.plus 0 M))
    taps := out n M p d m (keep p M) P id
    live := concat_safe (headTape M p d D on).live hh'.1
    before := by
      rw [steps,← Nat.add_assoc]
      exact hh'.2 }

theorem rule_maps {S : Type} [Fintype S] [DecidableEq S] {e : Fin (2*M) ≃ S}
    {rs : Layer S d} {x : S → Fin d} {o : S → Bool} {z : Keys (2*M) d}
    (hm : 0 < M) (hd : 0 < d) (hl : Level m rs) (hs : Static rs) (hf : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs) {k : Fin (M+1)}
    (ha : Matches M D k.val on (panel e o rs))
    (b : Bool) (τ : ℝ) (arm : Model.Bits (2*M)) :
    (rule p m D on hm hd).Maps (RegisterBus.bits (clock p M k b τ) arm (x ∘ e))
      (rows₀ p (payload (cutBits p (clocks (-τ)) e o rs m z x))
        (retag _ M d (cutTag e z x (prefixBits p M k b τ arm)))
        (orderedTable M (two (lowerSize d m) (upperSize d m)))) := by
  intro v hi h
  obtain ⟨hp,hfwd⟩ := concat_run h
  obtain ⟨ht,hw⟩ := Bus.read_input hi
  have hu : AtBits v 0 (prefixBits p M k b τ arm) := (at_join.mp hi).1
  obtain ⟨_,_,hx,hy⟩ := Bus.prefix_read hu
  have hk : Reads v id (code k) := reads_seq (at_join.mp (at_join.mp hu).1).1
  exact run hl hs hf hz hr hm hd (clocks (-τ)) (head_read hk ha hp) hw hx hy ht hfwd

end FourierSchur.RegisterLoading.Front

end
end

-- Main Swap Load Space
section

/-! Width bounds count every allocated capacity and all retained bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RegisterLoading.Guard.Scale
open InteractionLayerNext InteractionLayerNext.Slot
open Bus (keep size)
variable {M H d p j f g : ℕ}

theorem slab_bound (h : Scale M d p H) (hj : j ≤ d) (i : ℕ) :
    slab p M j i ≤ M*H^5 := by
  have h₁ : gridCopies M i ≤ 4*M := Nat.div_le_self _ _
  have h₂ : gridCopies M i * bandK M i ≤ 4*M := Nat.div_mul_le_self _ _
  have h₃ : Nat.clog 2 j ≤ H^2 := by
    have hx := h.bits.2.2.2.1
    unfold QueryKey.bits at hx
    exact (Nat.clog_mono_right _ hj).trans (by omega)
  have hp := h.clock
  have hn : 16 ≤ H^2 := Nat.pow_le_pow_left h.level 2
  have h₄ := Nat.mul_le_mul h₁ (show 2*p+5 ≤ 3*H^2 by omega)
  have h₅ := Nat.mul_le_mul h₂ (show 1+Nat.clog 2 j ≤ 2*H^2 by omega)
  have h₆ := Nat.mul_le_mul_left M (lift_degree (c:=28) (s:=3) (t:=2) h.level (by decide))
  norm_num only [Nat.reduceAdd] at h₆
  unfold slab width
  linarith only [h₄,h₅,h₆]

theorem used_bound (h : Scale M d p H) (hj : j ≤ d) :
    used p M j ≤ M*H^7 := by
  have hs (k : ℕ) : subtotal p M j k ≤ M*H^5*k := by
    induction k with
    | zero => simp [subtotal]
    | succ k ih =>
      rw [Nat.mul_succ]
      simpa only [subtotal,List.range_succ,List.map_append,List.sum_append,
        List.map_singleton,List.sum_singleton] using Nat.add_le_add ih (slab_bound h hj k)
  refine (hs _).trans ((Nat.mul_le_mul_left _ h.bits.2.1).trans_eq ?_)
  rw [Nat.mul_assoc,← pow_add]

theorem two_bound (h : Scale M d p H) (hf : f ≤ d) (hg : g ≤ d) (n : ℕ) :
    InteractionLayerNext.Slot.span p n (orderedTable M (two f g)) ≤ M*H^7 + M*H^7 + n := by
  rw [span_sum]
  apply Nat.add_le_add_right
  change footprint p (orderedTable M (two f g)) ≤ _
  rw [two_eq]
  split
  · simpa only [orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      footprint_perAlphabet] using (used_bound h hf).trans (Nat.le_add_right _ (M*H^7))
  · simp only [orderedTable,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      footprint,List.map_append,List.sum_append]
    change footprint p (perAlphabet M f)+footprint p (perAlphabet M g) ≤ _
    rw [footprint_perAlphabet,footprint_perAlphabet]
    exact Nat.add_le_add (used_bound h hf) (used_bound h hg)

theorem header_bound (h : Scale M d p H) :
    keep p M ≤ M*H^4 ∧ size p M d ≤ M*H^4 := by
  have hh := h.level
  have hm := h.positive
  have hp := h.clock
  have hr : Nat.clog 2 (M+1)+1 ≤ H^2 := h.bits.1
  have hd := h.bits.2.2.2.1
  unfold QueryKey.bits at hd
  have hn : 16 ≤ H^2 := Nat.pow_le_pow_left h.level 2
  have hz := Nat.le_mul_of_pos_left (H^2) hm
  have hk := Nat.mul_le_mul_left M hn
  have ha := Nat.mul_le_mul_left M hd
  have hu := Nat.mul_le_mul_left M (lift_degree (c:=12) (s:=2) (t:=2) hh (by decide))
  norm_num only [Nat.reduceAdd] at hu
  change keep p M ≤ _ ∧ keep p M + 2*M*Nat.clog 2 d ≤ _
  unfold keep RegisterBus.Clock.header RegisterBus.Clock.span
  constructor <;> linarith only [hp,hr,hn,hz,hk,ha,hu,Nat.zero_le (M*Nat.clog 2 d)]

end FourierSchur.RegisterLoading.Guard.Scale

end
end

-- Register Loading Forward TM
section

/-! Uniformity of the complete forward cut WireRule. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterLoading.Front
open SmallUniform InteractionLayerWindow InteractionLayerNext InteractionLayerNext.Slot
open CircuitPrinter A2TM EffectiveLibraryBits
open CircuitPrinter.Panel (Field FieldFast)
variable {M p d m D : ℕ → ℕ} {on : ℕ → Field}

theorem headFee_fast (hm : Fast M) : Fast (fun q => headFee (M q)) :=
  Panel.fee_fast (clog_fast.comp (nplus hm (fast_const 1)))
    (nplus (Panel.head_fast hm) (fast_const 3)) hm (clog_fast.comp hm)

theorem steps_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    Fast (fun q => steps (M q) (p q) (d q) (m q)) :=
  nplus (headFee_fast hm) (fee_fast hm hp hd he)

theorem finish_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    Fast (fun q => finish (M q) (p q) (d q) (m q)) :=
  two_span_fast hp (tag_width_fast (Bus.keep_fast hp hm) hm hd) hm
    (lowerSize_fast hd he) (upperSize_fast hd he)

theorem head_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hD : Fast D)
    (hen : FieldFast (fun z : ℕ => on z.unpair.1)) :
    WireRule.Printed (fun q => headTape (M q) (p q) (d q) (D q) (on q)) :=
  Panel.extract_printed (X:=fun _ => id) (en:=on) (Bus.size_fast hp hm hd)
    (clog_fast.comp (nplus hm (fast_const 1))) hm hD (fast_const 0)
    (nplus (Panel.head_fast hm) (fast_const 3)) (fun {_} h => h) hen
    (fun q => start (M q) (p q) (d q))

theorem rule_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (hD : Fast D)
    (hen : FieldFast (fun z : ℕ => on z.unpair.1))
    (hM : ∀ q, 0 < M q) (h₀ : ∀ q, 0 < d q) :
    WireRule.Printed (fun q => rule (p q) (m q) (D q) (on q) (hM q) (h₀ q)) := by
  have h := TMPair.unpair.fst
  have h₁ := hm.comp h
  have h₂ := hp.comp h
  have h₃ := hd.comp h
  have h₄ := he.comp h
  have hf := headFee_fast h₁
  have hn := nplus (Bus.size_fast h₂ h₁ h₃) hf
  have hb := head_printed (on:=on) hm hp hd hD hen
  have ha : BinaryBank (fun z : ℕ => headBank (M z.unpair.1) (p z.unpair.1)
      (d z.unpair.1) (D z.unpair.1) (on z.unpair.1)) := by
    intro i hi j hj
    exact hb.2 (nplus hj (nprod (nplus (Panel.head_fast h₁) (fast_const 3)) hi))
  constructor
  · intro i hi
    exact concat_fast hf hb.1
      (rows_fast hn h₁ h₂ h₃ h₄ ha (Bus.letters_fast h₂ h₁ h₃)
        (Bus.minus_fast (fast_const 0) h₂ h₁) (Bus.plus_fast (fast_const 0) h₁)) hi
  · intro i hi
    exact out_fast (Z:=fun _ => id) hn h₁ h₂ h₃ h₄ (Bus.keep_fast h₂ h₁) ha (fun {_} h => h) hi

end FourierSchur.RegisterLoading.Front

end
end

-- Main Swap Turn Price
section

/-! A guard and both true loading directions fit the same polynomial
bound, even at one letter or with every turn inactive. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8000
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow Guard
variable {M d p H g m : ℕ}

theorem marks_mono {u v : ℕ} (h : u ≤ v) (m : ℕ) :
    markCount m u ≤ markCount m v := by
  unfold markCount scanCount stableCost sortSteps layerSize countPair packedSize
  rw [sweep_count,sweep_count]
  gcongr

theorem Guard.Scale.scans (h : Scale M d p H) :
    2*M*(10000*QueryKey.size (2*M) d^3+2) ≤ M*H^16 := by
  have h₀ := Nat.pow_le_pow_left h.bits.2.2.2.2.2 3
  have hh := h.level
  have h₁ : 1 ≤ H^6 := Nat.one_le_pow _ _ (by omega)
  have h₂ : 10000*QueryKey.size (2*M) d^3+2 ≤ 80002*H^6 := by
    linarith only [h₀,h₁]
  have ht := Nat.mul_le_mul_left M
    (lift_degree (s:=10) (c:=160004) (t:=6) h.level (by decide))
  norm_num only [Nat.reduceAdd] at ht
  linarith only [ht,Nat.mul_le_mul_left (2*M) h₂]

namespace TurnPort

theorem word_bound (hm : 0 < M) (hg : g ≤ Nat.clog 2 M) (d : ℕ) :
    TurnPair.width M g ≤ QueryKey.keyBits (2*M) d := by
  have he := turnWidth_le hm hg
  have hk : Nat.clog 2 (4*M) ≤ Nat.clog 2 (2*M+1)+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) (2*M+1)
    omega
  unfold turnWidth at he
  unfold QueryKey.keyBits
  omega

theorem key_bound (h : Scale M d p H) (hg : g ≤ Nat.clog 2 M) :
    cost M g ≤ M*H^17 := by
  have hh := h.level
  have hm := h.positive
  have hw := word_bound hm hg d
  have hk := (Site.keys_bound (m:=2*M) (d:=d) (k:=0) (by omega) (Nat.zero_le _)).trans h.scans
  have hu := (marks_mono hw (2*M)).trans ((Nat.le_add_left _ _).trans hk)
  have h₁ := h.sites
  have h₂ := Nat.clog_mono_right 2 (show 4*M ≤ 6*M+1 by omega)
  have hv : turnCost M g ≤ M*H^16 := by
    have hc := lift_degree (c:=36) (s:=14) (t:=2) hh (by decide)
    norm_num only [Nat.reduceAdd] at hc
    exact (turnCost_le hm hg).trans (((Nat.mul_le_mul_left _ (show Nat.clog 2 (4*M)+1 ≤ H^2 by omega))).trans
      (by linarith only [Nat.mul_le_mul_left M hc]))
  have hs := Nat.mul_le_mul_left M (lift_degree (c:=4) (s:=1) (t:=16) hh (by decide))
  norm_num only [Nat.reduceAdd] at hs
  have ha : 1 ≤ M*H^16 := Nat.mul_pos hm (Nat.pow_pos (by omega))
  unfold cost
  linarith only [hu,hv,hs,ha]

theorem bound (h : Scale M d p H) (hg : g ≤ Nat.clog 2 M) :
    charge M p d g ≤ M*H^40 := by
  have hh := h.level
  have hn : 0 < H := by omega
  have h₀ := h.header_bound
  have h₁ := (key_bound h hg).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hn (by decide : 17 ≤ 20)))
  have h₂ := h.tape
  have h₃ := OrderingInverse.back_rate M p d
  have h₄ := Nat.mul_le_mul_left M (lift_degree (s:=14) (t:=20) (c:=5) hh (by decide))
  norm_num only [Nat.reduceAdd] at h₄
  have h₅ := h.two_bound (le_refl d) (le_refl d) (Bus.keep p M)
  have h₆ := Nat.mul_le_mul_left M (lift_degree (s:=27) (t:=7) (c:=3) hh (by decide))
  norm_num only [Nat.reduceAdd] at h₆
  have h₇ := Nat.mul_le_mul_left M (Nat.pow_le_pow_right hn (by decide : 4 ≤ 7))
  unfold charge
  refine h.gates (s:=34) (by decide)
    (h₀.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide)))) ?_ ?_ ?_
  · apply h₅.trans
    linarith only [h₀.1,h₆,h₇]
  · linarith only [h₁,h₂,h₄,Nat.zero_le (M*H^20)]
  · linarith only [h₁,h₂,h₃,h₄]

end TurnPort
end FourierSchur.RegisterLoading

end
end

-- Register Loading Cut Bus
section

/-! The two generated tapes and their exact controlled clean gate list.
The off branch and every occupied length are executed by the same list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Cut
open Model InteractionLayerNext CircuitPrinter InteractionLayerGeneral
open InteractionLayerShare (Positive ordering)
open InteractionLayerLink (Strips full lift_level lift_regular lift_static static_of_cut)
open InteractionLayerEvolve (fiber clocks cut_bound)
open PrefixCoordinates (Sites)
open OrderingInverse
open scoped Classical
variable {H M d i : ℕ} {en : Panel.Field}

def gates (p m D : ℕ) (en : Panel.Field) (hm : 0 < M) (hd : 0 < d) :=
  Guard.build M (Front.rule p m D en hm hd) (Back.rule p m (Bus.keep p M) hm hd)

def charge (M p d m : ℕ) :=
  Guard.fee M (Bus.size p M d) (Front.finish M p d m) (Front.steps M p d m) (Back.steps M p d)

theorem trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N D : ℕ} {δ : ℝ}
    (p m k : ℕ) (en : Panel.Field) (hm : 0 < M) (hd : 0 < d) :
    Trace V lib N M d D (charge M p d m) δ (gates p m k en hm hd) [] :=
  Guard.trace M (Front.rule p m k en hm hd) (Back.rule p m (Bus.keep p M) hm hd)

theorem carried (H : ℕ) (hm : 0 < M) (hd : 1 < d) (τ : ℝ)
    {rs : Strips M d} (ha : Panel.Assigned rs en i) :
    RegisterBus.basisPort (arms M (i/Nat.clog 2 d) en) (headerAt H en τ)
      (cutOutput H i en τ rs)
      (gates (Slot.bits H) (i%Nat.clog 2 d) (i/Nat.clog 2 d) en hm (by omega : 0 < d)).2 := by
  have hd' : 0 < d := by omega
  let p := Slot.bits H
  let m := i%Nat.clog 2 d
  let w := i/Nat.clog 2 d
  let r := Front.rule p m w en hm hd'
  let b := Back.rule p m (Bus.keep p M) hm hd'
  have hl (k : Positive M) : QueryCutLevel.Level m (full rs k) :=
    lift_level (k:=k.val) (ha.depth k)
  have hs (k : Positive M) : QueryKey.Static (full rs k) :=
    lift_static (k:=k.val) (static_of_cut (ha.cuts k))
  have hr (k : Positive M) : QuerySegmentsStatic.Regular Prod.fst (full rs k) :=
    lift_regular (k:=k.val) (ha.cuts k).1
  have ht (c : Bool) : -(if c then τ else 0) = (if c then -τ else 0) := by cases c <;> simp
  have hp : 0 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hd)
  have hu : m ≤ Nat.clog 2 d := (Nat.mod_lt _ hp).le
  refine Guard.port (r:=r) (s:=b) ?_ ?_
  · intro k x
    have hz := cut_bound (ordering M) (hl k) (hs k) (hr k) x
    have hf := Front.rule_maps (p:=p) hm hd' (hl k) (hs k)
      (e:=ordering M) (x:=x) rfl hz (hr k) (k:=k.val) (ha.matches hd k)
      (en k.val.val) (if en k.val.val then τ else 0) (arms M w en k)
    rw [ht] at hf
    exact hf
  · intro k x
    have hz := cut_bound (ordering M) (hl k) (hs k) (hr k) x
    exact Back.rule_maps (p:=p) hm hd' hu (hl k) (hs k) (e:=ordering M)
      (x:=x) rfl hz (hr k) (clocks (if en k.val.val then -τ else 0))
      (keep H w en en τ ((),k))

section
open A2TM EffectiveLibraryBits
variable {M d p m D : ℕ → ℕ} {en : ℕ → Panel.Field}
theorem printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (hD : Fast D)
    (hen : Panel.FieldFast (fun z : ℕ => en z.unpair.1))
    (hM : ∀ q, 0 < M q) (h₀ : ∀ q, 0 < d q) :
    Printed (fun q => gates (p q) (m q) (D q) (en q) (hM q) (h₀ q)) :=
  Guard.printed (r:=fun q => Front.rule (p q) (m q) (D q) (en q) (hM q) (h₀ q))
    (s:=fun q => Back.rule (p q) (m q) (Bus.keep (p q) (M q)) (hM q) (h₀ q))
    hm (Bus.size_fast hp hm hd) (Front.finish_fast hm hp hd he)
    (Front.steps_fast hm hp hd he) (Back.steps_fast hm hp hd)
    (Front.rule_printed (on:=en) hm hp hd he hD hen hM h₀)
    (Back.rule_printed hm hp hd he (Bus.keep_fast hp hm) hM h₀)

end
end FourierSchur.RegisterLoading.Cut

end
end

-- Register Loading Device
section

/-! A single loader for every scheduled item, with capped binary
parameters on invalid addresses as required by a total printer. -/
set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Device
open Model InteractionLayerNext CircuitPrinter InteractionLayerGeneral
open InteractionLayerLedger.Comb (enumerate)
open RegisterBus.Schedule (Timing enabled active least slots)
open A2TM EffectiveLibraryBits
open scoped Classical
def side (a : ℕ) := decide (a = (finTwoEquiv.symm true).val)
theorem side_read (b : Bool) : side (finTwoEquiv.symm b).val = b := by
  cases b <;> rfl

def sites (z : ℕ) := max 1 (reqM (requestAt z))
def width (z : ℕ) := max 1 (reqd (requestAt z))
theorem hs (z : ℕ) : 0 < sites z := Nat.lt_of_succ_le (le_max_left 1 _)
theorem hw (z : ℕ) : 0 < width z := Nat.lt_of_succ_le (le_max_left 1 _)

variable [Timing]

def turning (L z : ℕ) :=
  let M := sites z
  let d := width z
  let s := bandAt z
  TurnPort.gates (hs z) (slots L z) d (min (group M d s) (Nat.clog 2 M))
    (min (stage M d s) (Nat.clog 2 M)) (digit M d s) (side (arm M d s))

def cutting (L z : ℕ) :=
  let d := width z
  let i := cell (sites z) d (bandAt z)
  Cut.gates (slots L z) (i%Nat.clog 2 d) (i/Nat.clog 2 d) (enabled z) (hs z) (hw z)

def loader (L : ℕ) : Family :=
  InteractionLayerNext.pick (fun z => isTurn (sites z) (width z) (bandAt z)) (turning L) (cutting L)

omit [Timing] in
theorem sites_fast : Fast sites :=
  SmallUniform.max_fast (fast_const 1) (reqM_fast.comp requestAt_fast)
omit [Timing] in
theorem width_fast : Fast width :=
  SmallUniform.max_fast (fast_const 1) (reqd_fast.comp requestAt_fast)

theorem printed (L : ℕ) : Printed (loader L) := by
  have hm := sites_fast
  have hd := width_fast
  have hb := bandAt_fast
  have hp := RegisterBus.Schedule.slots_fast L
  have hg := bandShift_small hm (group_fast hm hd hb)
  have he := bandShift_small hm (stage_fast hm hd hb)
  have hc := EffectiveLibraryBinary.nat_eq.comp ((arm_fast hm hd hb).pair
    (fast_const (finTwoEquiv.symm true).val))
  have ht := cell_fast hm hd hb
  have h₀ := InteractionLayerWindow.clog_fast.comp hd
  have hq : Panel.FieldFast (fun z : ℕ => enabled z.unpair.1) :=
    fun {_} hi => RegisterBus.Schedule.enabled_fast TMPair.unpair.fst hi
  exact pick_printed (isTurn_fast hm hd hb)
    (TurnPort.printed hm hp hd hg he (digit_fast hm hd hb) hc hs)
    (Cut.printed (en:=enabled) hm hp hd (rem_fast ht h₀) (quot_fast ht h₀) hq hs hw)

variable {L N M d w D a b i j r c s : ℕ}

theorem at_key (L i j r c s : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 0 < d) :
    loader L (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then
        TurnPort.gates hM (Slot.bits (L*N)) d (min (group M d s) (Nat.clog 2 M))
          (min (stage M d s) (Nat.clog 2 M)) (digit M d s) (side (arm M d s))
      else Cut.gates (Slot.bits (L*N)) (cell M d s%Nat.clog 2 d) (cell M d s/Nat.clog 2 d)
          (active N M d r c s) hM hd := by
  have he : enabled (itemKey (request N M d w D a b) i j r c s) = active N M d r c s :=
    funext fun _ => RegisterBus.Schedule.node_active hN _
  simp only [loader,InteractionLayerNext.pick,turning,cutting,he,sites,width,slots,requestAt_itemKey,bandAt_itemKey,
    reqM_request,reqd_request,reqN_request,max_eq_right (show 1 ≤ M from hM),max_eq_right (show 1 ≤ d from hd)]

theorem turns (L : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d) :
    Guard.TurnRows (loader L) (L*N) N M d w D a b hd := by
  intro i j r c g b e l s z en τ
  obtain ⟨h,_,ha,he,hl⟩ := CircuitPrinter.turn_eq (d:=d) g b e l
  unfold z s
  rw [at_key _ _ _ _ _ _ hN hM hd,if_pos h,ha,he,hl,group_eq,side_read]
  have hg : g.val ≤ Nat.clog 2 M := Nat.le_of_lt_succ g.isLt
  have he' : e.val ≤ Nat.clog 2 M := Nat.le_of_lt_succ e.isLt
  rw [min_eq_left hg,min_eq_left he']
  exact TurnPort.basis hM hd (L*N) g.val e.val l.val b en τ

theorem splits (L : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 < d) :
    Guard.CutRows (loader L) (L*N) N M d w D a b := by
  intro i j r c g l p s z en τ rs ha
  obtain ⟨h,hi,_,_⟩ := CircuitPrinter.cut_eq g l p
  unfold z s
  rw [at_key _ _ _ _ _ _ hN hM (by omega),h,if_neg (by decide),hi]
  exact Cut.carried _ hM hd τ ha

end FourierSchur.RegisterLoading.Device

end
end

-- Main Swap Cut Price
section

/-! Width, retained panel, key reconstruction and inverse cleanup
of the complete cut branch are all charged on the physical item. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.RegisterLoading.Cut
open CircuitPrinter OrderingInverse
open Guard
variable {M d p H m : ℕ}

theorem setup (h : Scale M d p H) : Front.headFee M ≤ M*H^8 := by
  have hh := h.level
  have hm := h.positive
  have hr := h.sites
  have hv : 16 ≤ H^2 := Nat.pow_le_pow_left hh 2
  have hw : Nat.clog 2 (M+1)+1 ≤ H^2 := h.bits.1
  have ht : Nat.clog 2 M + 1 ≤ H^2 := h.bits.2.1
  have hp : Panel.head M ≤ H^2 := (Nat.clog_mono_right 2
    (show 2*M+1 ≤ 6*M+1 by omega)).trans (by omega)
  have hc (b : ℕ) (hb : b ≤ H^2+3) :
      RegisterBus.Clock.fee (Nat.clog 2 (M+1)) b ≤ 12*H^2 := by
    unfold RegisterBus.Clock.fee
    omega
  have ha := Nat.mul_le_mul (hc 1 (by omega)) (show M+1 ≤ 2*M by omega)
  have hb := Nat.mul_le_mul (hc (Panel.head M+3) (by omega)) ht
  have hs : H^2 ≤ H^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hz : Panel.span (Nat.clog 2 (M+1)) (Panel.head M+3) (Nat.clog 2 M) ≤
      18*H^4 := by
    unfold Panel.span RegisterBus.Clock.count
    linarith only [hb,hs,hp,hv]
  have hl := Nat.mul_le_mul_left M (lift_degree (c:=64) (s:=4) (t:=4) hh (by decide))
  norm_num only [Nat.reduceAdd] at hl
  have hn : 1 ≤ M*H^4 := Nat.mul_pos hm (Nat.pow_pos (by omega))
  unfold Front.headFee Panel.cost Panel.fee RegisterBus.Clock.count
  linarith only [hl,ha,Nat.mul_le_mul_right (2*M) hz,hn,Nat.mul_le_mul_left M hs]

theorem size_bound (h : Scale M d p H) (hd : 0 < d) (m : ℕ) :
    Front.finish M p d m ≤ M*H^34 := by
  have hh := h.level
  have hn : 0 < H := by omega
  have he := h.two_bound (Front.lo hd m).2 (Front.hi hd m).2
    (InteractionLayerEvolve.cutWidth (Bus.keep p M) M d)
  rw [tag_width] at he
  have hs := h.bits.2.2.2.2
  have hw := (QueryKey.keyBits_le (2*M) d).trans (Nat.mul_le_mul_left 3 hs.2)
  have hv : 16 ≤ H^2 := Nat.pow_le_pow_left hh 2
  have hu := Nat.mul_le_mul_left (2*M)
    (show QueryKey.keyBits (2*M) d+1 ≤ 7*H^2 by omega)
  have hz := Nat.mul_le_mul_left (2*M) hs.1
  have ht := Nat.mul_le_mul_left M (Nat.pow_le_pow_right hn (by decide : 2 ≤ 7))
  have hb := Nat.mul_le_mul_left M (Nat.pow_le_pow_right hn (by decide : 4 ≤ 7))
  have hl := Nat.mul_le_mul_left M (lift_degree (c:=19) (s:=27) (t:=7) hh (by decide))
  norm_num only [Nat.reduceAdd] at hl
  unfold Front.finish
  rw [tag_width]
  apply he.trans
  linarith only [hu,hz,ht,hb,hl,h.header_bound.1]

theorem bound (h : Scale M d p H) (hd : 0 < d) (hm : m ≤ Nat.clog 2 d) :
    charge M p d m ≤ M*H^40 := by
  have hh := h.level
  have hn : 0 < H := by omega
  have h₁ := (setup h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    (by decide : 8 ≤ 22)))
  have h₂ := h.tape.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    (by decide : 20 ≤ 22)))
  have h₃ := h.scans.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    (by decide : 16 ≤ 22)))
  have h₄ := Nat.mul_le_mul_left M (lift_degree (c:=12) (s:=12) (t:=22) hh (by decide))
  norm_num only [Nat.reduceAdd] at h₄
  have h₅ : 1 ≤ M*H^22 := Nat.mul_pos h.positive (Nat.pow_pos hn)
  unfold charge
  refine h.gates (s:=34) (by decide)
    (h.header_bound.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide))))
    (size_bound h hd m) ?_ ?_
  · unfold Front.steps
    linarith only [h₁,h.front hm,h₄,h₅]
  · apply (Back.steps_bound h.positive p d).trans
    linarith only [h₂,h₃,h₄,h₅]

end FourierSchur.RegisterLoading.Cut

end
end

-- Register Loading Charge
section

/-! No application-dependent constants are required to scale the physical
clock: the fixed public threshold also bounds the bits per unit of time. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading.Device
open Model InteractionLayerNext CircuitPrinter InteractionLayerGeneral
open RegisterBus.Schedule (Timing)
variable {N M d D : ℕ}

def minimum := max 4 (Slot.bits 1)

theorem scales (r : ℕ) (hn : minimum ≤ N) (hm : 0 < M) (hd : d ≤ D)
    (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N) :
    Guard.Scale M d (Slot.bits (multiplier r*N)) (multiplier r*N) := by
  let H := multiplier r * N
  have hh : N ≤ H := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have he : (N:ℝ) ≤ H := Nat.cast_le.mpr hh
  have hs : 4 ≤ H := (le_max_left _ _).trans (hn.trans hh)
  refine ⟨hs,hm,Guard.radix hs (hM.trans (Real.exp_le_exp.mpr he)),
    Guard.radix hs ((Nat.cast_le.mpr hd).trans (hD.trans (Real.exp_le_exp.mpr he))),?_⟩
  rw [Slot.bits_linear,pow_two]
  exact Nat.mul_le_mul_right _ ((le_max_right _ _).trans (hn.trans hh))

variable [Timing] {w a b : ℕ}
open RegisterBus.Schedule (least active)

def price (M p d s : ℕ) :=
  if isTurn M d s then TurnPort.charge M p d (min (group M d s) (Nat.clog 2 M))
  else Cut.charge M p d (cell M d s % Nat.clog 2 d)

theorem charged (L i j r c s : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 0 < d) :
    boundedAt (loader L) (itemKey (request N M d w D a b) i j r c s)
      (price M (Slot.bits (L*N)) d s) := by
  let within := fun (c : Σ n, Circuit n) (b : ℕ) => c.1 ≤ b ∧ c.2.length ≤ b
  change within (loader L (itemKey (request N M d w D a b) i j r c s))
    (price M (Slot.bits (L*N)) d s)
  rw [at_key L _ _ _ _ _ hN hM hd,price]
  let p := Slot.bits (L*N)
  by_cases ht : isTurn M d s = true
  · simp only [if_pos ht]
    let g := min (group M d s) (Nat.clog 2 M)
    let e := min (stage M d s) (Nat.clog 2 M)
    let l := digit M d s
    let x := side (arm M d s)
    exact Guard.price M (TurnPort.encode hM p d g e l x) (TurnPort.recover hM p d g e l x)
  · simp only [if_neg ht]
    let m := cell M d s % Nat.clog 2 d
    let u := cell M d s / Nat.clog 2 d
    exact Guard.price M (Front.rule p m u (active N M d r c s) hM hd)
      (OrderingInverse.Back.rule p m (Bus.keep p M) hM hd)

end FourierSchur.RegisterLoading.Device

end
end

-- Main Physical Tariff
section

/-! The installed device uses the integer ratio floor(M/D)+1. Its inflated
price is applied only to the expanded gate count. In particular, G has the
same exponent for every admissible pair, including M < D. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open InteractionLayerNext (Installed Layer61 Rows52)
open TransformReduction (LocalRates Machine)
open EffectiveLibraryBits (Fast)
open scoped Classical

def hardware (V : Machine) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N →
    (D:ℝ) ≤ Real.exp N →
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      Installed V lib N M D G ((M/D+1)^3 * R) δ

theorem charge {M D R L t : ℕ} (hL : 2 ≤ L) (hR : R ≤ (L^2)^t) :
    (((M / D + 1)^3 * R : ℕ) : ℝ) ≤ max 1 ((M:ℝ)/D) ^ (3:ℝ) * (L:ℝ)^(2*t+3) := by
  have hd : ((M/D:ℕ):ℝ) ≤ (M:ℝ)/D := by
    by_cases h : D = 0
    · simp [h]
    rw [le_div_iff₀ (by positivity : 0 < (D:ℝ))]
    exact_mod_cast Nat.div_mul_le_self M D
  let H := max 1 ((M:ℝ)/D)
  have hq : ((M / D + 1:ℕ):ℝ) ≤ 2*H := by
    rw [Nat.cast_add,Nat.cast_one,two_mul]
    exact add_le_add (hd.trans (le_max_right _ _)) (le_max_left _ _)
  have hr : (R:ℝ) ≤ (L:ℝ)^(2*t) := by
    rw [pow_mul]
    exact_mod_cast hR
  have h₂ : (2:ℝ) ≤ L := by exact_mod_cast hL
  rw [Nat.cast_mul,Nat.cast_pow,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,pow_add]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 3) hr
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  calc
    (2*H)^3 * (L:ℝ)^(2*t) = H^3 * ((L:ℝ)^(2*t) * 2^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₂ 3)
        (by positivity)) (by unfold H; positivity)

theorem tariff {V : Machine} {t K L : ℕ} (h : hardware V t K)
    (hL : 2 ≤ L) (hK : K ≤ L^2) : LocalRates V t L 3 (2*t+3) := by
  intro M D hm hM harea hD
  have hd : 1 ≤ D := by
    by_contra! hn
    have h0 : D = 0 := by omega
    simp [h0] at harea
    omega
  have hsq : L ≤ L^2 := by nlinarith
  obtain ⟨lib,G,R,δ,hg,hr,hi⟩ := h _ hK M D hm hd
    (hM.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hsq))) hD
  exact ⟨lib,G,_,δ,hg,charge hL hr,hi⟩

end FourierSchur.MainPhysical

end
end

-- Main Physical Basis
section

/-! The public precision and the actual device clock stay linearly related.
At zero capacity the gates are empty and no slot is invoked. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerGeneral
open InteractionLayerNext (Printed request)
open EffectiveLibraryBits (Fast)
open scoped Classical
variable {V : Machine} {K t L M d w D e : ℕ} {A C p h : ℝ}

theorem clock_fit (hx : Range C p L M d w D h) (hL : 1 ≤ L) (A : ℝ) :
    let N := scale A C p * L
    L ≤ N ∧ ((max 1 M : ℕ) : ℝ) ≤ Real.exp N ∧ (D:ℝ) ≤ Real.exp N := by
  intro N
  obtain ⟨h₁,_,_,_,h₂⟩ := clock A (sizeRate C) ⌈p⌉₊ L
  obtain ⟨hm,hd,_⟩ := stretch (hx.input hL) A
  have he : Real.exp (analytic A (sizeRate C) L) ≤ Real.exp N :=
    Real.exp_le_exp.mpr (Nat.cast_le.mpr h₂)
  refine ⟨h₁.trans h₂,?_,hd.trans he⟩
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (Real.one_le_exp (Nat.cast_nonneg _)) (hm.trans he)

def operative (V : Machine) (t : ℕ) (A C p : ℝ) (L M d w D e : ℕ) (h : ℝ)
    (v : Σ n, Circuit n) : Prop :=
  let N := scale A C p * L
  ∃ (lib : Library) (G R : ℕ) (δ : ℝ),
    G ≤ N^t ∧ R ≤ N^t ∧ δ ≤ Real.exp (-required A C p*L) ∧
    let rate := (max 1 M / D + 1)^3 * R
    Ready V lib N M D G rate δ ∧ Result V lib N M d w D L rate e A h v ∧
    Calls V lib N M d D G (M*L^e) δ v

theorem operate {v : Σ n, Circuit n}
    (hi : hardware V t K) (hx : Range C p L M d w D h)
    (hL : 1 ≤ L) (hK : K ≤ L) (hv : Certified V A C p t L M d w D e h v) :
    operative V t A C p L M d w D e h v := by
  unfold operative
  intro N
  obtain ⟨hn,hm,hd⟩ := clock_fit hx hL A
  obtain ⟨lib,G,R,δ,hg,hr,hs⟩ := hi N (hK.trans hn) (max 1 M) D
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M)) (hx.alphabet.trans hx.letters) hm hd
  have hδ : δ ≤ Real.exp (-required A C p*L) := by
    rw [(precision A C p L).2.1]
    exact hs.2.1
  let rate := (max 1 M / D + 1)^3 * R
  have he : Ready V lib N M D G rate δ := by
    intro hp
    have hh : Ready V lib N (max 1 M) D G rate δ := ready_of_installed hs
    rw [max_eq_right hp] at hh
    exact hh hp
  exact ⟨lib,G,R,δ,hg,hr,hδ,he,hv lib G rate δ hg hδ he⟩

theorem basis (hi : hardware V t K) (ht : 2 ≤ t) (A C p : ℝ) :
    ∃ (L₀ e : ℕ) (T : Machine), Fast (fun q => (T q).1) ∧ 0 < required A C p ∧
    ∀ L ≥ L₀, ∀ M d w D a b : ℕ, 0 < b →
      let h := -((a:ℝ)/b)
      Range C p L M d w D h →
      operative V t A C p L M d w D e h (T (request L M d w D a b)) := by
  obtain ⟨B,e,T,hf,ha,hb⟩ := lemma_6_1 V A C p ht
  refine ⟨max B (max 1 K),e,T,hf,ha,?_⟩
  intro L hl M d w D a b hp h hx
  exact operate hi hx (by omega) (by omega) (hb L (by omega) M d w D a b hp hx)

end FourierSchur.MainPhysical

end
end

-- Main Physical Digital
section

/-! Apply one hardware supply at the public clock. The fee for expanding
a device may depend on capacity; the layout charge does not. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open InteractionLayerGeneral (target sizeRate coefficient factor analytic slotBits_linear fixed_rate)
open TransformReduction (Machine)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {V : Machine} {A C p : ℝ} {M d w D a t L K : ℕ}

def rate (A C p : ℝ) := coefficient A (sizeRate C) (⌈p⌉₊+1)

def stretchFactor (A C p : ℝ) := factor A (sizeRate C) (⌈p⌉₊+1)

theorem fixed (A C p : ℝ) :
    0 < rate A C p ∧ 0 < stretchFactor A C p ∧ ∀ L : ℕ,
      frequency A C p L = stretchFactor A C p * L ∧
      slotBits (frequency A C p L) = slotBits 1 * stretchFactor A C p * L ∧
      Real.exp (-rate A C p * L) =
        Real.exp (-QueryPulseThreshold.callExponent target 1 10 * frequency A C p L) := by
  refine ⟨InteractionLayerGeneral.coefficient_pos ..,?_,fun L => ⟨rfl,slotBits_linear ..,
    (fixed_rate A (sizeRate C) (⌈p⌉₊+1) L).symm⟩⟩
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

def Realized (V : Machine) (t : ℕ) (A C p : ℝ)
    (L M d w D a : ℕ) (hd : 1 ≤ d) : Prop :=
  let N := frequency A C p L
  let τ := bits a D L p
  ∃ (lib : Library) (G R : ℕ) (δ : ℝ),
    G ≤ N^t ∧ R ≤ N^t ∧ δ ≤ Real.exp (-rate A C p * L) ∧
    (0 < M → Installed V lib N M D G ((M/D+1)^3 * R) δ) ∧
    Exact V lib N M d D G δ (allInputs τ hd M w (fun _ => 0))
      (allInputs τ hd M w (fun j => -magnitude τ j))
      (M * L^total ⌈p⌉₊ t) (Real.exp (-A*L))

theorem install (hi : hardware V t K) (ht : 2 ≤ t)
    (hl : start A C p t ≤ L) (hK : K ≤ L)
    (hd : 1 ≤ d) (hj : d ≤ D) (hw : w ≤ D) (hm : M ≤ D^2) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ha : a ≤ L^t) :
    Realized V t A C p L M d w D a hd := by
  have hL : 1 ≤ L := by
    have hh : 88 ≤ start A C p t := (le_max_left ..).trans (le_max_left ..)
    omega
  let N := frequency A C p L
  have hbase : InteractionLayerGeneral.Range C p L M d w D 0 :=
    ⟨hd,hj,hw,hm,hD,by norm_num,le_rfl,by rw [abs_zero,mul_zero]; positivity⟩
  obtain ⟨h₁,_,_,_,h₂⟩ := InteractionLayerGeneral.clock A (sizeRate C) (⌈p⌉₊+1) L
  obtain ⟨hM,hD',_⟩ := InteractionLayerGeneral.stretch (hbase.input hL) A
  have hmax : ((max 1 M : ℕ):ℝ) ≤ Real.exp N := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (Real.one_le_exp (Nat.cast_nonneg _))
      (hM.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr h₂)))
  obtain ⟨lib,G,R,δ,hg,hr,hh⟩ := hi N (hK.trans (h₁.trans h₂))
    (max 1 M) D (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (hd.trans hj)
    hmax (hD'.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr h₂)))
  have hdlt : δ ≤ Real.exp (-rate A C p * L) := by
    rw [((fixed A C p).2.2 L).2.2]
    exact hh.2.1
  have hi' : 0 < M → Installed V lib N M D G ((M/D+1)^3 * R) δ := by
    intro hp
    rwa [max_eq_right hp] at hh
  exact ⟨lib,G,R,δ,hg,hr,hdlt,hi',binary_all hl hd hj hw hm hD ht hg (fun h _ => hi' h) ha⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Receive
section

/-! Deployment of the chronological machine. Physical estimates belong
to the emitted gates. Reindexing by the register order is used only to
interpret the columns in the original formal statement. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open MainPhysical (PhysicalAction interpret inModel inModel_trace inModel_acts
  hardware operative clock_fit)
open QueryPulseThreshold (threshold)
open InteractionLayerNext.Order (adapter)
open scoped Classical

variable {V U : Family} {lib : Library} {A C p δ h : ℝ}
  {N H M d w D a b G R s r L K J t e : ℕ} {v : Σ n, Circuit n}

/-- Single-item input to the emitter. No conditions on the signed
phase script, the ordered process or its endpoints occur here. -/
def Tables (V U : Family) (r s t J : ℕ) : Prop :=
  ∀ N ≥ J, threshold target 1 r ≤ N →
    ∀ M d w D a b : ℕ, ∀ [Nonempty (Fin d)], 0 < M → ∀ hd : 2 ≤ d, d ≤ D →
    w ≤ D → M ≤ D^2 → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
    0 < a → a ≤ b → (D:ℝ)*|-((a:ℝ)/b)| ≤ (N:ℝ)^r →
    ∀ lib G R δ, G ≤ (multiplier r*N)^t →
      Installed V lib (multiplier r*N) M D G R δ →
        SlotTable V U lib N (multiplier r*N) M d w D a b r s δ (Nat.le_trans (by decide) hd)

theorem action_mono {ε η : ℝ} (hv : PhysicalAction v M d w h ε) (he : ε ≤ η) :
    PhysicalAction v M d w h η := by
  intro hd
  obtain ⟨hx,hy,ha⟩ := hv hd
  refine ⟨hx,hy,?_⟩
  intro I inst f c
  obtain ⟨e,q⟩ := ha I f c
  exact ⟨e,q.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

def startAt (A C p : ℝ) (J K : ℕ) :=
  max (max (max J K) (max 1 (dilation A (sizeRate C))))
      (max (threshold target 1 ⌈p⌉₊) phaseCeiling)

def exponentAt (p : ℝ) (s : ℕ) := 2*estimate ⌈p⌉₊ s

def Physical (V : Family) (lib : Library) (H M d w D L G R e : ℕ)
    (A h δ : ℝ) (v : Σ n, Circuit n) : Prop :=
  let B := M*L^e
  (∃ l, Trace V lib H M d D B (cap M D L e) v l) ∧
  Calls V lib H M d D G B δ v ∧ v.2.length ≤ B*(1+R) ∧
  PhysicalAction v M d w (Real.exp (-Real.pi*h)) (Real.exp (-A*L))

theorem empty_result (V : Family) (lib : Library) (H d w D L R G e : ℕ) (δ A h : ℝ) :
    Physical V lib H 0 d w D L G R e A h δ (idle 0 d) ∧
    Result V lib H 0 d w D L R e A h ⟨(idle 0 d).1,inModel 0 d (idle 0 d)⟩ ∧
    Calls V lib H 0 d D G (0*L^e) δ ⟨(idle 0 d).1,inModel 0 d (idle 0 d)⟩ := by
  have hv := vacuum V lib H d w D L R G e δ A h
  have he : (⟨(idle 0 d).1,inModel 0 d (idle 0 d)⟩ : Σ n, Circuit n) = idle 0 d := by
    unfold inModel
    split <;> rfl
  rw [he]
  refine ⟨⟨hv.1.1,hv.2,hv.1.2.1,fun hd => ?_⟩,hv⟩
  exact (Order.acts_iff (Order.pairSize_eq 0 d).le []).mp (hv.1.2.2 hd).1

theorem receive (hu : Tables V U ⌈p⌉₊ s t J) (hs : 4 ≤ s)
    (hl : startAt A C p J K ≤ L) (hb : 0 < b) (hx : Range C p L M d w D (-((a:ℝ)/b)))
    (hg : G ≤ (scale A C p * L)^t) (hi : Installed V lib (scale A C p * L) (max 1 M) D G R δ) :
    let key := request L M d w D a b
    let T := machineAt A C p s U
    let H := scale A C p * L
    let e := exponentAt p s
    let z := -((a:ℝ)/b)
    Physical V lib H M d w D L G R e A z δ (T key) ∧
    Result V lib H M d w D L R e A z (interpret T key) ∧
    Calls V lib H M d D G (M*L^e) δ (interpret T key) := by
  intro key T H e z
  let N := analytic A (sizeRate C) L
  have hL : 1 ≤ L := by unfold startAt at hl; omega
  have hD : dilation A (sizeRate C) ≤ L := by unfold startAt at hl; omega
  have hj : J ≤ L := by unfold startAt at hl; omega
  have hth : threshold target 1 ⌈p⌉₊ ≤ L := by unfold startAt at hl; omega
  have hp : phaseCeiling ≤ L := by unfold startAt at hl; omega
  obtain ⟨hlN,ha,_,hr,_⟩ := clock A (sizeRate C) ⌈p⌉₊ L
  have hrate : H = multiplier ⌈p⌉₊ * N := hr
  have hjr : a ≤ b := by
    have hr' : (a:ℝ) / b ≤ 1 := by linarith [hx.lower]
    have hq := (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mp hr'
    rw [one_mul] at hq
    exact_mod_cast hq
  have hkey : interpret T key = ⟨(T key).1,inModel M d (T key)⟩ :=
    MainPhysical.interpret_request T L M d w D a b
  rw [hkey]
  by_cases hzero : M = 0
  · have hz : T key = idle 0 d := by
      unfold T key
      rw [on_request,emitter,dispatch_idle _ (Or.inl hzero),idle_request,hzero]
    rw [hz,hzero]
    exact empty_result V lib H d w D L R G e δ A z
  have hM : 0 < M := Nat.pos_of_ne_zero hzero
  have hi' : Installed V lib H M D G R δ := by rw [max_eq_right hM] at hi; exact hi
  obtain ⟨hm,hd,hh⟩ := stretch (hx.input hL) A
  have hs' (hm' : 0 < M) (hd' : 2 ≤ d) (ha' : 0 < a) [Nonempty (Fin d)] :
      Installed V lib H M D G R δ ∧
      SlotTable V U lib N H M d w D a b ⌈p⌉₊ s δ hx.alphabet := by
    refine ⟨hi',?_⟩
    rw [hrate]
    exact hu N (hj.trans hlN) (hth.trans hlN) M d w D a b hm' hd' hx.letters hx.width
      hx.capacity hm hd ha' hjr hh.2.2 lib G R δ (by rw [← hrate]; exact hg)
      (by rw [← hrate]; exact hi')
  obtain ⟨⟨l,htr⟩,ho⟩ := ordered (hth.trans hlN) (hp.trans hlN) hs (.inr hrate.ge)
    hx.alphabet hx.letters hm hd hh hs'
  have hc : N^estimate ⌈p⌉₊ s ≤ L^e := by
    rw [show e = 2*estimate ⌈p⌉₊ s from rfl,pow_mul,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right L hD) _
  have hf : cap M D N (estimate ⌈p⌉₊ s) ≤ cap M D L e :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
  have ht : Trace V lib H M d D (M*L^e) (cap M D L e) (T key) l := by
    unfold T key
    rw [on_request]
    exact htr.mono (Nat.mul_le_mul_left M hc) hf
  have hm' : PhysicalAction (T key) M d w (Real.exp (-Real.pi*z)) (Real.exp (-A*L)) := by
    unfold T key
    rw [on_request]
    exact action_mono ho (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg ha))
  have ht' := inModel_trace ht
  have hlen := (hi'.2.2.1 d hx.alphabet hx.letters).prices
  refine ⟨⟨⟨l,ht⟩,eq61 hi' hx.alphabet hx.letters ht,ht.length hlen,hm'⟩,
    ⟨⟨l,ht'⟩,ht'.length hlen,?_⟩,eq61 hi' hx.alphabet hx.letters ht'⟩
  intro hd'
  have act := inModel_acts hm' hd'
  exact ⟨act,(billed_change ht' hi' hx.letters act).2⟩

theorem deployment (hv : hardware V t K) (hU : Printed U)
    (hu : Tables V U ⌈p⌉₊ s t J) (hs : 4 ≤ s) (A C : ℝ) :
    let T := machineAt A C p s U
    Printed T ∧ ∀ L ≥ startAt A C p J K, ∀ M d w D a b : ℕ, 0 < b →
      let z := -((a:ℝ)/b)
      let key := request L M d w D a b
      let e := exponentAt p s
      let H := scale A C p * L
      Range C p L M d w D z →
      operative V t A C p L M d w D e z (interpret T key) ∧
      ∃ lib G R δ, G ≤ H^t ∧ R ≤ H^t ∧ δ ≤ Real.exp (-required A C p*L) ∧
        let rate := (max 1 M / D + 1)^3 * R
        Ready V lib H M D G rate δ ∧ Physical V lib H M d w D L G rate e A z δ (T key) := by
  intro T
  refine ⟨printed hU A C p s,?_⟩
  intro L hl M d w D a b hb z key e H hx
  have hL : 1 ≤ L := by unfold startAt at hl; omega
  have hK : K ≤ L := by unfold startAt at hl; omega
  obtain ⟨hn,hm,hd⟩ := clock_fit hx hL A
  obtain ⟨lib,G,R,δ,hg,hr,hi⟩ := hv H (hK.trans hn) (max 1 M) D
    (Nat.zero_lt_one.trans_le (le_max_left 1 M)) (hx.alphabet.trans hx.letters) hm hd
  have hδ : δ ≤ Real.exp (-required A C p*L) := by
    rw [(precision A C p L).2.1]
    exact hi.2.1
  let rate := (max 1 M / D + 1)^3 * R
  have he : Ready V lib H M D G rate δ := by
    intro hp
    have hh : Ready V lib H (max 1 M) D G rate δ := ready_of_installed hi
    rw [max_eq_right hp] at hh
    exact hh hp
  have hout := receive hu hs hl hb hx hg hi
  exact ⟨⟨lib,G,R,δ,hg,hr,hδ,he,hout.2⟩,⟨lib,G,R,δ,hg,hr,hδ,he,hout.1⟩⟩

end FourierSchur.InteractionLayerGeneral

end
end

-- Main Physical Public Clock
section

/-! Fix the length scale and accuracy once, before any input is given.
The control word is retained. Only the public request is reindexed. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext EffectiveLibraryBits
open SmallUniform (nprod npow)
open CircuitPrinter (Family step)
open InteractionLayerGeneral (sizeRate)
variable {A C p : ℝ} {M d D w L a t n : ℕ} {T : Family}

def externalKey (A C p : ℝ) (q : ℕ) :=
  request (frequency A C p (reqN q)) (reqM q) (reqd q) (reqw q) (reqD q)
    (reqN q ^ ⌈p⌉₊) (reqb q)

theorem at_key (A C p : ℝ) (L M d w D a : ℕ) :
    externalKey A C p (request L M d w D 0 a) =
      request (frequency A C p L) M d w D (L^⌈p⌉₊) a := by
  simp [externalKey]

theorem public_printer (hT : Printed T) (A C p : ℝ) :
    Printed (fun q => complete T (externalKey A C p q)) :=
  (complete_printed hT).reindex (request_fast
    (nprod (fast_const (stretchFactor A C p)) reqN_fast) reqM_fast reqd_fast
    reqw_fast reqD_fast (npow reqN_fast ⌈p⌉₊) reqb_fast)

theorem at_scale (hL : 4 ≤ L) (hf : stretchFactor A C p ≤ L)
    (hd : 1 ≤ d) (hj : d ≤ D) (hw : w ≤ D) (hm : M ≤ D^2)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) :
    let N := frequency A C p L
    L ≤ N ∧ N ≤ L^2 ∧ (M:ℝ) ≤ Real.exp N ∧ (D:ℝ) ≤ Real.exp N ∧
    0 < L^⌈p⌉₊ ∧ 4*((L^⌈p⌉₊ : ℕ):ℝ) ≤ (N:ℝ)^(⌈p⌉₊+1) ∧
    Real.exp (-3*N) ≤ Real.exp (-A*L) := by
  intro N
  have hx : InteractionLayerGeneral.Range C p L M d w D 0 :=
    ⟨hd,hj,hw,hm,hD,by norm_num,le_rfl,by rw [abs_zero,mul_zero]; positivity⟩
  obtain ⟨hl,ha,_,_,hn⟩ := InteractionLayerGeneral.clock A (sizeRate C) (⌈p⌉₊+1) L
  obtain ⟨hM,hD',_⟩ := InteractionLayerGeneral.stretch (hx.input (by omega)) A
  have hLN : L ≤ N := hl.trans hn
  have he := Real.exp_le_exp.mpr (Nat.cast_le.mpr hn : (_:ℝ) ≤ N)
  refine ⟨hLN,?_,hM.trans he,hD'.trans he,pow_pos (by omega) _,?_,?_⟩
  · rw [pow_two]
    exact Nat.mul_le_mul_right L hf
  · have hh : 4*(L^⌈p⌉₊) ≤ N^(⌈p⌉₊+1) := by
      rw [pow_succ, mul_comm 4]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hLN _) (hL.trans hLN)
    exact_mod_cast hh
  · apply Real.exp_le_exp.mpr
    have hA : A*L ≤ (N:ℝ) := ha.trans (Nat.cast_le.mpr hn)
    linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem control_bound (hL : 1 ≤ L) (j : Words a D L p) :
    (D:ℝ)*RetainedRegisters.magnitude (bits a D L p) j ≤ ((L^⌈p⌉₊:ℕ):ℝ) := by
  have hr := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL : (1:ℝ) ≤ L)
    (Nat.le_ceil p)
  rw [Real.rpow_natCast] at hr
  rw [Nat.cast_pow]
  exact j.property.2.trans hr

theorem public_error {c : Σ n, Circuit n} {x y : Space n} {δ ε : ℝ}
    (h : step c x y δ) (he : δ ≤ ε) : step c x y ε := by
  obtain ⟨hl,hr⟩ := h
  exact ⟨hl,hr.trans he⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Family
section

set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open TransformReduction (Machine)

theorem widen {V : Machine} {t K : ℕ} (hi : hardware V t K) (p : ℕ) :
    hardware V (max t p) (max K 1) := by
  intro N hN M D hm hd hM hD
  obtain ⟨hk,hpos⟩ := max_le_iff.mp hN
  obtain ⟨lib,G,R,δ,hg,hr,h⟩ := hi N hk M D hm hd hM hD
  have he : N^t ≤ N^(max t p) := Nat.pow_le_pow_right hpos (le_max_left _ _)
  exact ⟨lib,G,R,δ,hg.trans he,hr.trans he,h⟩

def Coherent (V : Machine) (A C p : ℝ) (u L₀ t : ℕ) : Prop :=
  0 < rate A C p ∧ 0 < stretchFactor A C p ∧ ∀ L ≥ L₀, ∀ M d w D a : ℕ,
    ∀ hd : 1 ≤ d, d ≤ D → w ≤ D → M ≤ D^2 → (D:ℝ) ≤ Real.exp (C*L) → a ≤ L^u →
      Realized V t A C p L M d w D a hd

theorem family {V : Machine} {t K : ℕ} (hi : hardware V t K)
    (A C p : ℝ) (u : ℕ) :
    ∃ L₀ t' : ℕ, Coherent V A C p u L₀ t' := by
  let t' := max t (max u 2)
  refine ⟨max (start A C p t') (max K 1),t',(fixed A C p).1,(fixed A C p).2.1,?_⟩
  intro L hl M d w D a hd hj hw hm hD ha
  obtain ⟨hs,hk⟩ := max_le_iff.mp hl
  apply install (widen hi (max u 2)) (by omega) hs hk hd hj hw hm hD
  exact ha.trans (Nat.pow_le_pow_right (by omega) (by omega))

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Compiler
section

/-! From the exact load ports to the complete emitted layers at an
arbitrary polynomial time degree. The polynomial degree changes the
number of visits but only a fixed multiplier of the clock precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open RegisterBus.Schedule (Timing Good registerWidth least)
open InteractionLayerLedger.Comb (enumerate)
open EffectiveLibraryBits (Fast)
open scoped Classical

variable [Timing] {V B : Family} {t J K : ℕ} {u : ℕ → ℝ}

def loadAt (B : Family) (t J : ℕ) :=
  ∀ N ≥ J, least ≤ N →
    ∀ M d w D a b : ℕ, 0 < M → ∀ hd : 2 ≤ d, d ≤ D → w ≤ D → M ≤ D^2 →
      (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
      let H := multiplier Timing.power*N
      (∀ i j r c s, boundedAt B (itemKey (request N M d w D a b) i j r c s) (M*H^t)) ∧
      TurnLayout B H N M d w D a b (by omega) ∧ CutLayout B H N M d w D a b (by omega)

def thresholdAt (J : ℕ) :=
  max J (max (multiplier Timing.power) (Slot.bits 1 * multiplier Timing.power))

theorem tables (ht : 10 ≤ t) (hu : Good funded u) (hb : loadAt B t J) :
    Tables V (driver V B u t) Timing.power (sizeCost t) t (thresholdAt J) := by
  intro N hn hN M d w D a b inst hm hd hj hw hcap hM hD _ hab hwide lib G R δ hg hi
  have hd' : 1 ≤ d := by omega
  have hn' := (QueryPulseThreshold.base hN).1
  have hH : N ≤ multiplier Timing.power*N := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have he := (Nat.cast_le.mpr hj).trans hD
  obtain ⟨hsmall,hturn,hcut⟩ :=
    hb N (by unfold thresholdAt at hn; omega) hN M d w D a b hm hd hj hw hcap hM hD
  have hsize : M*N^10 ≤ M*(multiplier Timing.power*N)^t :=
    (lift_bound (by omega : 0 < N) ht).trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hH _))
  have hl : Bill V (driver V B u t) lib (multiplier Timing.power*N) Timing.power N
      M d w D a b (sizeCost t) (M*N^sizeCost t) (cap M D N (sizeCost t)) := by
    apply assembly_bill hi (by omega) (by unfold thresholdAt at hn; omega) hm hd' hj hM he hg
    intro i j r _ c _ s _
    let z := itemKey (request N M d w D a b) i j r c s
    have ha : CircuitPrinter.work z = N := by simp only [CircuitPrinter.work,z,requestAt_itemKey,reqN_request]
    have hv : RegisterBus.Schedule.limit z = M := by simp [z]
    have hx : Prepare.alphabet z = d := by simp [z]
    have h := Prepare.Wide.ready_budget (multiplier Timing.power) u z
      (by rw [ha]; exact hN) (by rw [ha]; unfold thresholdAt at hn; omega)
      (by rw [hv]; exact hm) (by rw [hv,ha]; exact hM) (by rw [hx,ha]; exact he)
    rw [hv,ha] at h
    exact ⟨h.1.trans hsize,⟨h.2.1.trans hsize,h.2.2.trans hsize⟩,hsmall i j r c s⟩

  refine ⟨hl,?_⟩
  intro i j hj' z _ x α hx hα
  have hc := current_action hN hi hg hd hj hw hturn hcut u
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)/b)] at hwide
  have hm' := hu.covers (i:=i) hN hd' hj hcap hw hM hD hab hwide hj' x hx
  apply execute_track hd α hα hm'
  intro r hr c hc' l y y' β hy hβ
  exact ⟨(hl i j r hr c hc' l.val (l.isLt.trans_eq (size_eq M d).symm)).1,
    hc i j hj' r hr c hc' l y y' β hy hβ⟩

theorem installed_tables (hv : Printed V) (hp : Printed B) (ht : 10 ≤ t)
    (hb : loadAt B t J) :
    ∃ u, Good funded u ∧ Printed (driver V B u t) ∧
      Tables V (driver V B u t) Timing.power (sizeCost t) t (thresholdAt J) := by
  obtain ⟨u,hu,ha⟩ :=
    Prepare.Wide.available (multiplier Timing.power) (Nat.succ_pos _)
  exact ⟨u,hu,assembly_printed hv ha hp Timing.power t
    (RegisterBus.Schedule.registerWidth_fast _),tables ht hu hb⟩

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Main Physical Claim
section

/-! The public bit register contains the nonnegative magnitude of -h.
The sum over k and the sum over the retained bits are coherent. Both
directions are specified for the very same emitted gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open InteractionLayerShare (Positive)
open CircuitPrinter (Family step)
open InteractionLayerGeneral (Calls)
open QueryPhysical (Library)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {V U : Family} {lib : Library} {A C p δ : ℝ}
  {N M d w D G a t L b B : ℕ} {hd : 1 ≤ d} {c : Σ n, Circuit n}

def action (c : Σ n, Circuit n) (A p : ℝ) (L M d w D a : ℕ) (hd : 1 ≤ d) : Prop :=
  let τ := bits a D L p
  ∀ x : Raw (Words a D L p) M d,
    (∀ (k : Positive M) (j : Words a D L p) (q : HeckeEncoding.Labels k.val.val d),
      w < Tableaux.width q.1.val → x.2 k j q = 0) →
    let u := ordered τ hd x (fun _ => 0)
    let v := ordered τ hd x (fun j => -magnitude τ j)
    ‖u‖ ≤ 1 → step c u v (Real.exp (-A*L)) ∧
      step (Slot.undoCall c) v u (Real.exp (-A*L))

theorem rest_action (h : M = 0 ∨ d = 1) :
    action (rest M d a) A p L M d w D a hd := by
  unfold action
  intro τ x _ u v _
  have e : v = u := ordered_idle h τ hd x _
  rw [e]
  exact ⟨rest_step (Real.exp_pos _).le _,rest_step (Real.exp_pos _).le _⟩

theorem enlarge_bill (h : Calls V lib N M d D G b δ c) (hB : b ≤ B) :
    Calls V lib N M d D G B δ c := by
  obtain ⟨g,hg,ks,h₁,h₂,h₃,hr⟩ := h
  exact ⟨g,hg.trans hB,ks,h₁,h₂.trans hB,h₃.trans hB,hr⟩

theorem public_size (hN : N ≤ L^2) (M y : ℕ) :
    M*N^(y+2) ≤ M*L^(2*(y+2)) := by
  rw [pow_mul]
  exact Nat.mul_le_mul_left M (Nat.pow_le_pow_left hN _)

def fulfills (U V : Family) (A C p : ℝ) (t e L M d w D a : ℕ)
    (hd : 1 ≤ d) : Prop :=
  let N := frequency A C p L
  let c := U (request L M d w D 0 a)
  let b := M*L^e
  ∃ (lib : Library) (G R : ℕ) (δ : ℝ),
    G ≤ N^t ∧ R ≤ N^t ∧ δ ≤ Real.exp (-rate A C p * L) ∧
    (0 < M → Installed V lib N M D G ((M/D+1)^3 * R) δ) ∧
    c.1 ≤ a + Order.pairSize M d + b ∧
    Calls V lib N M d D G b δ c ∧
    action c A p L M d w D a hd

def basis_change (U V : Family) (A C p : ℝ) (u t e L₀ : ℕ) : Prop :=
  Printed U ∧ Printed V ∧ 0 < rate A C p ∧ 0 < stretchFactor A C p ∧
    ∀ L ≥ L₀, ∀ M d w D a : ℕ, ∀ hd : 1 ≤ d,
      d ≤ D → w ≤ D → M ≤ D^2 → (D:ℝ) ≤ Real.exp (C*L) → a ≤ L^u →
      fulfills U V A C p t e L M d w D a hd

end FourierSchur.MainPhysical.Digital

end
end

-- Register Loading Ready
section

/-! The control hardware of Lemma 6.1 instantiated at an arbitrary
installed time degree. Both the forward and adjoint printers refer to
the explicit clean loader. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7500
noncomputable section
namespace FourierSchur.RegisterLoading.Device
open Model InteractionLayerNext InteractionLayerGeneral InteractionLayerGeneral.Broadcast CircuitPrinter
open RegisterBus.Schedule (Timing)
variable {M d p H : ℕ}

theorem unit_price (h : Guard.Scale M d p H) (hd : 1 < d) (s : ℕ) :
    price M p d s ≤ M*H^40 := by
  unfold price
  split
  · exact TurnPort.bound h (min_le_right _ _)
  · have he : 0 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (by simpa using hd)
    exact Cut.bound h (by omega) (Nat.mod_lt _ he).le

variable [Timing]
theorem placed :
    loadAt (loader (multiplier Timing.power)) 40 minimum := by
  intro N hn hN M d w D a b hm hd hD _ _ hM hD' H
  have h := scales Timing.power hn hm hD hM hD'
  refine ⟨?_,(turns _ hN hm (by omega)).lift,(splits _ hN hm hd).lift (by omega)⟩
  intro i j r c s
  have ht := charged (w:=w) (D:=D) (a:=a) (b:=b) (multiplier Timing.power)
    i j r c s hN hm (by omega : 0 < d)
  exact ⟨ht.1.trans (unit_price h hd s),ht.2.trans (unit_price h hd s)⟩

theorem ready : ∃ B : Family, Printed B ∧ loadAt B 40 (max 4 (Slot.bits 1)) :=
  ⟨loader (multiplier Timing.power),printed _,placed⟩

end FourierSchur.RegisterLoading.Device

end
end

-- Main Physical Stock
section

/-! The same supply is used for every width, every retained parameter and
every k. No call is made for the empty register. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open CircuitPrinter (Family)
open QueryPhysical (Library)
variable {V : Family} {A C p : ℝ} {L M d w D u t a K : ℕ}

theorem provision_at (hi : hardware V t K) (hl : K ≤ L) (hd : 1 ≤ d)
    (hj : d ≤ D) (hM : (M:ℝ) ≤ Real.exp (frequency A C p L))
    (hD : (D:ℝ) ≤ Real.exp (frequency A C p L)) :
    let N := frequency A C p L
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      δ ≤ Real.exp (-rate A C p * L) ∧
      (0 < M → Installed V lib N M D G ((M/D+1)^3 * R) δ) := by
  intro N
  obtain ⟨h₁,_,_,_,h₂⟩ := InteractionLayerGeneral.clock A (InteractionLayerGeneral.sizeRate C) (⌈p⌉₊+1) L
  have hmax : ((max 1 M : ℕ):ℝ) ≤ Real.exp N := by
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (Real.one_le_exp (Nat.cast_nonneg _)) hM
  obtain ⟨lib,G,R,δ,hg,hr,hh⟩ := hi N (hl.trans (h₁.trans h₂))
    (max 1 M) D (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (hd.trans hj) hmax hD
  refine ⟨lib,G,R,δ,hg,hr,?_,?_⟩
  · rw [((fixed A C p).2.2 L).2.2]
    exact hh.2.1
  · intro hp
    rwa [max_eq_right hp] at hh

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Planes Device
section

/-! The signed printer uses the exact circuit that performs the two
arm permutations and their inverses. The device has no oracle for a
time-dependent enable mask or a length-selected alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open RegisterBus.Schedule (Timing least)
open QueryPhysical (Library)
open RegisterLoading.Device (loader turns splits charged unit_price)
variable [Timing] {V : Family} {lib : Library} {δ : ℝ}
    {N M d w D α β G R t a : ℕ}

def minimum (p t : ℕ) :=
  max phaseCeiling (max (precision p t)
    (max (QueryPulseThreshold.threshold (1+4+6) 1 p) (Slot.bits 1)))

theorem configure (hi : Installed V lib N M D G R δ)
    (hg : G ≤ N^t) (ht : 40 ≤ t) (hn : minimum Timing.power t ≤ N)
    (ha : a ≤ N^t) (hd : 2 ≤ d) (hmd : M ≤ D^2) (hw : w ≤ D)
    (hj : d ≤ D) (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (α β : ℕ) :
    Config V (loader 1) lib N M d w D α β G R t a δ := by
  have hm := (hi.2.2.1 d (by omega) hj).sites
  have hd' := (Nat.cast_le.mpr hj).trans hD
  obtain ⟨hp,hp'⟩ := max_le_iff.mp hn
  obtain ⟨hq,hq'⟩ := max_le_iff.mp hp'
  obtain ⟨hl,hb⟩ := max_le_iff.mp hq'
  have hh := (QueryPulseThreshold.base hi.1).1
  have hs : RegisterLoading.Guard.Scale M d (Slot.bits N) N := by
    refine ⟨hh,hm,RegisterLoading.Guard.radix hh hM,RegisterLoading.Guard.radix hh hd',?_⟩
    rw [Slot.bits_linear,pow_two]
    exact Nat.mul_le_mul_right _ hb
  have hu := RegisterLoading.Device.turns (w:=w) (D:=D) (a:=α) (b:=β) 1 hl hm (by omega : 1 ≤ d)
  have hv := RegisterLoading.Device.splits (w:=w) (D:=D) (a:=α) (b:=β) 1 hl hm hd
  rw [one_mul] at hu hv
  refine ⟨hi,hg,by omega,hl,hb,ha,hd,hmd,hw,hj,hM,hD,hp,hq,?_,hu.lift,hv.lift (by omega)⟩
  intro i j r c s
  have h := RegisterLoading.Device.charged (w:=w) (D:=D) (a:=α) (b:=β) 1 i j r c s hl hm (by omega : 0 < d)
  rw [one_mul] at h
  have he := (unit_price hs hd s).trans (lift_bound (by omega) ht)
  exact ⟨h.1.trans he,h.2.trans he⟩

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Compiled
section

/-! Given the installed native gate supply, the clocked layer core is
a single binary printer at every precision and every valid raw input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model InteractionLayerNext
open InteractionLayerGeneral (amount Calls)
open RegisterBus.Schedule (Timing)
open InteractionLayerShare (Positive)
open MainPhysical.Digital (Raw)
open RetainedRegisters (clock)
open scoped Classical
attribute [local irreducible] digital register
variable [Timing] {V : Family}

theorem compiled (hv : Printed V) (t : ℕ) (ht : 40 ≤ t) :
    ∃ T : Family, Printed T ∧
      (∀ N M d w D α β a, (T (Nat.pair (request N M d w D α β) a)).1 = M*N^exponent t+1) ∧
      ∀ {lib : QueryPhysical.Library} {N M d w D α β G R a : ℕ} {δ : ℝ}
        [Nonempty (Fin d)],
        Installed V lib N M D G R δ → G ≤ N^t →
        minimum Timing.power t ≤ N → a ≤ N^t → ∀ hd : 2 ≤ d,
        M ≤ D^2 → w ≤ D → d ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        α ≤ β →
        (let z := -((α:ℝ)/β); -1 ≤ z ∧ z ≤ 0 ∧ D*|z| ≤ (N:ℝ)^Timing.power) →
        let y := amount Timing.power (exponent t)
        let c := T (Nat.pair (request N M d w D α β) a)
        ∃ hn : a + Order.compactSize M d ≤ c.1,
          Calls V lib N M d D G (M*N^y) δ c ∧
          (∃ l, Trace V lib N M d D (M*N^y) (cap M D N y) c l) ∧
          ∀ {J : Type} [Fintype J] {τ : J → Bits a}, Function.Injective τ →
            (∀ j, |clock τ j| ≤ 1) → ∀ x : Raw J M d,
            (∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
              w < Tableaux.width p.1.val → x.2 k j p = 0) →
            ‖register τ (by omega : 1 ≤ d) x (fun _ => 0)‖ ≤ 1 →
            let f := fun j => -((α:ℝ)/β) * clock τ j
            ‖run c.2 (ReachPad hn (register τ (by omega) x (fun _ => 0))) -
              ReachPad hn (register τ (by omega) x f)‖ ≤ Real.exp (-3*N) := by
  obtain ⟨u,_,_,hp,hc⟩ := implemented hv (RegisterLoading.Device.printed 1) t
  refine ⟨digital V (RegisterLoading.Device.loader 1) u t Timing.power (exponent t),hp,
    digital_width V (RegisterLoading.Device.loader 1) u t Timing.power (exponent t),?_⟩
  intro lib N M d w D α β G R a δ inst hi hg hn ha hd hmd hw hj hM hD hab hh
  have cfg := configure (w:=w) (a:=a) hi hg ht hn ha hd hmd hw hj hM hD α β
  have he := hc (N:=N) (M:=M) (d:=d) (w:=w) (D:=D) (α:=α) (β:=β) (a:=a) cfg hab hh
  exact he

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Physical Ordered
section

/-! A single binary machine for the time-controlled transformation of
ordered register pairs. The accounting exponent excludes device latency. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open CircuitPrinter (step Family cap)
open CircuitPrinter.Planes (exponent minimum)
open RegisterBus.Schedule (Timing)
open InteractionLayerGeneral (amount Calls eq61)
open QueryPhysical (Library)
open InteractionLayerShare (Positive)
variable [Timing] {V : Family}

theorem ordered_machine (hv : Printed V) (t : ℕ) (ht : 40 ≤ t) :
    ∃ U : Family, Printed U ∧
      ∀ {lib : Library} {N M d w D B a G R : ℕ} {δ : ℝ},
        Installed V lib N M D G R δ → G ≤ N^t → minimum Timing.power t ≤ N →
        a ≤ N^t → ∀ hd : 2 ≤ d, M ≤ D^2 → w ≤ D → d ≤ D →
        (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        0 < B → 4*(B:ℝ) ≤ (N:ℝ)^Timing.power →
        let y := amount Timing.power (exponent t)
        let b := M*N^(y+2)
        let c := U (request N M d w D B a)
        Calls V lib N M d D G b δ c ∧
        (∃ l, Trace V lib N M d D b (cap M D N y) c l ∧
          Trace V lib N M d D b (cap M D N y) (Slot.undoCall c) l.reverse) ∧
        ∀ {J : Type} [Fintype J] {τ : J → Bits a}, Function.Injective τ →
          (∀ j, magnitude τ j ≤ 1) → (∀ j, (D:ℝ)*magnitude τ j ≤ B) →
          ∀ x : Raw J M d, (∀ (k : Positive M) (j : J) (p : HeckeEncoding.Labels k.val.val d),
            w < Tableaux.width p.1.val → x.2 k j p = 0) →
          let u := ordered τ (by omega : 1 ≤ d) x (fun _ => 0)
          let v := ordered τ (by omega : 1 ≤ d) x (fun j => -magnitude τ j)
          ‖u‖ ≤ 1 → step c u v (Real.exp (-3*N)) ∧
            step (Slot.undoCall c) v u (Real.exp (-3*N)) := by
  obtain ⟨T,hT,_,hc⟩ := CircuitPrinter.Planes.compiled hv t ht
  refine ⟨driver T,driver_print hT,?_⟩
  intro lib N M d w D B a G R δ hi hg hn ha hd hm hw hj hM hD hB hN y b c
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hu := unitTime_valid (D:=D) hB
  have hb := (denom_bounds (D:=D) (by omega) hB).1
  have hq : -1 ≤ -(((1:ℕ):ℝ)/denominator D B) ∧
      -(((1:ℕ):ℝ)/denominator D B) ≤ 0 ∧
      D*|-(((1:ℕ):ℝ)/denominator D B)| ≤ (N:ℝ)^Timing.power := by
    rw [Nat.cast_one,time_eq]
    exact ⟨hu.1,hu.2.1,hu.2.2.trans hN⟩
  obtain ⟨hr,_,⟨l,hl⟩,hx⟩ := hc (α:=1) (β:=denominator D B) hi hg hn ha hd hm hw hj hM hD hb hq
  have h₀ := (QueryPulseThreshold.base hi.1).1
  have h₁ : 1 ≤ d := by omega
  have h₂ := (hi.2.2.1 d h₁ hj).sites
  have h₃ : (d:ℝ) ≤ Real.exp (1*N) := by simpa using (Nat.cast_le.mpr hj).trans hD
  have h₄ := (QueryPulseThreshold.digits hi.1 h₃).1
  obtain ⟨_,hf,hh⟩ := driver_charge (T:=T) (N:=N) (w:=w) (B:=B) (a:=a) hi h₂ h₀ h₁ hj
    (by omega) hl
  have hy : t ≤ y := by unfold y amount exponent; omega
  have hcost : driverCost M N a (M*N^y) ≤ b :=
    charge_bound h₂ h₀ (by omega) (ha.trans (Nat.pow_le_pow_right (by omega) hy))
  have htrace := hf.mono hcost le_rfl
  refine ⟨eq61 hi h₁ hj htrace,⟨l,htrace,hh.mono hcost le_rfl⟩,?_⟩
  intro J inst τ hτ hx₁ hx₂ x hs u v h
  apply driver_run (T:=T) (N:=N) (w:=w) hB hτ hx₁ hx₂ h₁ x h
  intro ρ hρ htime hnorm
  refine ⟨hr,?_⟩
  have hx' := hx (τ:=ρ) hρ htime x hs hnorm
  simp only [Nat.cast_one] at hx'
  exact hx'

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Complete
section

/-! A public machine with one fixed growth exponent for the clock.
The actual slot family and the binary request generator are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext RetainedRegisters
open CircuitPrinter (Family)
open CircuitPrinter.Planes (exponent minimum)
open RegisterBus.Schedule (Timing)
open InteractionLayerGeneral (amount)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {V : Family} {t K : ℕ}

theorem clocked_machine (hv : Printed V) (hi : hardware V t K)
    (A C p : ℝ) (u : ℕ) :
    ∃ (U : Family) (t' e L₀ : ℕ), basis_change U V A C p u t' e L₀ := by
  letI : Timing := ⟨⌈p⌉₊+1⟩
  let t' := max t (max u 40)
  have ht : 40 ≤ t' := (le_max_right ..).trans (le_max_right ..)
  have hu : u ≤ t' := (le_max_left ..).trans (le_max_right ..)
  let y := amount (⌈p⌉₊+1) (exponent t')
  obtain ⟨T,hT,hwork⟩ := ordered_machine hv t' ht
  let U := fun q => complete T (externalKey A C p q)
  let L₀ := max (max 4 (stretchFactor A C p)) (max (max K 1) (minimum (⌈p⌉₊+1) t'))
  refine ⟨U,t',2*(y+2),L₀,public_printer hT A C p,hv,(fixed A C p).1,
    (fixed A C p).2.1,?_⟩
  intro L hl M d w D a hd hj hw hm hD ha
  have h₀ := max_le_iff.mp hl
  obtain ⟨hL,hf⟩ := max_le_iff.mp h₀.1
  obtain ⟨hk,hmin⟩ := max_le_iff.mp h₀.2
  let N := frequency A C p L
  obtain ⟨hLN,hNL,hM,hD',hb,hB,hε⟩ := at_scale hL hf hd hj hw hm hD
  obtain ⟨lib,G,R,δ,hg,hr,hδ,install⟩ :=
    provision_at (A:=A) (C:=C) (p:=p) (widen hi (max u 40)) hk hd hj hM hD'
  unfold fulfills
  dsimp only [U]
  rw [at_key,complete_key]
  refine ⟨lib,G,R,δ,hg,hr,hδ,install,?_⟩
  split
  · next h => exact ⟨Nat.le_add_right _ _,rest_calls _ _ _,rest_action h⟩
  · next h =>
    have ha' : a ≤ N^t' :=
      (ha.trans (Nat.pow_le_pow_right (by omega : 0 < L) hu)).trans
        (Nat.pow_le_pow_left hLN _)
    obtain ⟨bill,⟨l,htr,_⟩,hact⟩ :=
      hwork (M:=M) (d:=d) (w:=w) (D:=D) (B:=L^⌈p⌉₊) (a:=a) (install (by omega)) hg (hmin.trans hLN) ha' (by omega : 2 ≤ d)
        hm hw hj hM hD' hb hB
    have hroom := public_size hNL M y
    refine ⟨(htr.1.trans hroom).trans (Nat.le_add_left _ _),enlarge_bill bill hroom,?_⟩
    unfold action
    intro τ x hx v v' hv'
    have hτ : Function.Injective τ := fun _ _ e => Subtype.ext e
    obtain ⟨hs,hs'⟩ := hact (τ:=bits a D L p) hτ (fun j => j.property.1)
      (control_bound (by omega : 1 ≤ L)) x hx hv'
    exact ⟨public_error hs hε,public_error hs' hε⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Action
section

/-! Execute a complete physical cell from the two exact loader actions.
Single-point propagation is sufficient because the points are arbitrary
coherent input amplitudes, including the vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)
open RegisterBus.Schedule (width active rowClock prec)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus (Fired itemPhase changed)
open scoped Classical

variable {N M d w D t G R K a b : ℕ} {V A B : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X}

theorem whole {n m l z : ℕ} {W : ℕ → ℕ}
    {x y : X → Space n} {u v i j : X → Space m} {a b : X → Space l}
    (h : PortAction (A z).2 x u 0) (g : PortAction (A z).2 y v 0)
    (h₁ : PortAction (itemPhase W true z).2 u i 0)
    (h₂ : PortAction (itemPhase W false z).2 j v 0)
    (ha : PortAction (B z).2 i a 0) (hb : PortAction (B z).2 j b 0)
    (hf : Pointwise (itemPulse V (t+2) (retainAt W) z) a b δ) :
    Pointwise (CircuitPrinter.unit V A B t W z) x y δ := by
  intro k
  let f := fun _ : Unit => k
  exact unit_action (A:=A) (B:=B) (V:=V) (w:=W) (z:=z) (t:=t)
    (h.reindex f) (g.reindex f) (h₁.reindex f) (h₂.reindex f)
    (ha.reindex f) (hb.reindex f) (hf k)

theorem current_action (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : Turns B N M d w D a b (by omega)) (hc : Splits B N M d w D a b (by omega))
    (u : ℕ → ℝ) :
    Signal (CircuitPrinter.current V B u t) u N M d w D a b δ (by omega) := by
  intro i j _ r _ c _ l x y α hf hx
  let q := request N M d w D a b
  have hd' : 1 ≤ d := by omega
  have hN := (QueryPulseThreshold.base hi.1).1
  have hm := (hi.2.2.1 d hd' hj).sites
  have hG := hg.trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ t+2))
  have hε : 0 ≤ slotError N M d D δ := by
    have hδ := (hi.2.2.1 d hd' hj).tolerance
    unfold slotError roundoff
    positivity
  have hnorm (e) : ‖packed hd' α x e‖ ≤ 1 := (packed_norm hd' α x e).trans_le (hx e)
  obtain ⟨l,rfl⟩ := (enumerate M d).surjective l
  rw [Equiv.symm_apply_apply] at hf
  rcases l with ⟨g,⟨side,e,l⟩|⟨l,p⟩⟩
  · let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    have h := whole (A:=Prepare.ready u) (B:=B) (V:=V) (t:=t) (W:=RegisterBus.Schedule.width) (z:=z)
      (prep_turn u hi.1 hm hd' w D a b i j r c g side e l α x)
      (prep_turn u hi.1 hm hd' w D a b i j r c g side e l α y)
      (turn_phase hm hd' N w D a b i j r c g side e l true en τ α x)
      (turn_phase hm hd' N w D a b i j r c g side e l false en τ α y)
      (ht i j r c g side e l τ α x) (ht i j r c g side e l τ α y)
      (turn_device hi hG hd' hj hw a b i j r c α (en:=en) hf)
    exact h.step hε hnorm
  · let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey q i j r c s
    let en := active N M d r c s
    let τ := rowClock u q i j r c s
    obtain ⟨rs,ha,hb⟩ := cut_rows (en:=en) hf
    have hret := cut_phase hm hd N w D a b i j r c g l p false en τ ha α (changed rs p true y)
    rw [changed_cancel] at hret
    have hpos : 0 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hd
    have hk := (Nat.mod_lt l.val hpos).le
    have h := whole (A:=Prepare.ready u) (B:=B) (V:=V) (t:=t) (W:=RegisterBus.Schedule.width) (z:=z)
      (prep_cut u hi.1 hm hd' w D a b i j r c g l p α x)
      (prep_cut u hi.1 hm hd' w D a b i j r c g l p α y)
      (cut_phase hm hd N w D a b i j r c g l p true en τ ha α x) hret
      (hc i j r c g l p τ α (changed rs p true x) rs ha hk)
      (hc i j r c g l p τ α (changed rs p true y) rs ha hk)
      (cut_device hi hG hd' hj hw a b i j r c α g l p hk ha hb)
    exact h.step hε hnorm

def Loader (B : Family) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ hd : 2 ≤ d, 0 < M → M ≤ D^2 → w ≤ D → d ≤ D →
    QueryPulseThreshold.threshold target 1 10 ≤ N →
    (M:ℝ) ≤ Real.exp N → (d:ℝ) ≤ Real.exp N →
    (∀ i j r c s, boundedAt B (itemKey (request N M d w D a b) i j r c s) (M*N^t)) ∧
    Turns B N M d w D a b (by omega) ∧ Splits B N M d w D a b (by omega)

theorem connected (h : Loader B t K) : Load V B t K := by
  intro N hn M d w D a b inst lib G R δ θ c hv _ _ hg hi _ hd
  obtain ⟨_,hm,hm',_,hMD,_,hw,_,hj,hD,_⟩ := hv
  change d ≤ D at hj
  change (D:ℝ) ≤ Real.exp N at hD
  obtain ⟨hb,ht,hc⟩ := h N hn M d w D a b hd hm hMD hw hj hi.1 hm'
    ((Nat.cast_le.mpr hj).trans hD)
  exact ⟨hb,fun u _ => current_action hi hg hd hj hw ht hc u⟩

theorem run_loaded (ht : 10 ≤ t) (hv : Printed V) (hb : Printed B)
    (hl : Loader B t K) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧
    let T := printedLayer (CircuitPrinter.current V B u t) (t+17)
    let J := max (max K (Slot.bits 1)) phaseCeiling
    let e := rank (t+17)
    Printed T ∧ MainPhysical.Ordered V T t J e ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
    Layer61 V (MainPhysical.interpret T) t J e ∧
    Rows52 V (MainPhysical.interpret T) t J e ∧
    ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
      (MainPhysical.interpret T q).2.length = (T q).2.length :=
  generated ht hv hb (connected hl)

end FourierSchur.InteractionLayerGeneral

end
end

-- Main Physical Trace
section

/-! Expand the actual legal slot occurrences. Padding, inverses and conjugation
preserve the bill. No existence choice of a different circuit is used. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical InteractionLayerNext InteractionLayerGeneral
open CircuitPrinter (Family)

variable {N M d D G K k n b a : ℕ} {V : Family} {lib : Library} {δ : ℝ}
    {c : Circuit n} {ks : List ℕ} {v : Σ m, Circuit m}

def peakSize (M D G : ℕ) := max 1 ((M:ℝ)/D) * G

theorem one_slot (h : Extended (Legal V lib N M d D G δ) n K c) :
    ∃ g ≤ K*G, ∃ l : List ℕ, squares l ≤ K*G ∧
      Receipt V lib N M d D (peakSize M D G) c 0 g [K] l := by
  induction h with
  | @seed n K c hs =>
    obtain ⟨j,hk,hm,hj,hd,_,he,hs⟩ := hs
    rw [← he] at hs
    obtain ⟨g,hg,l,hb,_,hl,hb'⟩ := hs.2.1
    refine ⟨g,hg,l,hl,.call (.seed ⟨j,hk,hm,hj,hd,he⟩),hb.extend,?_⟩
    intro q hq
    exact (hb' q hq).trans (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg D)))
      (Nat.cast_nonneg G))
  | inverse _ ih =>
    obtain ⟨g,hg,l,hl,hc⟩ := ih
    exact ⟨g,hg,l.reverse,by simpa [squares] using hl,hc.dagger⟩
  | conjugate _ ih =>
    obtain ⟨g,hg,l,hl,hc⟩ := ih
    exact ⟨g,hg,l,hl,hc.conjugate⟩
  | layout e _ ih =>
    obtain ⟨g,hg,l,hl,hc⟩ := ih
    exact ⟨g,hg,l,hl,hc.place e⟩

theorem all_slots (h : Billed (Extended (Legal V lib N M d D G δ)) c k ks) :
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (peakSize M D G) c k g ks l := by
  induction h with
  | gates u => exact ⟨u.length,by simp,[],by simp [squares],.gates u⟩
  | call hs =>
    obtain ⟨g,hg,l,hl,hc⟩ := one_slot hs
    exact ⟨g,by simpa using hg,l,by simpa using hl,hc⟩
  | seq _ _ ih ih' =>
    obtain ⟨g,hg,l,hl,hc⟩ := ih
    obtain ⟨g',hg',l',hl',hc'⟩ := ih'
    refine ⟨g+g',?_,l++l',?_,hc.seq hc'⟩
    · rw [List.sum_append,add_mul]
      omega
    · rw [squares_append,List.sum_append,add_mul]
      exact Nat.add_le_add hl hl'

theorem actual_trace (h : Calls V lib N M d D G b δ v) (hw : v.1 ≤ a + b) :
    ∃ l, squares l ≤ b*G ∧
      Trace V lib N M d D (a+b+b*G) (peakSize M D G) v l ∧
      Trace V lib N M d D (a+b+b*G) (peakSize M D G) (Slot.undoCall v) l.reverse := by
  obtain ⟨k,hk,ks,_,hs,_,ho,_⟩ := h
  obtain ⟨g,hg,l,hl,hc⟩ := all_slots ho
  have hs' := Nat.mul_le_mul_right G hs
  have ht : Trace V lib N M d D (a+b+b*G) (peakSize M D G) v l :=
    hc.trace (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨l,hl.trans hs',ht,ht.dagger⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Dyadic
section

/-! Coverage of the signed dyadic convention in the public theorem.
The sign of h is fixed, so the first retained bit has weight one. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model RetainedRegisters

theorem append_fraction {a : ℕ} (x : Bits a) (b : Bool) :
    magnitude id (Fin.snoc x b : Bits (a+1)) =
    magnitude id x + (if b then ((2:ℝ)^a)⁻¹ else 0) := by
  unfold magnitude frac
  rw [Fin.sum_univ_castSucc]
  simp only [id_eq,Fin.snoc_castSucc,Fin.snoc_last,placeValue,Fin.val_castSucc,Fin.val_last]

theorem dyadic_word (a m : ℕ) (hm : m ≤ 2^a) :
    ∃ x : Bits (a+1), magnitude id x = (m:ℝ)/2^a := by
  induction a generalizing m with
  | zero =>
    rw [pow_zero] at hm
    interval_cases m
    · exact ⟨fun _ => false,by simp [magnitude,frac]⟩
    · exact ⟨fun _ => true,by simp [magnitude,frac,placeValue]⟩
  | succ a ih =>
    rw [pow_succ] at hm
    obtain ⟨x,hx⟩ := ih (m/2) (by omega)
    refine ⟨Fin.snoc x (decide (m%2=1)), ?_⟩
    rw [append_fraction,hx,pow_succ]
    by_cases h : m%2=1
    · have he : (m:ℝ) = 2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast (show m = 2*(m/2)+1 by omega)
      rw [if_pos (decide_eq_true h),he]
      field_simp
    · have he : (m:ℝ) = 2*((m/2:ℕ):ℝ) := by exact_mod_cast (show m = 2*(m/2) by omega)
      rw [if_neg (by simp [h]),add_zero,he]
      field_simp

theorem retained_dyadic {a m D L : ℕ} {p : ℝ} {h : ℝ}
    (repr : -h = (m:ℝ)/2^a) (lo : -1 ≤ h) (hi : h ≤ 0)
    (size : (D:ℝ)*|h| ≤ (L:ℝ)^p) :
    ∃ j : Words (a+1) D L p, -magnitude (bits (a+1) D L p) j = h := by
  have hm : (m:ℝ)/2^a ≤ 1 := by rw [← repr]; linarith
  have hv := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp hm
  rw [one_mul] at hv
  obtain ⟨x,hx⟩ := dyadic_word a m (by exact_mod_cast hv)
  have hb : (D:ℝ)*magnitude id x ≤ (L:ℝ)^p := by
    rw [hx,← repr,← abs_of_nonpos hi]
    exact size
  refine ⟨⟨x,hx.trans_le hm,hb⟩, ?_⟩
  change -magnitude id x = h
  rw [hx,← repr,neg_neg]

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Row Printer
section

/-! Instantiate the rational-address interface to Lemma 6.1 with the
same concrete controlled loader. Algorithm 5.2 can request four different
addresses without supplying any compilation or wiring hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext InteractionLayerGeneral
open CircuitPrinter (Family)
open RegisterLoading.Device (loader turns splits charged unit_price)

theorem row_loader {t : ℕ} (ht : 40 ≤ t) :
    Loader (loader 1) t (Slot.bits 1) := by
  intro N hn M d w D a b hd hm _ _ _ hN hM hD
  have hh := (QueryPulseThreshold.base hN).1
  have hs : RegisterLoading.Guard.Scale M d (Slot.bits N) N := by
    refine ⟨hh,hm,RegisterLoading.Guard.radix hh hM,RegisterLoading.Guard.radix hh hD,?_⟩
    rw [Slot.bits_linear,pow_two]
    exact Nat.mul_le_mul_right _ hn
  have hu := turns (w:=w) (D:=D) (a:=a) (b:=b) 1 hN hm (by omega : 1 ≤ d)
  have hv := splits (w:=w) (D:=D) (a:=a) (b:=b) 1 hN hm hd
  rw [one_mul] at hu hv
  refine ⟨?_,hu.lift,hv.lift (by omega)⟩
  intro i j r c s
  have h := charged (w:=w) (D:=D) (a:=a) (b:=b) 1 i j r c s hN hm (by omega : 0 < d)
  rw [one_mul] at h
  have he := (unit_price hs hd s).trans
    (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega : 0 < N) ht))
  exact ⟨h.1.trans he,h.2.trans he⟩

def row_program (V T : Family) (t J e : ℕ) : Prop :=
  Printed T ∧ MainPhysical.Ordered V T t J e ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
  Layer61 V (MainPhysical.interpret T) t J e ∧
  Rows52 V (MainPhysical.interpret T) t J e ∧
  ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
    (MainPhysical.interpret T q).2.length = (T q).2.length

theorem row_printer {V : Family} {t : ℕ} (hv : Printed V) (ht : 40 ≤ t) :
    ∃ (T : Family) (J e : ℕ), row_program V T t J e := by
  obtain ⟨u,_,hp,ho,hd,hl,hr,he⟩ :=
    run_loaded (by omega : 10 ≤ t) hv (RegisterLoading.Device.printed 1) (row_loader ht)
  exact ⟨_,_,_,hp,ho,hd,hl,hr,he⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Expanded
section

/-! Expose both levels of the cost ledger for the public bit interface.
The input wires are counted separately from the work budget, in particular
when the size parameter is zero. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical InteractionLayerNext
open CircuitPrinter (Family)
open InteractionLayerGeneral (Calls)

variable {U V : Family} {A C p : ℝ} {u t e L₀ L M d w D a : ℕ} {hd : 1 ≤ d}

def physical (U V : Family) (A C p : ℝ) (t e L M d w D a : ℕ) (hd : 1 ≤ d) : Prop :=
  let N := frequency A C p L
  let c := U (request L M d w D 0 a)
  let b := M*L^e
  let s := a + Order.pairSize M d
  ∃ (lib : Library) (G R : ℕ) (δ : ℝ) (l : List ℕ),
    G ≤ L^(2*t) ∧ R ≤ L^(2*t) ∧ δ ≤ Real.exp (-rate A C p * L) ∧
    (0 < M → Installed V lib N M D G ((M/D+1)^3 * R) δ) ∧
    c.1 ≤ s + b ∧ Calls V lib N M d D G b δ c ∧
    squares l ≤ b*G ∧
    Trace V lib N M d D (s+b+b*G) (peakSize M D G) c l ∧
    Trace V lib N M d D (s+b+b*G) (peakSize M D G) (Slot.undoCall c) l.reverse ∧
    action c A p L M d w D a hd

theorem expand_fulfills (h : fulfills U V A C p t e L M d w D a hd)
    (hn : frequency A C p L ≤ L^2) :
    physical U V A C p t e L M d w D a hd := by
  obtain ⟨lib,G,R,δ,hG,hR,hδ,hi,hw,hc,ha⟩ := h
  have hpow : frequency A C p L ^ t ≤ L^(2*t) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hn _
  obtain ⟨l,hl,h₁,h₂⟩ := actual_trace hc hw
  exact ⟨lib,G,R,δ,l,hG.trans hpow,hR.trans hpow,hδ,hi,hw,hc,hl,h₁,h₂,ha⟩

def recorded (U V : Family) (A C p : ℝ) (u t e L₀ : ℕ) : Prop :=
  Printed U ∧ Printed V ∧ 0 < rate A C p ∧ 0 < stretchFactor A C p ∧
    ∀ L ≥ L₀, ∀ M d w D a : ℕ, ∀ hd : 1 ≤ d,
      d ≤ D → w ≤ D → M ≤ D^2 → (D:ℝ) ≤ Real.exp (C*L) → a ≤ L^u →
      physical U V A C p t e L M d w D a hd

theorem record_change (h : basis_change U V A C p u t e L₀) :
    recorded U V A C p u t e (max L₀ (max 4 (stretchFactor A C p))) := by
  obtain ⟨hu,hv,hr,hf,ha⟩ := h
  refine ⟨hu,hv,hr,hf,?_⟩
  intro L hL M d w D a hd hj hw hm hD ha'
  obtain ⟨hl,hmax⟩ := max_le_iff.mp hL
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hmax
  exact expand_fulfills (ha L hl M d w D a hd hj hw hm hD ha')
    (at_scale h₁ h₂ hd hj hw hm hD).2.1

end FourierSchur.MainPhysical.Digital

end
end

-- Pulse Slot Bank Join Costs
section

/-! Bound the ordinary gates and the sum of squared call dimensions
separately, irrespective of the cost of implementing a tensor call.
No assumption on the quotient M/D is used. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.QuerySegmentsBudget
open QueryPulseThreshold QueryPulse QueryPhysical QuerySegmentsBank Model

variable {L r i M G t b f : ℕ} {A C : ℝ}

def cap (M L r t : ℕ) (A C : ℝ) := M * L^(pulseDegree (A+6) C r + 4*t + 18)

theorem component_limits (hL : threshold (A+6) C r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (ht : 2 ≤ t)
    (hb : b ≤ L^t) (hG : G ≤ L^t) (hf : f ≤ M*L^t) (hi : i ≤ L^6) :
    i * (L^pulseDegree (A+6) C r * price M b G 0 f) ≤ cap M L r t A C ∧
    i * (L^pulseDegree (A+6) C r * (capBill M*G)) ≤ cap M L r t A C ∧
    i * Real.exp (-(A+6)*L) ≤ Real.exp (-A*L) := by
  have hp : capBill M*G ≤ price M b G 0 f := by
    rw [price,fee,add_zero,mul_one]
    omega
  have he : i * (L^pulseDegree (A+6) C r * price M b G 0 f) ≤ cap M L r t A C := by
    refine (Nat.mul_le_mul hi (gate_cost hL hM ht hb hG (Nat.zero_le _) hf)).trans ?_
    rw [cap,show pulseDegree (A+6) C r + 4*t + 18 = (pulseDegree (A+6) C r + 4*t + 12) + 6
      by omega,pow_add]
    exact le_of_eq (by ring)
  refine ⟨he,(Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)).trans he,?_⟩
  simpa using call_tolerance hi A

def programCap (M L r t : ℕ) (A : ℝ) := M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)

theorem program_limits (M L r t : ℕ) (A : ℝ) (hi : i ≤ L^3) :
    i * cap M L r t (A+4) 1 ≤ programCap M L r t A := by
  refine (Nat.mul_le_mul_right _ hi).trans ?_
  rw [cap,programCap,show pulseDegree (A+4+6) 1 r + 4*t + 21 =
    (pulseDegree (A+4+6) 1 r + 4*t + 18)+3 by omega,pow_add]
  exact le_of_eq (by ring)

end FourierSchur.QuerySegmentsBudget

end
end

-- Pulse Slot Bank Join Plan
section

/-! # The phase script is fixed before the ranks and reference types -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsTargets
open Matrix PhaseLogHecke PrefixCoordinates HeckeEncoding PhaseLogCoherent
open PhaseLogCalls PhaseLogRetained PhaseLogResult
open QueryPulse TwoGroupsCoherent

theorem common_program {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ l : List Query, (∃ u p, l = PhaseLogResult.program u p (-1)) ∧ Inside (-1) l ∧ (l.length:ℝ) ≤ B*L^2 ∧
      (∀ {J X : Type} [Fintype J] {n k d : ℕ} [Nonempty (Fin d)], (k:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
      ∀ h : J → ℝ, (∀ j, h j ∈ Set.Icc (-1:ℝ) 0) →
      ∀ (P : PiLp 2 (fun _ : J => Reg k d) →ₗᵢ[ℂ] Model.Space n) (x : X → Coeff J k d),
        (∀ i, energy (x i) ≤ 1) →
        Close (fun i => pack P (fun j => op k d
          (run (family k d) (l.map (scale (-(h j))))) (data (fun _ => 0) (x i) j)))
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L))) := by
  obtain ⟨B,hB,hh⟩ := TwoGroupsCoherent.coherent ha
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,u,_,_,ha,hc⟩ := hh L (by exact_mod_cast hL)
  obtain ⟨_,hi,he⟩ := ha (-1) (by constructor <;> norm_num)
  refine ⟨program u p (-1),⟨u,p,rfl⟩,hi,he,?_⟩
  intro J X inst n k d hd0 hk hd h hg P x hx
  refine Close.of_norm fun i => ?_
  rw [pack_error,square,tsum_fintype,Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hf := (hc J (fun _ => k) (fun _ => d) h hg (fun _ => hk) (fun _ => hd)).2 (x i)
  refine le_trans (le_trans ?_ hf) (mul_le_of_le_one_right (sq_nonneg _) (hx i))
  apply Finset.sum_le_sum
  intro j _
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Fintype.sum_equiv (β k d) _ _ (fun z => ?_))
  rw [PiLp.sub_apply,op_data,data_apply,Pi.sub_apply,act,(ha _ (hg j)).1]

end FourierSchur.QuerySegmentsTargets

end
end

-- Pulse Slot Bank Join Decorate
section

/-! The row construction keeps both the protection predicate and the
componentwise bill for each of the physical layers. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryNarrow
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsControl PrefixCoordinates
variable {J X I : Type} [Fintype J] [Nonempty J] {n k d w m L p r : ℕ}
  {A C : ℝ} (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)
  (stage : I → Stage k d) (extra : I → O k d → Prop)

open InteractionLayerPrice.Pulses (Checked)

theorem decorate_checked (hL : 4 ≤ L) {xs : List I} {ts : List (J → O k d)}
    (ht : List.Forall₂ (fun i T => ∀ j, Works w L p r (A+1) C (stage i) (T j) ∧
      extra i (T j)) xs ts) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, Checked P X L p r A C y := by
  induction ht with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | @cons i T xs ts h _ ih =>
    obtain ⟨y,hs,he,hv⟩ := InteractionLayerPrice.Pulses.realize (X:=X) P hL (stage i) T (fun j => (h j).1)
    obtain ⟨ys,hu,hw,hg⟩ := ih
    exact ⟨y::ys,.cons ⟨hs,by rw [he];exact fun j => (h j).2⟩ hu,by simp [he,hw],
      by simpa using And.intro hv hg⟩

theorem controlled_checked (hL : 4 ≤ L) (xs : List I) (T : J → O k d)
    (ht : ∀ j, ∃ Ws, List.Forall₂ (fun i W => Works w L p r (A+1) C (stage i) W ∧
      extra i W) xs Ws ∧ Ws.reverse.prod = T j) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧ ∀ j, total ys j = T j := by
  obtain ⟨ts,hr,he⟩ := bundle xs _ T ht
  obtain ⟨ys,hy,hz,hv⟩ := decorate_checked (X:=X) P stage extra hL hr
  refine ⟨ys,hy,hv,?_⟩
  intro j
  specialize he j
  rw [← hz,List.map_map] at he
  exact he

end FourierSchur.QueryNarrow

end
end

-- Pulse Slot Bank Join Width
section

/-! Width control on the same query rows for which the digital calls
have an ordinary gate bill and a tensor bill. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

open InteractionLayerPrice.Pulses (Checked)

theorem prepare_checked [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by
  obtain ⟨rs,rows,hn,hr,hz,hlev,hl,hf⟩ := factor_timed k d
  obtain ⟨ss,he,ha,hb⟩ := rotate hk hd hD rs hr
  have hcut : ∀ xs ∈ rows, Cuts xs := by
    obtain ⟨_,_,_,hm,hc,_⟩ := hf 0
    exact QueryCutLevelRows.cut_rows hm hc
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  choose ls zs hrot hm hy hg using (fun j => hf (h j))
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hL := (hh j₀).params.long
  obtain ⟨ts,ht,hvt,het⟩ := controlled_checked (X:=X) (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) P id (fun _ => Keeps w) hL ss
    (fun j => (ls j).flatten.reverse.prod) (fun j => hb (hh j) hc (hrot j))
  obtain ⟨cs,hcs,hvc,hec⟩ := controlled_checked (X:=X) (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) P (cut D) (Protects (source k) Prod.fst w)
    hL rows (fun j => ((zs j).map fun z => (z.map Prod.snd).prod).reverse.prod)
    (fun j => ⟨_,cut_schedule (hm j) (hy j) (hh j) hc,rfl⟩)
  refine ⟨ts++cs,?_,?_,?_,?_,fun _ hv => chain ht (fun s h => (ha s h).2) hcs hcut hl hv⟩
  · rw [List.length_append,← ht.length_eq,← hcs.length_eq,he,hz,rounds]
    exact Nat.add_le_add_right hn _
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact allowed_rows _ _ ht (fun s h => (ha s h).1) _ h
    · exact allowed_rows _ _ hcs (fun xs h => .inr ⟨_,rfl,hcut xs h⟩) _ h
  · intro y hy
    exact (List.mem_append.mp hy).elim (hvt y) (hvc y)
  · intro j
    rw [total,List.map_append,List.reverse_append,List.prod_append]
    exact (congrArg₂ (· * ·) (hec j) (het j)).trans (hg j)

end FourierSchur.QueryNarrow

end
end

-- Pulse Slot Bank Join Paid Layer
section

/-! Fix the query tables before specifying the implementation of the slots
or their charge. A rate may then be supplied independently of the degree
of the other gates. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QuerySegmentsLayer
open QuerySegmentsRows QueryPulseThreshold QuerySegmentsBank QueryPulse
open QueryPhysical PrefixCoordinates Model
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L r M D G R t : ℕ}
  [Nonempty (Fin d)] {A C δ : ℝ} {lib : Library}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

open InteractionLayerPrice (Paid peak)
open QuerySegmentsBudget (component_limits cap)

theorem paid_query (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : threshold (A+6) C r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hd0 : 0 < d) (hdD : d ≤ D) :
    ∃ ys : List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (C+1))),
      ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L 2 r (A+6) (C+1) y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {lib : Library} {G R t : ℕ} {δ : ℝ},
        Bank lib (callBits L (A+6) C r) M d D G R δ →
        δ ≤ Real.exp (-callExponent (A+6) C r * L) → 2 ≤ t → G ≤ L^t →
        ∀ {b f : ℕ}, b ≤ L^t → f ≤ M*L^t →
        (∀ y ∈ ys, Wired P X (callBits L (A+6) C r) M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → (∀ x j, QueryNarrow.Supported w (v x j)) →
          Paid lib (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (cap M L r t A C) (cap M L r t A C) (peak M D G) (Real.exp (-A*L)) := by
  have hk' := (Nat.cast_le.mpr hkM).trans hM
  have hd' := (Nat.cast_le.mpr hdD).trans hD
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd0.trans_le hdD
  have hd (j : J) := QueryPulseThreshold.data (k := k) (d := d) (w := w)
    (by linarith : 1 ≤ A+6) hC hL h₁
    (by exact_mod_cast hkM.trans hMD)
    (Nat.cast_le.mpr hdD) (Nat.cast_le.mpr hw)
    hD hk' (hh j).1 (hh j).2.1 (hh j).2.2
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨ys,hn,ha,hv,he,hr⟩ := QueryNarrow.prepare_checked (X:=X) P hk hd0
    (by exact_mod_cast hd0.trans_le hdD : 0 < (D:ℝ)) h
    (fun j => (hd j).1) (hd j₀).2
  refine ⟨ys,hn.trans (QuerySegmentsBudget.rounds_bound hL hk' hd'),ha,fun y hy => InteractionLayerPrice.Pulses.Checked.valid P (hv y hy),he,?_⟩
  intro lib G R t δ hB hδ ht hG b f hb hf hi v hv' hw'
  have hp := precision hL hM hd' (hd0.trans_le hdD) hδ
  have z := InteractionLayerPrice.Pulses.sequence P hB hp hv hi v hv' (hr v hw')
  simp only [he] at z
  obtain ⟨ho,hs,he⟩ := component_limits hL hM ht hb hG hf
    (hn.trans (QuerySegmentsBudget.rounds_bound hL hk' hd'))
  exact z.mono ho hs le_rfl he

end FourierSchur.QuerySegmentsLayer

end
end

-- Pulse Slot Bank Join Paid Session
section

/-! One retained program and set of layers works at every library price. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

variable {k d w L r n M D G R t : ℕ} {A δ : ℝ} {lib : Library}
  {X J : Type} [Fintype J] [Nonempty J] [Nonempty (Fin d)]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

open InteractionLayerPrice (Paid peak)
open QuerySegmentsBudget (cap)

theorem paid_run (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hd0 : 0 < d) (hdD : d ≤ D) (hP : RealEncoding P)
    (l : List Query) (hl : Inside (-1) l) :
    ∃ ys : Query → Layers J k d w L r A,
      (∀ q ∈ l, WellFormed P X D L r A (ys q)) ∧
      (∀ {lib : Library} {G R t : ℕ} {δ : ℝ},
        Bank lib (callBits L (A+6) 1 r) M d D G R δ →
        δ ≤ Real.exp (-callExponent (A+6) 1 r * L) → 2 ≤ t → G ≤ L^t →
        (∀ q ∈ l, Priced P X M D L r t A (ys q)) →
        ∀ v : X → J → Full k d, normalized P v →
          Ready h (family k d) (QueryNarrow.domain w) l v →
          Paid lib (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (PhaseLogCalls.run (family k d)
              (l.map (PhaseLogRetained.scale (-(h j))))) (v x j)))
            (l.length * cap M L r t A 1) (l.length * cap M L r t A 1) (peak M D G)
            (l.length * Real.exp (-A*L))) := by
  have build (q : Query) (hq : q ∈ l) :
      ∃ zs : Layers J k d w L r A, WellFormed P X D L r A zs ∧
        (∀ {lib : Library} {G R t : ℕ} {δ : ℝ},
        Bank lib (callBits L (A+6) 1 r) M d D G R δ →
        δ ≤ Real.exp (-callExponent (A+6) 1 r * L) → 2 ≤ t → G ≤ L^t →
        Priced P X M D L r t A zs → ∀ v : X → J → Full k d, normalized P v →
        QueryNarrow.domain w q v →
        Paid lib (fun x => pack P (v x)) (fun x => pack P
          (fun j => op k d (family k d (branch h q j).parameter) (v x j)))
          (cap M L r t A 1) (cap M L r t A 1) (peak M D G) (Real.exp (-A*L))) := by
    obtain ⟨zs,hn,ha,hv,_,hw'⟩ := paid_query (X := X) P hA le_rfl hL hk hkM
      (by simpa using hM) hMD hw (by simpa using hD)
      (fun j => (branch h q j).parameter) (scaled hh (hl q hq)) hd0 hdD
    refine ⟨zs,⟨hn,ha,hv⟩,?_⟩
    rintro lib G R t δ hB hδ ht hG ⟨b,f,hb,hf,hi⟩ v hv hw
    exact hw' hB hδ ht hG hb hf hi v hv hw
  choose! ys hy using build
  refine ⟨ys,fun q hq => (hy q hq).1,?_⟩
  intro lib G R t δ hB hδ ht hG hp v hv hd
  exact InteractionLayerPrice.program P h (family k d) hP l
    (domain := fun q x => normalized P x ∧ QueryNarrow.domain w q x)
    (fun _ _ _ => family_unitary k d _)
    (fun q hq v hv' => (hy q hq).2 hB hδ ht hG (hp q hq) v hv'.1 hv'.2)
    v (ready_norm P h (fun q hq j => (scaled hh (hl q hq) j).2.1) hv hd)

end FourierSchur.QuerySegmentsSession

end
end

-- Pulse Slot Bank Join Paid Basis
section

/-! The implementation-independent factor in §6 is polynomial. Only
expanding the tensor call gates contributes the remaining rate. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
open scoped Classical
namespace FourierSchur.QuerySegmentsSession
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank QueryPhysical Model
open PhaseLogCalls QueryPulseThreshold QueryPulse

open InteractionLayerPrice (Paid peak)
open QuerySegmentsBudget (programCap program_limits)

theorem paid_basis {A : ℝ} (hA : 0 ≤ A) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
    ∃ l : List Query, l.length ≤ L^3 ∧ Inside (-1) l ∧
      ∀ {J X : Type} [Fintype J] [Nonempty J] {k d w n M D : ℕ} [Nonempty (Fin d)]
        (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n), RealEncoding P →
      0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
      0 < d → d ≤ D →
      ∃ ys : Query → Layers J k d w L r (A+4),
      (∀ q ∈ l, WellFormed P X D L r (A+4) (ys q)) ∧
      (∀ {lib : Library} {G R t : ℕ} {δ : ℝ},
        Bank lib (callBits L (A+4+6) 1 r) M d D G R δ →
        δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) → 2 ≤ t → G ≤ L^t →
        (∀ q ∈ l, Priced P X M D L r t (A+4) (ys q)) →
        ∀ x : X → Coeff J k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        Paid lib (fun i => pack P (data (fun _ => 0) (x i))) (fun i => pack P (data h (x i)))
          (programCap M L r t A) (programCap M L r t A) (peak M D G) (Real.exp (-A*L))) := by
  obtain ⟨B,hB,hc⟩ := QuerySegmentsTargets.common_program (A:=A+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro L hL hl
  have h4 := (QueryPulseThreshold.base hL).1
  obtain ⟨l,hlp,hi,hn,hacc⟩ := hc L (by omega)
  have hn' : l.length ≤ L^3 := by
    have h₁ := hn.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    rw [show (L:ℝ)*(L:ℝ)^2 = (L:ℝ)^3 by ring] at h₁
    exact_mod_cast h₁
  refine ⟨l,hn',hi,?_⟩
  intro J X inst hnJ k d w n M D hd1 P hP hk hkM hM hMD hw hD h hh hd0 hdD
  obtain ⟨ys,hy,hr⟩ := QuerySegmentsSession.paid_run (X := X) P
    (by linarith : 0 ≤ A+4) hL hk hkM hM hMD hw hD h hh hd0 hdD hP l hi
  refine ⟨ys,hy,?_⟩
  intro lib G R t δ hb hδ ht hG hp x hx hd
  have hv : normalized P (fun i => data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  have hready : Ready h (family k d) (QueryNarrow.domain w) l (fun i => data (fun _ => 0) (x i)) := by
    obtain ⟨u,p,rfl⟩ := hlp
    exact QueryNarrow.all_queries h (fun j => ⟨(hh j).1,(hh j).2.1⟩) u p x hd
  have h₁ := hr hb hδ ht hG hp _ hv hready
  have h₂ := hacc ((Nat.cast_le.mpr hkM).trans hM) ((Nat.cast_le.mpr hb.scale).trans hD)
    h (fun j => ⟨(hh j).1,(hh j).2.1⟩) P x hx
  have hcap := program_limits M L r t A hn'
  refine (h₁.trans (Paid.ordinary h₂)).mono ?_ ?_ le_rfl ?_
  · rwa [add_zero]
  · rwa [add_zero]
  · have hu := QueryPulse.call_tolerance hn' (A+1)
    rw [show A+1+((3:ℕ):ℝ) = A+4 by norm_num; ring] at hu
    linarith [QueryPulse.three_errors h4 A, Real.exp_pos (-(A+1)*(L:ℝ))]

end FourierSchur.QuerySegmentsSession

end
end
