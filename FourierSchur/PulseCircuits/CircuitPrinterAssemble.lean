import FourierSchur.PulseCircuits.RetainedRegistersPath
import FourierSchur.CircuitAssembly.PhysicalIdle
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.Uniformity.AssemblyTM
import FourierSchur.PulseCircuits.RegisterBusProgram
import FourierSchur.SchurTransform.Padding
import Mathlib.Data.List.Forall2
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Gaussian.Sign
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.Interactions.LinkPlan
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.Interactions.SharePulse
import FourierSchur.SchurTransform.TrimmingCost
set_option Elab.async true

-- Circuit Printer Assemble
section

/-! Binary addressing of a phase / loaded pulse / return phase call. -/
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

open QueryPhysical
open RegisterBus (itemPhase itemPhase_trace itemPhase_printed)
open InteractionLayerEvolve (cutWidth)

variable {V A U B : Family} {lib : Library} {N M d w D G R t a b r i j c k : ℕ}
    {n : ℕ → ℕ} {δ H ε : ℝ}

def retain (n M d k : ℕ) :=
  if isTurn M d k then n+2*M else cutWidth (n+2*M) M d

def retainAt (n : ℕ → ℕ) (z : ℕ) :=
  retain (n z) (reqM (requestAt z)) (reqd (requestAt z)) (bandAt z)

theorem retainAt_fast (hn : Fast n) : Fast (retainAt n) := by
  have hm := reqM_fast.comp requestAt_fast
  have hd := reqd_fast.comp requestAt_fast
  have hr := bandAt_fast
  have ht := nprod (fast_const 2) hm
  have hw := nplus hn ht
  have hb := nplus (bandLog_small hd).binary (fast_const 2)
  have hk := nplus (nplus (fast_const 1) (bandLog_small (nplus ht (fast_const 1))).binary)
    (nplus hb hb)
  have he (x M d : ℕ) : cutWidth x M d =
      x + (2*M*(QueryKey.keyBits (2*M) d+1) + 2*M*Nat.clog 2 (d+1)) := by
    simp only [cutWidth,QueryScan.Input,BitCircuit.width_product,BitCircuit.width_function,
      Fintype.card_fin,CapacityCircuit.word_width]
    rfl
  change Fast (fun z => retainAt n z)
  simp only [retainAt,retain,he]
  exact (isTurn_fast hm hd hr).branch hw
    (nplus hw (nplus (nprod ht (nplus hk (fast_const 1)))
      (nprod ht (bandLog_small (nplus hd (fast_const 1))).binary)))

theorem retainAt_bound (hi : Installed V lib N M D G R δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N) (hd : (d:ℝ) ≤ Real.exp N)
    (hn : n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^t) :
    retainAt n (itemKey (request N M d w D a b) i j r c k) ≤ M*N^(t+2) := by
  have hN := (QueryPulseThreshold.base hi.1).1
  have hx : M ≤ M*N^t := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hy : M*N^2 ≤ M*N^t := lift_bound (by omega) ht
  have hz := InteractionLayerLink.label_width (n:=n (itemKey (request N M d w D a b) i j r c k)+2*M)
    hi.1 hM hm hd
  simp only [retainAt,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request]
  calc
    _ ≤ M*N^t*16 := by unfold retain; split <;> omega
    _ ≤ M*N^t*N^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
    _ = _ := by rw [pow_add,mul_assoc]

def frame (A U : Family) (z : ℕ) :=
  chain (chain (A z) (U z)) (Slot.undoCall (A z))

theorem frame_printed (ha : Printed A) (hu : Printed U) :
    Printed (frame A U) :=
  chain_printed (chain_printed ha hu) (Slot.undoCall_printed ha)

def unit (V A B : Family) (t : ℕ) (n : ℕ → ℕ) :=
  let F := frame B (itemPulse V (t+2) (retainAt n))
  frame A (fun z =>
    chain (chain (itemPhase n true z) (F z)) (itemPhase n false z))

theorem unit_printed (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (t : ℕ) (hn : Fast n) : Printed (unit V A B t n) :=
  frame_printed ha (chain_printed (chain_printed (itemPhase_printed hn true)
    (frame_printed hb (itemPulse_printed hv (t+2) (retainAt_fast hn))))
      (itemPhase_printed hn false))

def boundedAt (A : Family) (z K : ℕ) := (A z).1 ≤ K ∧ (A z).2.length ≤ K

theorem unit_trace (hi : Installed V lib N M D G R δ)
    (ht : 2 ≤ t) (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (hn : ∀ i j r c k,
      let z := itemKey (request N M d w D a b) i j r c k
      n z ≤ M*N^t ∧ boundedAt A z (M*N^t) ∧ boundedAt B z (M*N^t)) :
    ItemTrace V (unit V A B t n) lib N M d w D a b (t+17)
      (M*N^(t+17)) (cap M D N (t+17)) := by
  intro i j r _ c _ k _
  let z := itemKey (request N M d w D a b) i j r c k
  let H := cap M D N (t+17)
  have hN := (QueryPulseThreshold.base hi.1).1
  obtain ⟨h,⟨ha,ha'⟩,hb,hb'⟩ := hn i j r c k
  have hv := retainAt_bound (n:=n) hi ht hM hm hd' h
  obtain ⟨l,hl⟩ := (itemPulse_trace (n:=retainAt n) hi hd hD hm
    (hg.trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ t+2))) hv).1
  have hl' := hl.mono le_rfl (cap_bound (M:=M) (D:=D) hN
    (by omega : t+2+6 ≤ t+17))
  have h₁ : Trace V lib N M d D (M*N^t) H (A z) [] := Trace.gates _ ha ha'
  have h₂ : Trace V lib N M d D (M*N^t) H (B z) [] := Trace.gates _ hb hb'
  have he (back : Bool) : Trace V lib N M d D (M*N^(t+15)) H (itemPhase n back z) [] :=
    itemPhase_trace (n:=n) back hi.1 ht hM hm hd' h
  have hs := chain_trace (chain_trace h₂ hl') h₂.dagger
  have hc := chain_trace (chain_trace (he true) hs) (he false)
  have hw := chain_trace (chain_trace h₁ hc) h₁.dagger
  have hu : M*N^t ≤ M*N^(t+15) := lift_bound (by omega) (by omega)
  have hv' : M*N^(t+2+6) ≤ M*N^(t+15) := lift_bound (by omega) (by omega)
  have hf : M*N^(t+15)*7 ≤ M*N^(t+17) := by
    calc
      _ ≤ M*N^(t+15)*N^2 := Nat.mul_le_mul_left _
        ((by decide : 7 ≤ 4^2).trans (Nat.pow_le_pow_left hN 2))
      _ = _ := by rw [show t+17=t+15+2 by omega,pow_add N (t+15),mul_assoc]
  have h' := hw.mono (by omega : _ ≤ M*N^(t+17)) le_rfl
  exact ⟨h'.1.trans (Nat.le_succ _),_,h'⟩

end FourierSchur.CircuitPrinter

end
end

-- Interaction Layer General Unit
section

/-! Only the installed pulse uses the larger clock. Both wire layouts,
both phase sweeps and the digit controls are addressed at the original
analytical key. In particular, the cycle count need not fit inside the
nominal degree-ten loop. -/
set_option autoImplicit true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open RegisterBus (itemPhase itemPhase_printed)
open EffectiveLibraryBits (Fast fast_const)
open scoped Classical

variable {V A B : Family} {lib : Library} {n : ℕ → ℕ} {δ : ℝ}
  {t H N M d w D a b i j r c k G R p : ℕ}

def slow (p q : ℕ) :=
  request (multiplier p*reqN q) (reqM q) (reqd q) (reqw q) (reqD q) (reqa q) (reqb q)

theorem slow_fast (p : ℕ) : Fast (slow p) :=
  request_fast (SmallUniform.nprod (fast_const _) reqN_fast)
    reqM_fast reqd_fast reqw_fast reqD_fast reqa_fast reqb_fast

def largePulse (V : Family) (p t : ℕ) (n : ℕ → ℕ) (z : ℕ) :=
  Slot.pulsePrinter V t (Slot.pulseKey (slow p (requestAt z)) (itemDepth z) (n z))

def assembly (V A B : Family) (p t : ℕ) (n : ℕ → ℕ) :=
  let F := frame B (largePulse V p (t+2) (retainAt n))
  frame A (fun z =>
    chain (chain (itemPhase n true z) (F z)) (itemPhase n false z))

theorem assembly_printed (hv : Printed V) (ha : Printed A) (hb : Printed B)
    (p t : ℕ) (hn : Fast n) : Printed (assembly V A B p t n) := by
  have hp : Printed (largePulse V p (t+2) (retainAt n)) :=
    (Slot.pulsePrinter_printed hv _).reindex
      (Slot.pulseKey_fast ((slow_fast p).comp requestAt_fast) itemDepth_fast (retainAt_fast hn))
  exact frame_printed ha (chain_printed (chain_printed (itemPhase_printed hn true)
    (frame_printed hb hp)) (itemPhase_printed hn false))

/-- The same physical cell, with its layout parameters fixed, occurs at
row and cycle zero of the installed device. This identity is pointwise,
including the actual list of gates and all wire numbers. -/
theorem assembly_item (V A B : Family) (p t : ℕ) (n : ℕ → ℕ)
    (N M d w D a b i j r c k : ℕ) :
    let z := itemKey (request N M d w D a b) i j r c k
    assembly V A B p t n z =
      CircuitPrinter.unit V (fun _ => A z) (fun _ => B z) t (fun _ => n z)
        (itemKey (request (multiplier p*N) M d w D a b) i j 0 0 k) := by
  simp only [assembly,CircuitPrinter.unit,frame,largePulse,itemPulse,itemDepth,itemPhase,
    retainAt,requestAt_itemKey,bandAt_itemKey,slow,reqN_request,reqM_request,reqd_request,
    reqw_request,reqD_request,reqa_request,reqb_request]

def sizeCost (t : ℕ) := 2*(t+17)

def short (A B : Family) (n : ℕ → ℕ) (z budget : ℕ) :=
  n z ≤ budget ∧ boundedAt A z budget ∧ boundedAt B z budget

theorem assembly_bill (hi : Installed V lib (multiplier p*N) M D G R δ)
    (ht : 2 ≤ t) (hp : multiplier p ≤ N) (hM : 0 < M)
    (hd : 0 < d) (hD : d ≤ D) (hm : (M:ℝ) ≤ Real.exp N) (he : (d:ℝ) ≤ Real.exp N)
    (hg : G ≤ (multiplier p*N)^t)
    (hn : ∀ i j, ∀ r < N^6, ∀ c < iterations N p, ∀ k < bandSize M d,
      short A B n (itemKey (request N M d w D a b) i j r c k) (M*(multiplier p*N)^t)) :
    Bill V (assembly V A B p t n) lib (multiplier p*N) p N M d w D a b (sizeCost t)
      (M*N^sizeCost t) (cap M D N (sizeCost t)) := by
  intro i j r hr c hc k hk
  let H := multiplier p*N
  let z := itemKey (request N M d w D a b) i j r c k
  have hH : 0 < H := lt_of_lt_of_le (by decide : 0 < 4) (QueryPulseThreshold.base hi.1).1
  have hu : Real.exp N ≤ Real.exp H :=
    Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_mul_of_pos_left N (Nat.succ_pos _)))
  have hb := unit_trace (w:=w) (a:=a) (b:=b) (n:=fun _ => n z) (A:=fun _ => A z)
    (B:=fun _ => B z) hi ht hM (hm.trans hu) hd hD (he.trans hu) hg
    (fun _ _ _ _ _ => hn i j r hr c hc k hk)
  have hpos : 0 < ticks H := Nat.pow_pos hH
  obtain ⟨hv,l,hl⟩ := hb i j 0 (Nat.pow_pos hH) 0 hpos k hk
  have hu' : H^(t+17) ≤ N^sizeCost t := by
    rw [sizeCost,pow_mul,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right N hp) _
  have hf : cap M D H (t+17) ≤ cap M D N (sizeCost t) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu') (by positivity)
  have hg' := Nat.mul_le_mul_left M hu'
  dsimp only
  rw [assembly_item]
  exact ⟨hv.trans (Nat.succ_le_succ hg'),l,hl.mono hg' hf⟩

end FourierSchur.InteractionLayerGeneral

end
end

-- Register Bus Digital
section

/-! Evaluation at a finite precision never requires the exact floor of
an analytic coefficient. A rational approximation is clipped, then rounded.
The two signed registers are always computed from the same clipped time. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open EffectiveLibraryBits EffectiveLibraryBinary SmallUniform A2TM SmallEraseTM
open QueryPrecision (time time_error time_bound)
open ElementaryFixed (quant val)
open NandCompiler (join)
open Model (Bits)
open BitCircuit (code)
variable {α : Type} [Data α] {p : α → ℕ} {t : α → ℝ}

def cap (x : ℝ) := if x ≤ -1 then (-1:ℝ) else if x ≤ 1 then x else 1

theorem cap_bound (x : ℝ) : |cap x| ≤ 1 := by
  rw [abs_le]
  unfold cap
  split_ifs <;> constructor <;> linarith

theorem cap_error {x y e : ℝ} (hx : |x| ≤ 1) (he : |y-x| ≤ e) : |cap y-x| ≤ e := by
  rw [abs_le] at hx he ⊢
  unfold cap
  split_ifs <;> constructor <;> linarith

theorem cap_exact (ht : Exact t) : Exact (fun z => cap (t z)) :=
  Exact.branch (ht.le Exact.one.neg) Exact.one.neg
    (Exact.branch (ht.le Exact.one) ht Exact.one)

theorem time_exact (ht : Exact t) (hp : Small p) :
    Exact (fun z => time (p z) (cap (t z))) := by
  have hf := ((cap_exact ht).mul (Exact.two.pow hp)).floor
  have he (z : α) : time (p z) (cap (t z)) =
      dyad (p z) ⌊cap (t z) * 2^(p z)⌋ := by
    have h₁ : 1 ≤ (2:ℝ)^p z := one_le_pow₀ (by norm_num)
    have hl := Int.floor_le (cap (t z) * 2^(p z))
    have hu := Int.lt_floor_add_one (cap (t z) * 2^(p z))
    have hb : |cap (t z) * 2^(p z)| ≤ 2^(p z) := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(p z))]
      exact mul_le_of_le_one_left (by positivity) (cap_bound _)
    unfold time quant dyad
    apply ElementaryFixed.val_int
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(p z)),div_le_iff₀ (by positivity),abs_le]
    constructor <;> nlinarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  simp only [he]
  exact exact_dyad hp hf

theorem approximate (ht : Printable t) (hp : Small p) :
    ∃ u : α → ℝ, Exact u ∧ ∀ z, |u z| ≤ 1 ∧ (|t z| ≤ 1 → |u z-t z| ≤ err (p z)) := by
  have hq := hp.add (Small.const 1)
  obtain ⟨y,hy,he⟩ := ht hq
  refine ⟨_,time_exact hy hq,fun z => ⟨time_bound _ (cap_bound _),?_⟩⟩
  intro h
  exact (abs_sub_le _ (cap (y z)) _).trans ((add_le_add
    (time_error _ (cap_bound _)) (cap_error h (he z))).trans_eq (err_add _))

def span (p : ℕ) := 1+((2*p+4)+(2*p+4))
def pair (p : ℕ) (b : Bool) (x : ℝ) : Bits (span p) :=
  join (code b) (join (code (quant p x)) (code (quant p (-x))))

def read (p : ℕ) (b : Bool) (x : ℝ) (j : ℕ) :=
  if j < 1 then b else if j-1 < 2*p+4 then
    (quant p x).toNat.testBit (j-1) else (quant p (-x)).toNat.testBit (j-1-(2*p+4))

theorem read_pair (p : ℕ) (b : Bool) (x : ℝ) :
    (fun j : Fin (span p) => read p b x j.val) = pair p b x := by
  unfold pair
  apply NandCompiler.bits_ext
  · intro i
    rw [NandCompiler.join_left]
    change read p b x i.val = b
    rw [read,if_pos i.isLt]
  intro i
  rw [NandCompiler.join_right]
  let w := 2*p+4
  have h : (fun j : Fin (w+w) => read p b x (1+j.val)) =
      join (code (quant p x)) (code (quant p (-x))) := by
    apply NandCompiler.bits_ext
    · intro j
      refine Eq.trans ?_ (NandCompiler.join_left (code (quant p x)) (code (quant p (-x))) j).symm
      change read p b x (1+j.val) = (quant p x).toNat.testBit j.val
      rw [read,if_neg (by omega : ¬1+j.val < 1),Nat.add_sub_cancel_left,if_pos j.isLt]
    intro j
    refine Eq.trans ?_ (NandCompiler.join_right (code (quant p x)) (code (quant p (-x))) j).symm
    change read p b x (1+(w+j.val)) = (quant p (-x)).toNat.testBit j.val
    rw [read,if_neg (by omega : ¬1+(w+j.val) < 1),Nat.add_sub_cancel_left,
      if_neg (by unfold w; omega : ¬w+j.val < 2*p+4),Nat.add_sub_cancel_left]
  exact congrFun h i

section
variable {P J : ℕ → ℕ} {T : ℕ → ℝ} {B : ℕ → Bool}

theorem quant_fast (hp : Small P) (ht : Exact T) :
    Fast (fun z => (quant (P z) (T z)).toNat) :=
  intWord_fast (((Small.const 2).mul hp).add (Small.const 4))
    ((ht.mul (Exact.two.pow hp)).floor)

theorem read_fast (hp : Small P) (hb : Fast B) (ht : Exact T) (hj : Fast J) :
    Fast (fun z => read (P z) (B z) (T z) (J z)) := by
  have hw := nplus (nprod (fast_const 2) hp.binary) (fast_const 4)
  have hi := nat_sub.comp (hj.pair (fast_const 1))
  exact A2TM.choose (nat_lt.comp (hj.pair (fast_const 1))) hb
    (A2TM.choose (nat_lt.comp (hi.pair hw))
      (testbit_two (quant_fast hp ht) hi)
      (testbit_two (quant_fast hp ht.neg) (nat_sub.comp (hi.pair hw))))

end

def table (p : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ) (z : ℕ) : Plan :=
  fun i => read (p z) (b (z,i)) (t (z,i))

theorem table_read (p : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ) (z i : ℕ) :
    row (table p b t z) i (span (p z)) = pair (p z) (b (z,i)) (t (z,i)) :=
  read_pair _ _ _

theorem indexed {p : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    (hp : Small p) (hb : Fast b) (ht : Exact t) : Indexed (table p b t) := by
  intro i j hi hj
  have h := (fast_id (α:=ℕ)).pair hi
  exact read_fast hp (hb.comp h) (ht.comp h) hj

theorem program {p : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    {n w : ℕ → ℕ} {X : ℕ → ℕ → ℕ}
    (hp : Small p) (hb : Fast b) (ht : Printable t)
    (hn : Fast n) (hw : Fast w) (hx : TableBits X) :
    ∃ u : ℕ × ℕ → ℝ, Exact u ∧
      TableRows (fun z => rows (n z) (w z) (span (p z)) (X z) (table p b u z)) ∧
      (∀ z i, |u (z,i)| ≤ 1 ∧ (|t (z,i)| ≤ 1 → |u (z,i)-t (z,i)| ≤ err (p z))) := by
  obtain ⟨u,hu,he⟩ := approximate ht (hp.comp (fast_id (α:=ℕ × ℕ)).fst)
  have hd := nplus (nprod (fast_const 2) hp.binary) (fast_const 4)
  exact ⟨u,hu,rows_fast hn hw (nplus (fast_const 1) (nplus hd hd)) hx
    (indexed hp hb hu),fun z i => he (z,i)⟩

end FourierSchur.RegisterBus.Clock

end
end

-- Register Bus Header
section

/-! A length tag is copied before the two signed time fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open EffectiveLibraryBits EffectiveLibraryBinary SmallUniform A2TM
open NandCompiler (join)
open BitCircuit (code)
open Model (Bits)

def header (p M : ℕ) := Nat.clog 2 (M+1) + span p

def headTable (p M : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ) (z : ℕ) : Plan :=
  fun k j => if j < Nat.clog 2 (M z+1) then k.testBit j
    else table p b t z k (j-Nat.clog 2 (M z+1))

theorem headTable_read (p M : ℕ → ℕ) (b : ℕ × ℕ → Bool) (t : ℕ × ℕ → ℝ)
    (z : ℕ) (k : Fin (M z+1)) :
    row (headTable p M b t z) k.val (header (p z) (M z)) =
      join (code k) (pair (p z) (b (z,k.val)) (t (z,k.val))) := by
  apply NandCompiler.bits_ext
  · intro i
    refine Eq.trans ?_ (NandCompiler.join_left (code k) (pair (p z) (b (z,k.val)) (t (z,k.val))) i).symm
    change headTable p M b t z k.val i.val = (RoutingCircuit.toBits k).toNat.testBit i.val
    rw [RoutingCircuit.toBits_val,headTable,if_pos i.isLt]
  intro i
  refine Eq.trans ?_ (NandCompiler.join_right (code k) (pair (p z) (b (z,k.val)) (t (z,k.val))) i).symm
  rw [← table_read]
  let w := Nat.clog 2 (M z+1)
  change headTable p M b t z k.val (w+i.val) = table p b t z k.val i.val
  rw [headTable,if_neg (by unfold w; omega : ¬ w+i.val < Nat.clog 2 (M z + 1))]
  exact congrArg (table p b t z k.val) (Nat.add_sub_cancel_left w i.val)

theorem header_fast {p M : ℕ → ℕ} (hp : Fast p) (hm : Fast M) :
    Fast (fun z => header (p z) (M z)) := by
  have hd := nplus (nprod (fast_const 2) hp) (fast_const 4)
  exact nplus (InteractionLayerWindow.clog_fast.comp (nplus hm (fast_const 1)))
    (nplus (fast_const 1) (nplus hd hd))

theorem header_indexed {p M : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    (hp : Small p) (hm : Fast M) (hb : Fast b) (ht : Exact t) :
    Indexed (headTable p M b t) := by
  intro i j hi hj
  have hw := InteractionLayerWindow.clog_fast.comp (nplus hm (fast_const 1))
  unfold headTable
  exact A2TM.choose (nat_lt.comp (hj.pair hw)) (testbit_two hi hj)
    (indexed hp hb ht hi (nat_sub.comp (hj.pair hw)))

end FourierSchur.RegisterBus.Clock

end
end

-- Register Bus Nearest
section

/-! Half a unit for analytic approximation and half for signed rounding.
The output remains in the original register width. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open EffectiveLibraryBits A2TM SmallEraseTM
open QueryPrecision (time time_bound time_error)
open ElementaryFixed (quant W val)

theorem down {x : ℝ} (hx : |x| ≤ 1) (p : ℕ) : time p x ≤ x := by
  have h₁ : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have h₂ : 0 < (2:ℝ)^p := by positivity
  have hi := Int.floor_le (x*2^p)
  have hj := Int.lt_floor_add_one (x*2^p)
  have hb : |x*2^p| ≤ (2:ℝ)^p := by
    rw [abs_mul,abs_of_pos h₂]
    exact mul_le_of_le_one_left h₂.le hx
  rw [time,quant,ElementaryFixed.val_int]
  · exact (div_le_iff₀ h₂).mpr hi
  rw [abs_div,abs_of_pos h₂,div_le_iff₀ h₂,abs_le]
  constructor <;> nlinarith [(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem endpoint (p : ℕ) : time p 1 = 1 := by
  have h₁ : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have h₂ : 0 < (2:ℝ)^p := by positivity
  have h : ⌊(2:ℝ)^p⌋ = (2:ℤ)^p := by
    rw [← Int.floor_intCast ((2:ℤ)^p) (R:=ℝ)]
    norm_cast
  rw [time,quant,one_mul,h,ElementaryFixed.val_int] <;> push_cast <;> rw [div_self h₂.ne']
  rw [abs_one]
  linarith

def nearest (p : ℕ) (y : ℝ) := time p (cap (cap y + err (p+1)))

theorem nearest_error (p : ℕ) (y : ℝ) : |nearest p y-cap y| ≤ err (p+1) := by
  have hh := abs_le.mp (cap_bound y)
  have he : 0 < err (p+1) := by unfold err; positivity
  by_cases h : cap y + err (p+1) ≤ 1
  · have hl : |cap y + err (p+1)| ≤ 1 := abs_le.mpr ⟨by linarith,h⟩
    have ha : cap (cap y + err (p+1)) = cap y + err (p+1) := by
      rw [cap,if_neg (by linarith : ¬cap y + err (p+1) ≤ -1),if_pos h]
    have hb : |time p (cap y + err (p+1)) - (cap y + err (p+1))| ≤ err p :=
      time_error _ hl
    rw [nearest,ha,abs_le]
    constructor <;> linarith [down hl p,(abs_le.mp hb).1,err_add p]
  have ha : cap (cap y + err (p+1)) = 1 := by
    rw [cap,if_neg (by linarith : ¬cap y + err (p+1) ≤ -1),if_neg h]
  rw [nearest,ha,endpoint,abs_le]
  constructor <;> linarith

theorem nearest_exact {α : Type} [Data α] {p : α → ℕ} {y : α → ℝ}
    (hp : Small p) (hy : Exact y) : Exact (fun z => nearest (p z) (y z)) :=
  time_exact ((cap_exact hy).add (Exact.two.pow (hp.add (Small.const 1))).inv) hp

def Fit (p : ℕ) (x u : ℝ) : Prop :=
  (∃ v : W p, val v = u) ∧ |u| ≤ 1 ∧ (|x| ≤ 1 → |u-x| ≤ err p)

theorem fit {α : Type} [Data α] {p : α → ℕ} {t : α → ℝ} (ht : Printable t) (hp : Small p) :
    ∃ u : α → ℝ, Exact u ∧ ∀ z, Fit (p z) (t z) (u z) := by
  obtain ⟨y,hy,he⟩ := ht (hp.add (Small.const 1))
  refine ⟨_,nearest_exact hp hy,fun z => ⟨⟨quant _ _,rfl⟩,time_bound _ (cap_bound _),?_⟩⟩
  intro h
  exact (abs_sub_le _ (cap (y z)) _).trans ((add_le_add
    (nearest_error _ _) (cap_error h (he z))).trans_eq (err_add _))

end FourierSchur.RegisterBus.Clock

end
end

-- Retained Registers Shift
section

/-! The shift on the public pulse constant uses exact signed integers.
Both orientations are formed after extending the sign. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model ElementaryFixed RegisterBus
open NandCompiler (join)
open BitCircuit (code)
variable {m a p : ℕ}

def up (p m i : ℕ) (t : ℤ) : W p := BitVec.ofInt _ (t * 2^(p-(m+i)))

theorem exact_up (t : ℤ) (i : ℕ) (hp : m+i ≤ p) :
    quant p (((2:ℝ)^i)⁻¹ * ((t:ℝ) / 2^m)) = up p m i t := by
  have e : ((2:ℝ)^i)⁻¹ * ((t:ℝ) / 2^m) * 2^p = ((t * 2^(p-(m+i)) : ℤ):ℝ) := by
    push_cast
    have h : (2:ℝ)^p = 2^m * 2^i * 2^(p-(m+i)) := by
      rw [← pow_add,← pow_add,Nat.add_sub_of_le hp]
    rw [h]
    field_simp
  rw [quant,e,Int.floor_intCast]
  rfl

theorem up_digit (i : Fin a) (x : W m) : up (m+a) m i.val x.toInt = digit x i := by
  rw [up,digit,show m+a-(m+i.val) = a-i.val by omega]

theorem signed_up (b : Bool) (i : ℕ) (x : W m) (hp : m+i ≤ p) :
    Clock.pair p b (((2:ℝ)^i)⁻¹ * val x) =
      join (code b) (join (code (up p m i x.toInt)) (code (up p m i (-x.toInt)))) := by
  have e : -(((2:ℝ)^i)⁻¹ * val x) = ((2:ℝ)^i)⁻¹ * (((-x.toInt:ℤ):ℝ) / 2^m) := by
    simp only [val,Int.cast_neg,neg_div,mul_neg]
  rw [Clock.pair,e,exact_up _ i hp,val,exact_up _ i hp]

theorem up_value (i : ℕ) (x : W m) (hx : |val x| ≤ 1) (hp : m+i ≤ p) :
    val (up p m i x.toInt) = ((2:ℝ)^i)⁻¹ * val x := by
  have hb : |((2:ℝ)^i)⁻¹ * val x| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^i)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).trans hx
  have h : ((x.toInt * 2^(p-(m+i)) : ℤ):ℝ) / 2^p = ((2:ℝ)^i)⁻¹ * val x := by
    push_cast
    have h : (2:ℝ)^p = 2^m * 2^i * 2^(p-(m+i)) := by
      rw [← pow_add,← pow_add,Nat.add_sub_of_le hp]
    rw [h,val]
    field_simp
  rw [up,val_int,h]
  rw [h]
  exact hb.trans (by linarith [one_le_pow₀ (n:=p) (by norm_num : 1 ≤ (2:ℝ))])

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Enable
section

/-! Materializing the high length field, the enable bit and both rounded
times.  One rational time is shared by every active length at this address. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter InteractionLayerNext
open EffectiveLibraryBits A2TM SmallEraseTM
open Numerics (natural mul neg)
open QueryPrecision (time time_bound time_error)
open ElementaryFixed (val quant W)
open NandCompiler (join)

def limit (z : ℕ) := reqM (requestAt z)
def digits (z : ℕ) := Slot.bits (reqN (requestAt z))
def width (z : ℕ) := Clock.header (digits z) (limit z)
variable [Timing]

def steps (z : ℕ) := max least (reqN (requestAt z))
def enabled (z k : ℕ) := active (steps z) (limit z) (reqd (requestAt z))
  (rowAt z) (cycleAt z) (bandAt z) k
def signal (z : ℕ) := value (steps z) (limit z) (reqd (requestAt z)) (cycleAt z) (bandAt z)
  (-((reqD (requestAt z)):ℝ) * Numeric.bounded z)

def wave (Z : ℕ → ℕ) (u : ℕ → ℝ) (q : ℕ × ℕ) :=
  if enabled (Z q.1) q.2 then u q.1 else 0

def table (Z : ℕ → ℕ) (u : ℕ → ℝ) :=
  Clock.headTable (fun z => digits (Z z)) (fun z => limit (Z z))
    (fun q => enabled (Z q.1) q.2) (wave Z u)

theorem read (Z : ℕ → ℕ) (u : ℕ → ℝ) (z : ℕ) (k : Fin (limit (Z z)+1)) :
    Clock.row (table Z u z) k.val (width (Z z)) =
      join (BitCircuit.code k) (Clock.pair (digits (Z z)) (enabled (Z z) k.val)
        (wave Z u (z,k.val))) :=
  Clock.headTable_read _ _ _ _ _ _

omit [Timing] in
theorem limit_fast : Fast limit := reqM_fast.comp requestAt_fast
omit [Timing] in
theorem digits_fast : Fast digits := Slot.bits_fast (reqN_fast.comp requestAt_fast)
omit [Timing] in
theorem width_fast : Fast width := Clock.header_fast digits_fast limit_fast
theorem steps_fast : Fast steps :=
  SmallUniform.max_fast (fast_const _) (reqN_fast.comp requestAt_fast)

theorem enabled_fast {α : Type} [Data α] {Z k : α → ℕ} (hz : Fast Z) (hk : Fast k) :
    Fast (fun z => enabled (Z z) (k z)) :=
  active_fast (steps_fast.comp hz) (limit_fast.comp hz)
    ((reqd_fast.comp requestAt_fast).comp hz) (rowAt_fast.comp hz)
    (cycleAt_fast.comp hz) (bandAt_fast.comp hz) hk

theorem wave_exact {Z : ℕ → ℕ} {u : ℕ → ℝ} (hz : Fast Z) (hu : Exact u) :
    Exact (wave Z u) := by
  let hi := fast_id (α:=ℕ×ℕ)
  have hb := enabled_fast (hz.comp hi.fst) hi.snd
  have h : Fast (fun q : ℕ × ℕ => decide (enabled (Z q.1) q.2 = true)) := by
    simpa using hb
  exact Exact.branch h (hu.comp hi.fst) Exact.zero

def Good (Z : ℕ → ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ z, Clock.Fit (prec (steps (Z z))) (signal (Z z)) (u z)

variable {Z : ℕ → ℕ}
omit [Timing] in
theorem digits_small (hN : Small (fun z => reqN (requestAt (Z z)))) :
    Small (fun z => digits (Z z)) := by
  have h : (fun z => digits (Z z)) =
      (fun z => Slot.bits 1 * reqN (requestAt (Z z))) := funext fun _ => Slot.bits_linear _
  rw [h]
  exact (Small.const _).mul hN

theorem signal_print (hz : Fast Z) (hN : Small (fun z => reqN (requestAt (Z z)))) :
    Printable (fun z => signal (Z z)) := by
  have hi := requestAt_fast.comp hz
  intro idx hf₂
  exact value_printable (fixed hN) (fun _ => le_max_left _ _)
    (reqM_fast.comp hi) (reqd_fast.comp hi) (cycleAt_fast.comp hz) (bandAt_fast.comp hz)
    (mul (neg (printable_exact (natural (reqD_fast.comp hi)))) (Numeric.bounded_print hz)) hf₂

omit [Timing] in
theorem indexed_head_comp {p M : ℕ → ℕ} {b : ℕ × ℕ → Bool} {t : ℕ × ℕ → ℝ}
    {f : ℕ → ℕ} (hp : Small (fun z => p (f z))) (hm : Fast (fun z => M (f z)))
    (hb : Fast (fun q : ℕ × ℕ => b (f q.1,q.2)))
    (ht : Exact (fun q : ℕ × ℕ => t (f q.1,q.2))) :
    Clock.Indexed (fun z => Clock.headTable p M b t (f z)) := by
  intro i j hi hj
  exact Clock.header_indexed (p:=fun z => p (f z)) (M:=fun z => M (f z))
    (b:=fun q => b (f q.1,q.2)) (t:=fun q => t (f q.1,q.2)) hp hm hb ht hi hj

attribute [local irreducible] enabled digits limit signal steps

set_option maxHeartbeats 250000 in
theorem table_indexed {u : ℕ → ℝ} (hz : Fast Z)
    (hN : Small (fun z => reqN (requestAt (Z z)))) (hu : Exact u) :
    Clock.Indexed (fun z => table Z u z.unpair.1) := by
  have hf := TMPair.unpair.fst
  let hi := fast_id (α:=ℕ × ℕ)
  have hk := hz.comp hf
  intro i j hi' hj'
  refine indexed_head_comp (p:=fun z => digits (Z z)) (M:=fun z => limit (Z z))
    (b:=fun q => enabled (Z q.1) q.2) (t:=wave Z u) (f:=fun z => z.unpair.1)
    ?_ ?_ ?_ ?_ hi' hj'
  · exact (digits_small hN).comp hf
  · exact limit_fast.comp hk
  · exact enabled_fast (hk.comp hi.fst) hi.snd
  · exact wave_exact (Z:=fun z => Z z.unpair.1) (u:=fun z => u z.unpair.1) hk (hu.comp hf)

theorem print (hz : Fast Z) (hN : Small (fun z => reqN (requestAt (Z z)))) :
    ∃ u : ℕ → ℝ, Good Z u ∧ Clock.Indexed (fun z => table Z u z.unpair.1) := by
  obtain ⟨u,hu,he⟩ := Clock.fit (signal_print hz hN) (prec_small (fixed hN))
  refine ⟨u,?_,table_indexed hz hN hu⟩
  unfold Good steps
  exact he

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Trajectory
section

/-! The actual trajectory visits every public address, even idle cycles
and bands. The error is measured once per mathematical row. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLedger (cycles err)
open InteractionLayerShare (FullFamily Positive)
variable {X : Type}

def Accurate (N M d : ℕ) (b : ℝ) (u : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ r c s, Clock.Fit (prec N) (value N M d c s b) (u r c s)

abbrev lanes (M d : ℕ) := Fintype.card (Band M d)

def Trace (N M d D w r : ℕ) (u : ℕ → ℕ → ℝ)
    (f : ℕ → FullFamily M d X) : Prop :=
  ∀ c < cycles N Timing.power (1+4), ∀ l : Fin (lanes M d), ∀ k : Positive M,
    Fired D w (prec N) ((enumerate M d).symm l) (active N M d r c l.val k.val.val)
      (u c l.val) (f (c*lanes M d+l.val) k) (f (c*lanes M d+l.val+1) k)

def Track (N M d D w : ℕ) (b : ℝ) (u : ℕ → ℕ → ℕ → ℝ)
    (v y : FullFamily M d X) : Prop :=
  Accurate N M d b u ∧ ∃ (z : ℕ → FullFamily M d X) (f : ℕ → ℕ → FullFamily M d X),
    z 0 = v ∧ z (N^6) = y ∧ ∀ r < N^6,
      f r 0 = z r ∧ Trace N M d D w r (u r) (f r) ∧
      (∀ k i, ‖f r (cycles N Timing.power (1+4)*lanes M d) k i-z (r+1) k i‖ ≤
        err N (1+4) * ‖z r k i‖) ∧ (∀ k i, ‖z (r+1) k i‖ = ‖z r k i‖)

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Rounding
section

/-! Error of the emitted register list, including branch-dependent digital
angles. Bounds use the pulse count only, independently of the number of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RegisterBus.Clock
open QueryPulse GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set
open QueryPrecision ElementaryFixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

def Aligned (w : Pulse.Word (Fin q)) (z : RegisterWord q p) : Prop :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ Fit p x.2 (val y.2)) w z

theorem Aligned.length {w : Pulse.Word (Fin q)} {z : RegisterWord q p} (h : Aligned w z) :
    w.length = z.length := List.Forall₂.length_eq h

theorem Aligned.bounded {w : Pulse.Word (Fin q)} {z : RegisterWord q p} (h : Aligned w z) :
    ∀ a ∈ decode z, |a.2| ≤ 1 := by
  unfold Aligned at h
  induction h with
  | nil => simp [decode]
  | cons ha _ ih =>
    intro a he
    rcases List.mem_cons.mp he with rfl|he
    · exact ha.2.2.1
    exact ih a he

theorem grid_error {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    {w : Pulse.Word (Fin q)} (hw : ∀ a ∈ w, |a.2| ≤ 1)
    {B : ℝ} {z : RegisterWord q (QueryPrecision.bits B L)} (hz : Aligned w z) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (decode z) f v - evolve F w f v‖ ≤
      w.length * (Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L)) := by
  unfold Aligned at hz
  induction hz generalizing v with
  | nil => simp [decode,evolve]
  | @cons x y w z ha _ ih =>
    rcases x with ⟨i,a⟩
    rcases y with ⟨j,u⟩
    have he : i = j := ha.1
    subst j
    let b := val u
    have hw' : |a| ≤ 1 := hw _ List.mem_cons_self
    have ht := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      (F.P i (b*f) v) ((F.norm ..).trans hv)
    have hh : ‖F.P i (b*f) v - F.P i (a*f) v‖ ≤ Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L) := by
      refine (one_lipschitz F h i v hv (a*f) (b*f)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans
        ((ha.2.2.2 hw').trans (precision B L))
    simp only [decode,List.map_cons,evolve,Module.End.mul_apply,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (evolve F w f (F.P i (b*f) v)) _).trans
      (add_le_add ht ?_)
    rw [← map_sub,evolve_norm]
    exact hh

theorem common_grid {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    {w : Pulse.Word (Fin q)} (hw : ∀ a ∈ w, |a.2| ≤ 1)
    (d : ℕ) (hl : w.length ≤ L^d) (A : ℝ)
    {z : RegisterWord q (angleBits L d m A Z)} (hz : Aligned w z) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (decode z) f v - evolve F w f v‖ ≤ Real.exp (-A*L) := by
  have hc : (w.length:ℝ) ≤ (L:ℝ)^d := by exact_mod_cast hl
  refine (grid_error (B:=A + Z + m + d) hf F h hw hz v hv).trans ?_
  refine (mul_le_mul (hc.trans (power_cost L d)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_cost L m) (Real.exp_pos _).le)
    (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end FourierSchur.RegisterBus.Clock

end
end

-- Register Bus Choice
section

/-! Exactly one active lane per occupied cycle on each retained length.
The padded rows and cycles have no active lane. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open InteractionLayerLedger.Comb (Band enumerate)
variable {N M d k c r e i : ℕ}

def turnLane (h : k ≤ M) (a : Bool) (he : e < Nat.clog 2 k)
    (N d c : ℕ) : Fin (lanes M d) :=
  let t := Nat.clog_mono_right 2 h
  let g : Fin (Nat.clog 2 M+1) := ⟨Nat.clog 2 k,by omega⟩
  let u : Fin (Nat.clog 2 M+1) := ⟨e,by omega⟩
  let j := turnLetter N (Nat.clog 2 k) c
  enumerate M d (g,.inl (a,u,⟨j.val,by have := j.isLt; omega⟩))

def cutLane (h : k ≤ M) (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d)
    (N c : ℕ) : Fin (lanes M d) :=
  let t := Nat.clog_mono_right 2 h
  let g : Fin (Nat.clog 2 M+1) := ⟨Nat.clog 2 k,by omega⟩
  let u := hi.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right t 2))
  enumerate M d (g,.inr (⟨i,u⟩,cutLetter N c))

omit [Timing] in
theorem left_right (a : Bool) : (finTwoEquiv.symm a).val ≤ 1 :=
  Nat.le_of_lt_succ (finTwoEquiv.symm a).isLt

omit [Timing] in
theorem turn_lt {a : Bool} (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm a).val * Nat.clog 2 k + e) : r < 2*Nat.clog 2 k := by
  have h := Nat.mul_le_mul_right (Nat.clog 2 k) (left_right a)
  omega

omit [Timing] in
theorem turn_unique {x y : Bool} {u v g : ℕ} (hu : u < g) (hv : v < g)
    (h : (finTwoEquiv.symm x).val*g+u = (finTwoEquiv.symm y).val*g+v) :
    x = y ∧ u = v := by
  cases x <;> cases y <;>
    simp only [show (finTwoEquiv.symm false).val = 0 from rfl,
      show (finTwoEquiv.symm true).val = 1 from rfl,zero_mul,one_mul] at h <;>
    first | exact ⟨rfl,by omega⟩ | omega

theorem turn_choice (hk : 0 < k) (hm : k ≤ M) (a : Bool) (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm a).val*Nat.clog 2 k+e) (l : Fin (lanes M d)) :
    active N M d r c l.val k = true ↔
      c < turnCount N (Nat.clog 2 k) ∧ l = turnLane hm a he N d c := by
  constructor
  · obtain ⟨⟨g,⟨b,v,j⟩|⟨t,j⟩⟩,rfl⟩ := (enumerate M d).surjective l
    · intro hh
      obtain ⟨_,hg,hv,hb,hc,hj⟩ := (active_turn (N:=N) (M:=M) (d:=d) (r:=r) (c:=c) (k:=k) g b v j).mp hh
      rw [← hg] at hv hb hc hj

      obtain ⟨rfl,he'⟩ := turn_unique hv he (hb.symm.trans hr)
      exact ⟨hc,congrArg (enumerate M d) (Prod.ext (Fin.ext hg.symm)
        (congrArg Sum.inl (Prod.ext rfl (Prod.ext (Fin.ext he') (Fin.ext hj)))))⟩
    · intro hh
      obtain ⟨_,hg,_,h,_,_⟩ := (active_cut (N:=N) (M:=M) (d:=d) (r:=r) (c:=c) (k:=k) g t j).mp hh
      have := turn_lt he hr
      omega
  rintro ⟨hc,rfl⟩
  exact (active_turn _ _ _ _).mpr ⟨hk,rfl,he,hr,hc,rfl⟩

theorem cut_choice (hk : 0 < k) (hm : k ≤ M)
    (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d)
    (hr : r = 2*Nat.clog 2 k+i) (l : Fin (lanes M d)) :
    active N M d r c l.val k = true ↔ c < cutCount N ∧ l = cutLane hm hi N c := by
  constructor
  · obtain ⟨⟨g,⟨b,v,j⟩|⟨t,j⟩⟩,rfl⟩ := (enumerate M d).surjective l
    · intro hh
      obtain ⟨_,hg,hv,hb,_,_⟩ := (active_turn (N:=N) (M:=M) (d:=d) (r:=r) (c:=c) (k:=k) g b v j).mp hh
      rw [← hg] at hv hb
      have := turn_lt hv hb
      omega
    · intro hh
      obtain ⟨_,hg,_,h,hc,hj⟩ := (active_cut (N:=N) (M:=M) (d:=d) (r:=r) (c:=c) (k:=k) g t j).mp hh
      have he : t.val = i := by omega
      exact ⟨hc,congrArg (enumerate M d) (Prod.ext (Fin.ext hg.symm)
        (congrArg Sum.inr (Prod.ext (Fin.ext he) hj)))⟩
  rintro ⟨hc,rfl⟩
  exact (active_cut _ _ _).mpr ⟨hk,rfl,hi,hr,hc,rfl⟩

theorem inactive (hr : QuerySegmentsRows.rounds k d ≤ r) (N c : ℕ)
    (l : Fin (lanes M d)) : active N M d r c l.val k = false := by
  unfold QuerySegmentsRows.rounds at hr
  apply Bool.eq_false_iff.mpr
  obtain ⟨⟨g,⟨b,v,j⟩|⟨t,j⟩⟩,rfl⟩ := (enumerate M d).surjective l
  · intro hh
    obtain ⟨_,hg,hv,hb,_,_⟩ := (active_turn (N:=N) (M:=M) (d:=d) (r:=r) (c:=c) (k:=k) g b v j).mp hh
    rw [← hg] at hv hb
    have := turn_lt hv hb
    omega
  intro hh
  obtain ⟨_,hg,hi,hb,_,_⟩ := (active_cut (N:=N) (M:=M) (d:=d) (r:=r) (c:=c) (k:=k) g t j).mp hh
  rw [← hg] at hi hb
  omega

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Band Scan
section

/-! A selected pulse occurs at one lane in a public cycle. The state at
a flattened address is the evaluation of exactly the preceding pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel DuhamelTangent
open InteractionLayerLedger.Comb (Band enumerate)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M k d n m q h : ℕ} {X : Type}

def indexBefore (a : ℕ → Fin n) (c l : ℕ) :=
  c + if (a c).val < l then 1 else 0

def progress (a : ℕ → Fin n) (j : ℕ) :=
  indexBefore a (j/n) (j%n)

theorem at_start (a : ℕ → Fin n) (c : ℕ) : progress a (c*n) = c := by
  have hn := (a c).isLt
  rw [progress,Nat.mul_div_cancel _ (by omega : 0 < n)]
  simp [indexBefore]

theorem before_succ (a : ℕ → Fin n) (c : ℕ) (l : Fin n) :
    progress a (c*n+l.val) = indexBefore a c l.val ∧
    progress a (c*n+l.val+1) = indexBefore a c (l.val+1) := by
  have h (j : ℕ) (hj : j < n) : progress a (c*n+j) = indexBefore a c j := by
    rw [progress,add_comm (c*n),Nat.add_mul_div_right _ _ (by omega : 0 < n),
      Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

  refine ⟨h _ l.isLt,?_⟩
  rw [Nat.add_assoc]
  by_cases he : l.val+1 < n
  · exact h _ he
  have hu : l.val+1 = n := by omega
  rw [hu,← Nat.succ_mul,at_start,indexBefore,if_pos (a c).isLt]

theorem stepped (a : ℕ → Fin n) (c : ℕ) (l : Fin n) :
    (l = a c → progress a (c*n+l.val) = c ∧ progress a (c*n+l.val+1) = c+1) ∧
    (l ≠ a c → progress a (c*n+l.val+1) = progress a (c*n+l.val)) := by
  rw [(before_succ a c l).1,(before_succ a c l).2]
  unfold indexBefore
  constructor
  · intro h
    subst l
    simp
  intro h
  have hn : l.val ≠ (a c).val := fun e => h (Fin.ext e)
  split_ifs <;> omega

def packet (n : ℕ) (i : ℕ → Fin q) (t : ℕ → W m) : RegisterWord q m :=
  (List.range n).map fun c => (i c,t c)

theorem packet_length (n : ℕ) (i : ℕ → Fin q) (t : ℕ → W m) :
    (packet n i t).length = n := by simp [packet]

theorem packet_get (n : ℕ) (i : ℕ → Fin q) (t : ℕ → W m)
    (c : ℕ) (hc : c < (packet n i t).length) :
    (packet n i t)[c] = (i c,t c) := by simp [packet]

theorem packet_aligned {w : Pulse.Word (Fin q)} {i : ℕ → Fin q} {a τ : ℕ → ℝ}
    (hw : w.length = n) (ha : ∀ c < n, w[c]? = some (i c,a c))
    (hf : ∀ c, Clock.Fit m (a c) (τ c)) :
    ∃ t : ℕ → W m, (∀ c, val (t c) = τ c) ∧ Clock.Aligned w (packet n i t) := by
  choose t ht using fun c => (hf c).1
  refine ⟨t,ht,List.forall₂_of_length_eq_of_get (hw.trans (packet_length _ _ _).symm) ?_⟩
  intro c h₁ h₂
  have hc := ha c (h₁.trans_eq hw)
  rw [List.getElem?_eq_getElem h₁,Option.some.injEq] at hc
  rw [List.get_eq_getElem,List.get_eq_getElem,packet_get,hc]
  exact ⟨rfl,(ht c).symm ▸ hf c⟩

variable {s : Stage k d}
  (hi : ∀ i, Preserves (s.T h) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))

def walk (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h))
    (n c : ℕ) (x : X) :=
  embed (source k) (s.T h)
    (evolve (pulses s.H hi ha) (decode ((packet n i t).take c)) 1 (u x))

theorem walk_first (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h)) (n : ℕ) :
    walk hi ha i t u n 0 = (fun x => embed (source k) (s.T h) (u x)) := by
  funext x
  simp [walk,decode,evolve]

theorem walk_last (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h))
    (n c : ℕ) (hc : n ≤ c) :
    walk hi ha i t u n c = (fun x => embed (source k) (s.T h)
      (evolve (pulses s.H hi ha) (decode (packet n i t)) 1 (u x))) := by
  funext x
  rw [walk,List.take_of_length_le ((packet_length _ _ _).trans_le hc)]

theorem walk_tick (i : ℕ → Fin s.q) (t : ℕ → W m) (u : X → Sector (s.T h))
    (n c : ℕ) (hc : c < n) (hb : |val (t c)| ≤ 1) :
    Action h m s (i c) (val (t c)) (walk hi ha i t u n c) (walk hi ha i t u n (c+1)) := by
  have hj := hc.trans_eq (packet_length n i t).symm
  refine ⟨hi,ha,t c,rfl,hb,
    fun x => evolve (pulses s.H hi ha) (decode ((packet n i t).take c)) 1 (u x),rfl,?_⟩
  funext x
  rw [walk,List.take_succ_eq_append_getElem hj,packet_get]
  simp only [decode,List.map_append,List.map_cons,List.map_nil,evolve_append,evolve,mul_one,
    Module.End.mul_apply,Module.End.one_apply]

end FourierSchur.RegisterBus

end
end

-- Register Bus Accuracy
section

/-! Every finite program certificate controls its own compiled pulse list.
The register relation permits the constructive nearest rounding of the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Program
open QueryPulse GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set QuerySegments
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*} [CStarAlgebra R]
  {ρ : R →ₐ[ℂ] (U →L[ℂ] U)} {e : E →ₗᵢ[ℂ] U} {q L p m d : ℕ} {A C : ℝ}
  {Z : Fin q → R} {Y : Fin q → End E} {W : R} {xs : List (Segment q)}

theorem speed (hr : Realizes ρ e Z Y) (s : Segment q) (t : ℝ) (v : E) :
    ρ (signal Z s t) (e v) = e (s.gain • velocity Y s.g s.amp s.freq t v) := by
  rw [signal,← Complex.coe_smul s.gain,← Complex.coe_smul s.gain,map_smul,
    smul_apply,map_smul,velocity]
  congr 1
  simp only [← Complex.coe_smul (s.amp _ * _),map_sum,sum_apply,
    LinearMap.sum_apply,map_smul,smul_apply,LinearMap.smul_apply,hr _ _]

variable [CompleteSpace E] [CompleteSpace U]

theorem Run.analog (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes ρ e Z Y) (hu : Run Z (allowance L p m A C) xs W) :
    (compile L p xs).length ≤ xs.length * L^expn p ∧
    (∀ a ∈ compile L p xs, |a.2| ≤ 1) ∧
    ∀ v : E, ‖v‖ = 1 → ‖e (evolve F (compile L p xs) 1 v) - ρ W (e v)‖ ≤
      (xs.length:ℝ) * Real.exp (-A*L) := by
  induction hu with
  | empty => simp [compile,evolve]
  | one s V hk h0 hV hd =>
    obtain ⟨g,α,ν,a⟩ := s
    obtain ⟨hg,ha,hν,hs⟩ := hk
    change |a| ≤ ((L:ℝ)^small p m A C)⁻¹ at hs
    change ∀ i, Valid (g i) at hg
    change ∀ i, |α i| ≤ 1 at ha
    change 0 ≤ ν at hν
    obtain ⟨hl,hw⟩ := word_bounds hL hq g hg α ha hν hs
    simp only [compile,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_singleton,one_mul]
    refine ⟨hl,hw,fun v hv => ?_⟩

    let y := fun t => pin e (ρ (V t) (e v))
    let B := fun t => (a:ℂ) • velocity Y g α ν t
    have hi' : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ρ (signal Z ⟨g,α,ν,a⟩ t) (e v) = e (B t v) := by
      intro t _ u
      simpa only [B,LinearMap.smul_apply,Complex.coe_smul] using speed hr ⟨g,α,ν,a⟩ t u
    obtain ⟨hy₀,he,hy⟩ := restricted_orbit ρ e hρ hn h0 hV hd hi' v
    have cy : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
    have hy' : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (a • velocity Y g α ν t (y t)) t := by
      intro t ht
      simpa only [B,LinearMap.smul_apply,Complex.coe_smul] using hy t ⟨ht.1,ht.2.le⟩
    have he' := (QueryPulse.piece F hL hq g hg α ha hν hs y cy hy'
      (by rw [show y 0 = _ from hy₀,hv]) h).2.2
    change y 0 = v at hy₀
    rw [hy₀] at he'
    rw [← he 1 ⟨zero_le_one,le_rfl⟩,← map_sub,e.norm_map,Nat.cast_one,one_mul]
    exact he'

  | @join u w X V hx _ ih ik =>
    obtain ⟨lu,au,eu⟩ := ih
    obtain ⟨lw,aw,ew⟩ := ik
    have ha : compile L p (w ++ u) = compile L p w ++ compile L p u := List.flatMap_append
    rw [ha,List.length_append,List.length_append,add_mul]
    refine ⟨Nat.add_le_add lw lu,?_,?_⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (aw a) (au a)
    · intro v hv
      rw [evolve_append,Module.End.mul_apply,map_mul,mul_apply_eq_comp,
        Nat.cast_add,add_mul,add_comm ((w.length:ℝ)*_)]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ X (e (evolve F (compile L p w) 1 v))) _).trans
        (add_le_add (eu _ ((evolve_norm ..).trans hv)) ?_)
      rw [← map_sub,hn _ hx.uses.unit]
      exact ew v hv

theorem Run.digital (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes ρ e Z Y) (hu : Run Z (allowance L p m (A+1) C) xs W)
    (hd : xs.length ≤ L^d) (ht : 2 * Nat.factorial (d+1) ≤ L)
    {z : RegisterWord q (angleBits L (d+expn p) m (A+1) C)}
    (hz : Clock.Aligned (compile L p xs) z) :
    z.length ≤ L^(d+expn p) ∧ (∀ a ∈ decode z, |a.2| ≤ 1) ∧
    ∀ v : E, ‖e (evolve F (decode z) 1 v) - ρ W (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord (decode z)) 1 v) - ρ (star W) (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ := by
  obtain ⟨hl,ha,he⟩ := hu.analog hρ hn F hL hq h hr
  have hw : (compile L p xs).length ≤ L^(d+expn p) := by
    rw [pow_add]
    exact hl.trans (Nat.mul_le_mul_right _ hd)
  refine ⟨hz.length ▸ hw,hz.bounded,?_⟩
  apply forward_inverse ρ e hn F hu.uses.unit (decode z)
  intro v hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ (e (evolve F (compile L p xs) 1 v)) _).trans ?_
  rw [← map_sub,e.norm_map]
  exact (add_le_add (Clock.common_grid (f:=1) (by norm_num) F h ha _ hw (A+1) hz v hv)
    (he v hv)).trans (segment_tolerance hL hd ht A)

end FourierSchur.RegisterBus.Program

end
end

-- Retained Registers Signed
section

/-! Error of an actual signed printed word for all retained labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments QueryCoefficients Pulse Duhamel DuhamelTangent Set
open RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n : ℕ} {Y : Fin q → End E} {A C : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ} {xs : List (Segment q)}

theorem signed (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs W)
    (hd : xs.length ≤ L^n) (ht : 2 * Nat.factorial (n+1) ≤ L)
    {z : RegisterWord q (angleBits L (n + expn p) m (A+1) C)}
    (hz : Clock.Aligned (Program.compile L p xs) z) :
    z.length ≤ L^(n + expn p) ∧ (∀ a ∈ decode z, |a.2| ≤ 1) ∧
    ∀ j v, ‖e (evolve F (decode z) (f j) v) - W j (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord (decode z)) (f j) v) - star (W j) (e v)‖ ≤
        Real.exp (-A*L) * ‖v‖ := by
  obtain ⟨hw,hl,ha,he⟩ := precise F hL hq h hr hf hu
  let w := Program.compile L p xs
  have hw' : w.length ≤ L^(n + expn p) := by
    rw [pow_add]
    exact hl.trans (Nat.mul_le_mul_right _ hd)
  refine ⟨hz.length.symm.trans_le hw',hz.bounded,?_⟩
  intro j v
  have est : ∀ x : E, ‖x‖ = 1 →
      ‖e (evolve F (DuhamelTangent.scaled (f j) (decode z)) 1 x) - W j (e x)‖ ≤ Real.exp (-A*L) := by
    intro x hx
    rw [evolve_scaled,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (e (evolve F w (f j) x)) _).trans ?_
    rw [← map_sub,e.norm_map]
    exact (add_le_add (Clock.common_grid (hf j) F h ha _ hw' (A+1) hz x hx)
      (he j x hx)).trans (segment_tolerance hL hd ht A)
  have hb := forward_inverse (AlgHom.id ℂ (U →L[ℂ] U)) e
    (fun _ hu x => ContinuousLinearMap.norm_map_of_mem_unitary hu x)
    F (eval_unit hu.uses.unit j) (DuhamelTangent.scaled (f j) (decode z)) est v
  simpa only [backwards,evolve_scaled,one_mul,AlgHom.id_apply] using hb

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Binary
section

/-! Exact bookkeeping for a complete pulse before expanding it on the
physical bit planes. No rounded product is charged at this step. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model ElementaryFixed RegisterBus QueryPulse DuhamelTangent
variable {J : Type} {a m q : ℕ} {τ : J → Bits a}

def raw (τ : J → Bits a) (j : J) : ℤ :=
  ∑ i, if τ j i then (2:ℤ)^(a-i.val) else 0

theorem raw_eq (τ : J → Bits a) (j : J) : (raw τ j:ℝ) / 2^a = clock τ j := by
  unfold raw clock frac
  rw [Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases he : τ j i
  · simp
  · simp only [if_true,Int.cast_pow,Int.cast_ofNat,placeValue]
    have hp : (2:ℝ)^a = (2:ℝ)^i.val * 2^(a-i.val) := by
      rw [← pow_add,Nat.add_sub_of_le i.isLt.le]
    rw [hp]
    field_simp

def wholeWord (τ : J → Bits a) (j : J) (z : W m) : W (m+a) :=
  BitVec.ofInt _ (z.toInt * raw τ j)

theorem whole_value (j : J) (hj : |clock τ j| ≤ 1) (z : W m) (hz : |val z| ≤ 1) :
    val (wholeWord τ j z) = clock τ j * val z ∧ |val (wholeWord τ j z)| ≤ 1 := by
  have he : ((z.toInt * raw τ j:ℤ):ℝ)/2^(m+a) = clock τ j * val z := by
    rw [pow_add,Int.cast_mul,← raw_eq,val]
    field_simp
  have hb : |clock τ j * val z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hj).trans hz
  rw [wholeWord,val_int,he]
  · exact ⟨rfl,hb⟩
  rw [he]
  exact hb.trans (by linarith [one_le_pow₀ (n:=m+a) (by norm_num : 1 ≤ (2:ℝ))])

theorem scaled_packet (i : ℕ → Fin q) (t : ℕ → W m) (n : ℕ) (j : J)
    (hj : |clock τ j| ≤ 1) (ht : ∀ c, |val (t c)| ≤ 1) :
    decode (packet n i (fun c => wholeWord τ j (t c))) =
      scaled (clock τ j) (decode (packet n i t)) := by
  simp only [packet,decode,scaled,List.map_map,Function.comp_def]
  refine List.map_congr_left (fun c _ => ?_)
  rw [(whole_value j hj (t c) (ht c)).1,mul_comm]

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Compiled
section

/-! Recovering the regularized transport with the actual printed durations. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Program
open QueryPulse Duhamel Connection ConnectionCommute Pulse QuerySegments

def finiteTape (q L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p (finitePlan q (meshSize L p m r A C) (horizon L A K) b)
def splitTape (L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p (splitPlan (meshSize L p m r A C) (horizon L A K) b)

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {q L p m n r : ℕ} {A C K b : ℝ} {W X Y B P Q : U →L[ℂ] U}
  {e : E →ₗᵢ[ℂ] U}

def Guarantee (e : E →ₗᵢ[ℂ] U) {G : Fin q → End E} (F : Flow G) (L p m r : ℕ)
    (A C : ℝ) (W : U →L[ℂ] U) (w : Pulse.Word (Fin q)) : Prop :=
  ∀ z : RegisterWord q (segmentBits L p m r A C), Clock.Aligned w z →
    z.length ≤ L^lengthExponent p m r A C ∧
    (∀ a ∈ decode z, |a.2| ≤ 1) ∧
    ∀ v : E, ‖e (evolve F (decode z) 1 v) - W (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖

theorem guarantee {G : Fin q → End E} (F : Flow G) {j : ℕ} (hj : j ≤ 4)
    (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    {V : U →L[ℂ] U} {Z : Fin q → (U →L[ℂ] U)} {xs : List (Segment q)}
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G)
    (hx : xs.length = j * meshSize L p m r A C)
    (hv : Run Z (allowance L p m (A+1) C) xs V)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) :
    Guarantee e F L p m r A C W (Program.compile L p xs) := by
  have hc := hx.trans_le (count p m r A C hl.long hj)
  intro z hz
  obtain ⟨hh,ha,hy⟩ := hv.digital continuous_id
    (fun _ ht x => ContinuousLinearMap.norm_map_of_mem_unitary ht x) F hl.long hq hg hr
    hc hl.tolerance hz
  exact ⟨hh,ha,fun v => residual he v (hy v).1⟩

theorem finite_accurate {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, Z i.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    Guarantee e F L p m r A C W (finiteTape q L p m r A C K b) := by
  obtain ⟨V,hv,he⟩ := Program.finite (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hX hY hw
  exact guarantee F (j:=3) (by decide) hl hq hg hr (finite_length _ _ _ _) hv (he.trans (tail_error ht A))

theorem split_accurate {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hb : |b| ≤ (L:ℝ)^r)
    (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    Guarantee e F L p m r A C W (splitTape L p m r A C K b) := by
  obtain ⟨V,hv,he⟩ := Program.split_plan (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hZ hw
  exact guarantee F (j:=4) (by decide) hl (by simpa using hq) hg hr (split_length _ _ _) hv (he.trans (tail_error ht A))

end FourierSchur.RegisterBus.Program

end
end

-- Register Bus Sector
section

/-! # Preserving the selected pulse list under both sector lifts -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.QuerySegmentsFlow
open QueryFlow QuerySegments MixedConnection WordCasimir TransportBlocks TransportLevel
open TransportAdjoint ConnectionCommute Connection TransportRectangles

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {S : Type} [Fintype S] [DecidableEq S] {k d q w L p r : ℕ}
  {C D A K h : ℝ} (e : Fin k ≃ S)
  {W X Y B P Q : HilbertConnection.Op (Space S (Fin d))}

def PrintedBuilt (T : Submodule ℂ (V k d)) (H : Fin q → Module.End ℂ (V k d))
    (L p r : ℕ) (A C : ℝ) (W : HilbertConnection.Op (Space S (Fin d))) (tape : Pulse.Word (Fin q)) : Prop :=
  ∃ (hi : ∀ i, Preserves T (H i)) (ha : ∀ i, Adj (H i) (H i)),
    RegisterBus.Program.Guarantee (E := Sector T) (U := Space S (Fin d)) (embed e T)
      (pulses H hi ha) L p 9 r A (5*C+1) W tape

theorem printed_raw_finite {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Z i.succ)
    (hy : Y = (-D*h) • Z 0)
    (hw : Phi X Y W) :
    RegisterBus.Program.Guarantee (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r A (5*C+1) W
      (RegisterBus.Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let _ := QueryFlow.complete T
  have hc := RegisterBus.Program.finite_accurate (L := L) (A := A) (C := 5*C+1) (K := 1+12*C) (p := p)
    (m := 9) (q := q) (r := r) (W := W) (X := X) (Y := Y) (E := Sector T) (U := Space S (Fin d)) (G := G)
    (e := τ) (Z := Z) (b := -D*h)
    F hd.params hq hg hr hd.scale ht hx hy hw
  exact hc

theorem printed_finite_sector {T : Submodule ℂ (V k d)}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : PrintedBuilt e T H L p r A C W
      (RegisterBus.Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  refine ⟨hi,ha,?_⟩
  exact printed_raw_finite (T := T) (embed e T) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun i => Complex.I • global e (H i)) hd hq hg (realizes_global e H hi) ht hx hy hw

theorem printed_raw_split {T : Submodule ℂ (V k d)}
    (τ : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E := Sector T) G L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E := Sector T) (U := Space S (Fin d)) (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) τ Z G)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • Z i)
    (hw : Split B P Q W) :
    RegisterBus.Program.Guarantee (E := Sector T) (U := Space S (Fin d)) (G := G) τ F L p 9 r A (5*C+1) W
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let _ := QueryFlow.complete T
  have hc := RegisterBus.Program.split_accurate (L := L) (A := A) (C := 5*C+1) (K := 1+12*C) (p := p)
    (m := 9) (r := r) (W := W) (B := B) (P := P) (Q := Q) (E := Sector T) (U := Space S (Fin d))
    (G := G) (e := τ)
    (Z := Z) (b := -D*h)
    F hd.params hq hg hr hd.scale ht hz hw
  exact hc

theorem printed_alphabet_sector {T : Submodule ℂ (V k d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hi : ∀ j, Preserves T (H j)) (ha : ∀ j, Adj (H j) (H j))
    (hg : DuhamelComparison.Uniform (E := Sector T) (QueryFlow.Y H hi) L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : PrintedBuilt e T H L p r A C W
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  refine ⟨hi,ha,?_⟩
  exact printed_raw_split (T := T) (embed e T) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun i => Complex.I • global e (H i)) hd hq hg (realizes_global e H hi) ht hz hw

theorem printed_rotation {s : Finset (Fin k)} {b : Fin k → Bool}
    {H : Fin (q+1) → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed s b (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, Complex.I • global e (H i.succ))
    (hy : Y = (-D*h) • (Complex.I • global e (H 0)))
    (hw : Phi X Y W) : PrintedBuilt e (pairSpace s d w) H L p r A C W
      (RegisterBus.Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let T := pairSpace s d w
  have hi : ∀ j, Preserves T (H j) := fun j => fixed_invariant (hf j)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_rotations (L := L) (C := C) (D := D) (s := s) (w := w) (b := b) H hi hd.params.long hd.positive hd.letters hd.width hd.bound
    (fun j => fixed_generator (hf j))
  exact printed_finite_sector (T := T) (H := H) e hd hq hi ha hg ht hx hy hw

theorem printed_alphabet {ι J : Type} [Fintype ι] [Fintype J]
    {T : ι → Finset (Fin k)} {o : ι → Bool} {U : J → Finset ι} {I : J → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V k d)}
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U I) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (I j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U I (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • (Complex.I • global e (H i)))
    (hw : Split B P Q W) : PrintedBuilt e (familySpace T d w) H L p r A C W
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  have hi := alphabet_invariant (D := D) (b := o) (w := w) H hst (fun j => (hf j).2)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_alphabet (L := L) (C := C) (D := D) (w := w) (b := o) H hst hpart hsize hne hd.params.long hd.positive hd.letters hd.width
    hd.bound hd.capacity (fun j => (hf j).2)
  exact printed_alphabet_sector (T := familySpace T d w) (H := H) e hd hq hi ha hg ht hz hw

end FourierSchur.QuerySegmentsFlow

end
end

-- Retained Registers Tape
section

/-! Signed words for the tensor product of all query labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments Pulse Duhamel RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n r : ℕ} {A C K : ℝ} {W V : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ}
section
variable {Y : Fin q → End E} {Z : Fin q → (U →L[ℂ] U)} {xs : List (Segment q)}

def Tape (f : J → ℝ) (e : E →ₗᵢ[ℂ] U) {Y : Fin q → End E}
    (F : Flow Y) (L p m r : ℕ) (A C : ℝ) (W : J → (U →L[ℂ] U))
    (w : Pulse.Word (Fin q)) : Prop :=
  ∀ z : RegisterWord q (segmentBits L p m r A C), Clock.Aligned w z →
  z.length ≤ L^lengthExponent p m r A C ∧ (∀ a ∈ decode z, |a.2| ≤ 1) ∧
  ∀ j v, ‖e (evolve F (decode z) (f j) v) - W j (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ ∧
    ‖e (evolve F (reverseWord (decode z)) (f j) v) - star (W j) (e v)‖ ≤
      2 * Real.exp (-A*L) * ‖v‖

theorem tape (F : Flow Y) (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs V)
    (hn : n ≤ 4) (hd : xs.length = n * meshSize L p m r A C)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) :
    Tape f e F L p m r A C W (Program.compile L p xs) := by
  have hb := hd.le.trans (count p m r A C hl.long hn)
  intro z hz
  obtain ⟨hw,ha,hy⟩ := signed F hl.long hq h hr hf hu hb hl.tolerance hz
  refine ⟨hw,ha,fun j v => ?_⟩
  have h₁ : ‖V j-W j‖ ≤ Real.exp (-(A+1)*L) := (norm_le_pi_norm (V-W) j).trans he
  have h₂ : ‖star (V j) - star (W j)‖ ≤ Real.exp (-(A+1)*L) := by
    rw [← star_sub,norm_star]
    exact h₁
  exact ⟨residual h₁ v (hy j v).1,residual h₂ v (hy j v).2⟩

end
open Connection ConnectionCommute
variable {X Y B P Q : J → (U →L[ℂ] U)} {b : ℝ}

theorem finite_tape {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, batch f Z i.succ) (hY : Y = b • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Tape f e F L p m r A C W (Program.finiteTape q L p m r A C K b) := by
  obtain ⟨V,hv,he⟩ := Program.finite (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hX hY (joint_phi hw)
  exact tape F hl hq hg hr hf hv (by decide) (Program.finite_length ..)
    (he.trans (tail_error ht A))

theorem split_tape {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Tape f e F L p m r A C W (Program.splitTape L p m r A C K b) := by
  obtain ⟨V,hv,he⟩ := Program.split_plan (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hZ (joint_split hw)
  exact tape F hl (by simpa using hq) hg hr hf hv (by decide)
    (Program.split_length ..) (he.trans (tail_error ht A))

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Dispatch
section

/-! A row is expanded into all of its public cycles and lanes. Inside
each cycle the single selected entry executes the next emitted pulse,
while every other lane, and every padding cycle, acts identically. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLedger (cycles err)
open QuerySegmentsFlow (PrintedBuilt)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℝ}
  {x y : X → Full k d} {b : ℝ}

def Row (N M D w r : ℕ) (u : ℕ → ℕ → ℝ) (x y : X → Full k d) :=
  (∀ i, ‖y i‖ = ‖x i‖) ∧ ∃ f : ℕ → X → Full k d, f 0 = x ∧
    (∀ c < cycles N Timing.power (1+4), ∀ l : Fin (lanes M d),
      Fired D w (prec N) ((enumerate M d).symm l) (active N M d r c l.val k)
        (u c l.val) (f (c*lanes M d+l.val)) (f (c*lanes M d+l.val+1))) ∧
    ∀ i, ‖f (cycles N Timing.power (1+4)*lanes M d) i-y i‖ ≤ err N (1+4) * ‖x i‖

theorem dispatch (s : Stage k d) (i : ℕ → Fin s.q) (a : ℕ → ℝ)
    (τ : ℕ → Fin (lanes M d)) (v : Pulse.Word (Fin s.q)) (W : O k d)
    (hv : v.length = n) (ha : ∀ c < n, v[c]? = some (i c,a c))
    (hf : ∀ c, Clock.Fit (prec N) (a c) (u c (τ c).val))
    (hb : PrintedBuilt (source k) (s.T w) s.H N 2 Timing.power (A+1) (1+1) W v)
    (hw : W ∈ unitary (O k d))
    (hx : ∀ j, ∃ y, embed (source k) (s.T w) y = x j)
    (he : ∀ c (l : Fin (lanes M d)), active N M d r c l.val k = true ↔ c < n ∧ l = τ c)
    (ht : ∀ c {z z' : X → Full k d}, Action w (prec N) s (i c) (u c (τ c).val) z z' →
      Fired D w (prec N) ((enumerate M d).symm (τ c)) true (u c (τ c).val) z z') :
    Row N M D w r u x (fun j => W (x j)) := by
  obtain ⟨t,htime,halign⟩ := packet_aligned hv ha hf
  obtain ⟨hi,hs,hg⟩ := hb
  obtain ⟨hlen,_,herr⟩ := hg _ halign
  have hn : n ≤ cycles N Timing.power (1+4) := by
    rw [← packet_length n i t]
    exact hlen
  choose y hy using hx
  let g := walk hi hs i t y n

  refine ⟨fun j => ContinuousLinearMap.norm_map_of_mem_unitary hw _,
    fun j => g (progress τ j),?_,?_,?_⟩
  · dsimp only
    have h₀ := at_start τ 0
    rw [zero_mul] at h₀
    rw [h₀]
    exact (walk_first hi hs i t y n).trans (funext hy)
  · intro c _ l
    dsimp only
    obtain ⟨hp,hq⟩ := stepped τ c l
    by_cases h : l = τ c
    · subst l
      rw [(hp rfl).1,(hp rfl).2]
      by_cases hc : c < n
      · rw [(he _ _).mpr ⟨hc,rfl⟩]
        apply ht c
        have hm : |val (t c)| ≤ 1 := (htime c).symm ▸ (hf c).2.1
        rw [← htime]
        exact walk_tick hi hs i t y _ _ hc hm
      · rw [Fired,if_neg (fun h => hc ((he _ _).mp h).1)]
        exact (walk_last hi hs i t y n c (by omega)).trans
          (walk_last hi hs i t y n (c+1) (by omega)).symm
    · rw [Fired,if_neg (fun he' => h ((he _ _).mp he').2),hq h]
  · intro j
    dsimp only
    rw [at_start]
    unfold g
    rw [walk_last hi hs i t y n _ hn,← hy j,LinearIsometry.norm_map]
    exact herr (y j)

end FourierSchur.RegisterBus.Schedule

end
end

-- Register Bus Generator
section

/-! Both routed generator families carry a certificate for the exact
tape selected by the digital address. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open QueryFlow WordCasimir TransportLevel
open QuerySegmentsRotation (source rescale)
open QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites

variable {k d w L p r : ℕ} {C D A h : ℝ}

theorem printedArm (hk : 0 < k) (hd' : 0 < d) (hD : 0 < D)
    {n : ℕ} (b : Bool) {U V : Fin n → Finset (Sites k)}
    (hl : n ≤ 2^Nat.clog 2 k) (hu : ∀ i, Disjoint (U i) (V i))
    (he : ∀ i, U i ∪ V i ⊆ zone k b)
    (hp : Pairwise fun i j => Disjoint (U i ∪ V i) (U j ∪ V j)) :
    ∃ H : Fin (Nat.clog 2 k+1) → Module.End ℂ (WordCasimir.V (2*k) d),
      H = axisFor (source k) Prod.fst (D:ℂ)⁻¹ d hl U V ∧
      let s := (zone k b).map (source k).symm.toEmbedding
      (∀ j, TransportLevel.Fixed s (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {C A : ℝ} {W : HilbertConnection.Op (Space (Sites k) (Fin d))},
        Data (2*k) d w L p r C D A h → ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p →
        ConnectionCommute.Phi (∑ i, pole Prod.fst (QueryCapacity.before ∅ U V i) (U i) univ h)
          (∑ i, pole Prod.fst (U i) (V i) univ h) W →
        PrintedBuilt (source k) (TransportLevel.pairSpace s d w) H L p r A C W
          (RegisterBus.Program.finiteTape (Nat.clog 2 k) L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  have hzone : ∀ i ∈ zone k b, ∀ j ∈ zone k b, i.1 = j.1 := by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨H,hEq,hH,hX,hY,hR⟩ := Comb.global_routed (source k) (b := Prod.fst)
    hD hzone d 1 hl hu he hp
  refine ⟨H,hEq,hH,hR,?_⟩
  intro h w L p r C A W hd hq hw
  refine printed_rotation (source k) hd hq hH ?_ (rescale _ _ _ hX h) (rescale _ _ _ hY h) hw
  have hc : (Fintype.card (Sites k):ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr (source k),Fintype.card_fin]; exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
  obtain ⟨hp',hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  have hv : (Fintype.card (Fin n):ℝ) ≤ volume (Sites k) (Fin d) := by
    unfold volume
    rw [← Fintype.card_congr (source k),Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast (hl.trans (QuerySegmentsRotation.power hk)).trans (Nat.le_mul_of_pos_left _ hd')
  have hn := QuerySegmentsTail.nonnegative (Sites k) (Fin d)
  have h1 := pole_bound Prod.fst (QueryCapacity.before ∅ U V) U (univ : Finset (Fin d)) hd.parameter hv
  have h2 := pole_bound Prod.fst U V (univ : Finset (Fin d)) hd.parameter hv
  have h3 := pow_le_pow_left₀ hn hp' 3
  have h4 := pow_le_pow_right₀ hp1 (by decide : (3:ℕ) ≤ 6)
  exact le_trans (by linarith [one_le_pow₀ (n := 3) hp1]) hp2

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.QuerySegmentsTemplate
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut

open QuerySegmentsFlow QuerySegments TransportBlocks
open QueryCutTemplate (Matches)

variable {S : Type} [Fintype S] [DecidableEq S] {k d w L p r : ℕ} {C D A : ℝ} {o : S → Bool} {h : ℝ}
    {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}

variable {xs : List (Rect S (Fin d) × Finset (Fin d))}

variable (e : Fin k ≃ S) {ys : List (Wire S (Fin d))}

theorem printedAlphabet (hd : Data k d w L p r C D A h) (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hm : List.Forall₂ (Matches o h) xs ys) (hy : QueryCut.Batch o h E I sizes ys) :
    PrintedBuilt e (sector e xs w) (bank e o xs D) L p r A C (ys.map Prod.snd).prod
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  have hx := regular hm hy
  have hT := QuerySegmentsParents.unique (lhs xs) (rhs xs) e hx.pulse.1 hx.aligned
  have ha (i : Fin xs.length) : (lhs xs i).Nonempty := (hx.sides i).1
  have hb (i : Fin xs.length) : (rhs xs i).Nonempty := (hx.sides i).2
  have hi (i : Fin xs.length) : (interval xs i).Nonempty := (hx.live i).2
  have hc : (Fintype.card S:ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr e,Fintype.card_fin]; exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
  obtain ⟨hp,hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  obtain ⟨X,hX,hv⟩ := signal hm hy.base
  have ht : Connection.twistCost X.b X.p X.q ≤ Real.exp ((1+12*C)*L) :=
    (split_bound hp1 (fun t => by
      change ‖X.wave t‖ ≤ _
      rw [hv]
      exact field_estimate hx hd.parameter hp t)).trans hp2
  have hp' := partition _ _ (interval xs) ha hb hx.pulse.2
  have hne := live (lhs xs) (rhs xs) e (interval xs) ha hi
  have hf (j : Fin 3) := level_fixed (lhs xs) (rhs xs) e o hT hx.pulse.1 ha D
    (interval xs) (child xs) (sample j)
  refine QuerySegmentsFlow.printed_alphabet (H := bank e o xs D) (B := X.b) (P := X.p) (Q := X.q) (o := tone (lhs xs) (rhs xs) o) e hd hq hT hp' (small (lhs xs) (rhs xs)) hne hf ht ?_ hX
  intro i
  change X.wave (sample i) = _
  rw [hv,map_current]
  exact level_action (lhs xs) (rhs xs) e o
    (fun j => (hx.solid j).1)
    (fun j => (hx.solid j).2)
    (lt_of_lt_of_le zero_lt_one hd.positive) (interval xs) (child xs) h (sample i)

end FourierSchur.QuerySegmentsTemplate

end
end

-- Retained Registers Dispatch
section

/-! Dispatch of a shared, rounded pulse word on every retained label. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution
open RegisterBus RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate)
open InteractionLayerLedger (cycles err)
open Model (Bits)
open DuhamelTangent (evolve_scaled)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℝ}
  {x y : X → Full k d} {J : Type} {r₀ : ℕ} {σ : J → Bits r₀}

def Row (N M D w r r₀ : ℕ) (f₀ : ℝ) (u : ℕ → ℕ → ℝ) (x y : X → Full k d) :=
  (∀ i, ‖y i‖ = ‖x i‖) ∧ ∃ f : ℕ → X → Full k d, f 0 = x ∧
    (∀ c < cycles N Timing.power (1+4), ∀ l : Fin (lanes M d),
      Fired D w (prec N+r₀) ((enumerate M d).symm l) (active N M d r c l.val k)
        (f₀ * u c l.val) (f (c*lanes M d+l.val)) (f (c*lanes M d+l.val+1))) ∧
    ∀ i, ‖f (cycles N Timing.power (1+4)*lanes M d) i-y i‖ ≤ err N (1+4) * ‖x i‖

theorem dispatch (s : Stage k d) (j : J) (hj : |clock σ j| ≤ 1) (i : ℕ → Fin s.q) (a : ℕ → ℝ)
    (τ : ℕ → Fin (lanes M d)) (v : Pulse.Word (Fin s.q)) (W : J → O k d)
    (hv : v.length = n) (ha : ∀ c < n, v[c]? = some (i c,a c))
    (hf : ∀ c, Clock.Fit (prec N) (a c) (u c (τ c).val))
    (hb : ∃ (hi : ∀ l, Preserves (s.T w) (s.H l))
        (hs : ∀ l, TransportAdjoint.Adj (s.H l) (s.H l)),
      Tape (E:=Sector (s.T w)) (U:=Full k d) (Y:=QueryFlow.Y s.H hi)
        (clock σ) (embed (source k) (s.T w)) (pulses s.H hi hs)
        N 2 9 Timing.power (A+1) (5*(1+1)+1) W v)
    (hw : W j ∈ unitary (O k d))
    (hx : ∀ j, ∃ y, embed (source k) (s.T w) y = x j)
    (he : ∀ c (l : Fin (lanes M d)), active N M d r c l.val k = true ↔ c < n ∧ l = τ c)
    (ht : ∀ c {z z' : X → Full k d}, Action w (prec N+r₀) s (i c) (clock σ j * u c (τ c).val) z z' →
      Fired D w (prec N+r₀) ((enumerate M d).symm (τ c)) true (clock σ j * u c (τ c).val) z z') :
    Row N M D w r r₀ (clock σ j) u x (fun l => W j (x l)) := by
  obtain ⟨t,htime,halign⟩ := packet_aligned hv ha hf
  obtain ⟨hi,hs,hg⟩ := hb
  obtain ⟨hlen,_,herr⟩ := hg _ halign
  have hn : n ≤ cycles N Timing.power (1+4) := by
    rw [← packet_length n i t]
    exact hlen
  choose y hy using hx
  let t' := fun c => wholeWord σ j (t c)
  have hb' (c) : |val (t c)| ≤ 1 := (htime c).symm ▸ (hf c).2.1
  let g := walk hi hs i t' y n

  refine ⟨fun j => ContinuousLinearMap.norm_map_of_mem_unitary hw _,
    fun j => g (progress τ j),?_,?_,?_⟩
  · dsimp only
    have h₀ := at_start τ 0
    rw [zero_mul] at h₀
    rw [h₀]
    exact (walk_first hi hs i t' y n).trans (funext hy)
  · intro c _ l
    dsimp only
    obtain ⟨hp,hq⟩ := stepped τ c l
    by_cases h : l = τ c
    · subst l
      rw [(hp rfl).1,(hp rfl).2]
      by_cases hc : c < n
      · rw [(he _ _).mpr ⟨hc,rfl⟩]
        apply ht c
        obtain ⟨he',hm'⟩ := whole_value j hj (t c) (hb' c)
        rw [← htime,← he']
        exact walk_tick hi hs i t' y _ _ hc hm'
      · rw [Fired,if_neg (fun h => hc ((he _ _).mp h).1)]
        exact (walk_last hi hs i t' y n c (by omega)).trans
          (walk_last hi hs i t' y n (c+1) (by omega)).symm
    · rw [Fired,if_neg (fun he' => h ((he _ _).mp he').2),hq h]
  · intro l
    dsimp only
    rw [at_start]
    unfold g
    rw [walk_last hi hs i t' y n _ hn,← hy l,LinearIsometry.norm_map]
    unfold t'
    rw [scaled_packet i t n j hj hb',evolve_scaled,one_mul]
    exact (herr j (y l)).1

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Retained Registers Pulses
section

/-! Specialize the product estimate before instantiating generators. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryFlow QuerySegments QuerySegmentsFlow MixedConnection WordCasimir
open ConnectionCommute Connection RegisterBus
attribute [local instance 2500] InnerProductSpace.toNormedSpace

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq S]
    {k d q w L p r : ℕ} {C D A h : ℝ}
    {f : J → ℝ} {X Y B P Q W : J → HilbertConnection.Op (Space S (Fin d))}

theorem finite_signed {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, batch f Z i.succ)
    (hy : Y = (-D*h) • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Tape (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r A (5*C+1) W (Program.finiteTape q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let _ := QueryFlow.complete T
  have hc := finite_tape (q:=q) (L:=L) (A:=A) (C:=5*C+1) (K:=1+12*C) (p:=p)
    (m:=9) (r:=r) (W:=W) (X:=X) (Y:=Y) (E:=Sector T) (U:=Space S (Fin d))
    (G:=G) (e:=e) (Z:=Z) (f:=f) (b:=-D*h)
    F hd.params hq hg hr hf hd.scale ht hx hy hw
  exact hc

theorem split_signed {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Tape (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r A (5*C+1) W (Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let _ := QueryFlow.complete T
  have hc := split_tape (L:=L) (A:=A) (C:=5*C+1) (K:=1+12*C) (p:=p)
    (m:=9) (r:=r) (W:=W) (B:=B) (P:=P) (Q:=Q) (E:=Sector T) (U:=Space S (Fin d))
    (G:=G) (e:=e) (Z:=Z) (f:=f) (b:=-D*h)
    F hd.params hq hg hr hf hd.scale ht hz hw
  exact hc

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Selected
section

/-! Translating the alignment choices into exact physical stage actions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations turnAt tree printedArm)
open QuerySegmentsFlow (Data)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open InteractionLayerNext.BandTree (Complete)
open Finset
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x : X → Full k d} {h : ℝ}

abbrev Ready (N k d D w : ℕ) (h : ℝ) := Data (2*k) d w N 2 Timing.power (1+1) D (A+1) h

theorem turn_row (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {fs : List (O k d)} {z : QueryCapacity.Row (Sites k)}
    (hz : z ∈ rotations k) (hl : z.n ≤ 2^Nat.clog 2 k) (ha : z.Valid (zone k z.b))

    {e : ℕ} (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm z.b).val*Nat.clog 2 k+e) (hy : Dyadic z e)
    (hf : QueryCapacity.Row.matches Prod.fst univ h z fs) :
    Row N M D w r (u r) x (fun j => fs.reverse.prod (x j)) ∧
    ∀ j, Both w (fs.reverse.prod (x j)) := by
  obtain ⟨h₁,h₂,h₃⟩ := ha
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨H,hEq,_,_,hH⟩ := printedArm hk hd hp z.b hl h₁ h₂ h₃
  subst H
  refine ⟨?_,fun j => rotation_keeps hp hl h₁ h₂ h₃ hf.2.2 _ (hv j)⟩
  let g := Nat.clog 2 k
  refine dispatch (turnAt D d z hl) (turnLetter N g) (fun c => turnTime N g c (-(D:ℝ)*h))
    (turnLane hm z.b he N d) (turnWord N g (-(D:ℝ)*h)) fs.reverse.prod
    (turn_size _ _ _) (fun _ ha => turn_at _ ha) ?_ (hH hx hc.1 hf.2.2) hf.2.2.2.2.1
    (fun j => pair_sector _ (hv j)) (fun _ => turn_choice hk hm z.b he hr) ?_
  · intro c
    have hh := ht r c (turnLane hm z.b he N d c).val
    have hv : value N M d c (turnLane hm z.b he N d c).val (-(D:ℝ)*h) =
        turnTime N g c (-(D:ℝ)*h) := by
      have hle := Nat.clog_mono_right 2 hm
      let i : Fin (InteractionLayerNext.bandCount M) := ⟨g,by unfold InteractionLayerNext.bandCount g; omega⟩
      let l : Fin (InteractionLayerNext.bandCount M) := ⟨e,by unfold InteractionLayerNext.bandCount; omega⟩
      let j := turnLetter N g c
      have hj : j.val < InteractionLayerNext.bandCount M := by
        unfold InteractionLayerNext.bandCount
        have := j.isLt
        dsimp [g] at this
        omega
      exact turn_value (N:=N) (M:=M) (d:=d) (c:=c) i z.b l ⟨j.val,hj⟩ _
    rw [hv] at hh
    exact hh
  intro c a b hab
  unfold turnLane
  rw [Equiv.symm_apply_apply,Fired,if_pos rfl]
  exact ⟨rfl,z,hz,hl,⟨h₁,h₂,h₃⟩,rfl,hy,_,rfl,hab⟩

theorem cut_row (hk : 0 < k) (hm : k ≤ M)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {xs : QueryCutLevel.Row (Sites k) d} {ys : List (QueryCapacity.Wire (Sites k) (Fin d))}
    {rows : List (QueryCutLevel.Row (Sites k) d)} {sizes : Finset ℕ}
    (hv : ∀ j, Guard (source k) w (xs::rows) (x j))
    (hm' : List.Forall₂ (Matches Prod.fst h) xs ys)
    (hb : QueryCut.Batch Prod.fst h univ univ sizes ys)
    (hy : QueryCutLevelRows.Cuts xs) (hl : QuerySegmentsAncestry.Later (xs::rows))
    {i : ℕ} (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d) (hr : r = 2*Nat.clog 2 k+i)
    (he : Complete (tree k) (Nat.clog 2 d) i xs) :
    Row N M D w r (u r) x (fun j => (ys.map Prod.snd).prod (x j)) ∧
    ∀ j, Guard (source k) w rows ((ys.map Prod.snd).prod (x j)) := by
  obtain ⟨_,hU,_⟩ := QuerySegmentsStatic.signal hm' hb.base
  refine ⟨?_,fun j => guard_step hy.1 hl (row_protects _ _ hm' hb.base) (hv j)⟩

  refine dispatch (cut D xs) (cutLetter N) (fun c => cutTime N c (-(D:ℝ)*h))
    (cutLane hm hi N) (cutWord N (-(D:ℝ)*h)) (ys.map Prod.snd).prod
    (cut_size _ _) (fun _ ha => cut_at _ ha) ?_
    (QuerySegmentsTemplate.printedAlphabet (source k) hx hc.2 hm' hb) hU.2.2.1
    (fun j => guard_sector (hv j)) (fun _ => cut_choice hk hm hi hr) ?_
  · intro c
    have hh := ht r c (cutLane hm hi N c).val
    have hv : value N M d c (cutLane hm hi N c).val (-(D:ℝ)*h) =
        cutTime N c (-(D:ℝ)*h) := by
      have ht := Nat.clog_mono_right 2 hm
      have hi' := hi.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 2))
      exact cut_value (N:=N) (M:=M) (d:=d) (c:=c)
        ⟨Nat.clog 2 k,by unfold InteractionLayerNext.bandCount; omega⟩ ⟨i,hi'⟩ (cutLetter N c) _
    rw [hv] at hh
    exact hh
  intro c a b hab
  unfold cutLane
  rw [Equiv.symm_apply_apply,Fired,if_pos rfl]
  exact ⟨rfl,xs,hy,hi,he,hab⟩

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Promise
section

/-! Transfer the synchronized program to the promised word sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation QuerySegmentsFlow
open QueryFlow QuerySegments TransportBlocks TransportLevel TransportAdjoint
open ConnectionCommute Connection TransportRectangles WordCasimir
open QueryCapacity (zone)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {J : Type} [Fintype J] {a k d w L p r : ℕ} {C D A h : ℝ}
    {τ : J → Bits a} {X Y B P Q W : J → Full k d →L[ℂ] Full k d}

open Duhamel RegisterBus

def ActiveTape (τ : J → Bits a) (w L p r : ℕ) (A C : ℝ)
    (s : Stage k d) (T : J → Full k d →L[ℂ] Full k d)
    (z : Pulse.Word (Fin s.q)) : Prop :=
  (∀ j, T j ∈ unitary (Full k d →L[ℂ] Full k d)) ∧
  ∃ (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i)),
    Tape (E:=Sector (s.T w)) (U:=Full k d) (Y:=QueryFlow.Y s.H hi)
      (clock τ) (embed (source k) (s.T w)) (pulses s.H hi ha)
      L p 9 r A (5*C+1) T z

theorem turn_tape (z : Bool) {H : Fin (Nat.clog 2 k+1) → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed ((zone k z).map (source k).symm.toEmbedding)
      (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin (Nat.clog 2 k),
      batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i.succ)
    (hy : Y = (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    ActiveTape τ w L p r A C (turn z H) W
      (Program.finiteTape (Nat.clog 2 k) L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let s := (zone k z).map (source k).symm.toEmbedding
  let T := pairSpace s d w
  have hi : ∀ j, Preserves T (H j) := fun j => fixed_invariant (hf j)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_rotations (L := L) (C := C) (D := D) (s := s) (w := w)
    (b := Prod.fst ∘ source k) H hi hd.params.long hd.positive hd.letters hd.width hd.bound
    (fun j => fixed_generator (hf j))
  refine ⟨fun j => (hw j).2.2.1,hi,ha,?_⟩
  exact finite_signed (T:=T) (q:=Nat.clog 2 k) (f:=clock τ) (W:=W) (X:=X) (Y:=Y)
    (embed (source k) T) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun j => Complex.I • global (source k) (H j)) hd hq hg
    (realizes_global (source k) H hi) htime ht hx hy hw

theorem cut_tape {ι I : Type} [Fintype ι] [Fintype I]
    {T : ι → Finset (Fin (2*k))} {o : ι → Bool}
    {U : I → Finset ι} {Z : I → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U Z) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (Z j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U Z (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) =
      (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    ActiveTape τ w L p r A C ⟨3,4,familySpace T d,H⟩ W
      (Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  have hi := alphabet_invariant (D := D) (b := o) (w := w) H hst (fun j => (hf j).2)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_alphabet (L := L) (C := C) (D := D) (w := w) (b := o) H hst hpart
    hsize hne hd.params.long hd.positive hd.letters hd.width hd.bound hd.capacity (fun j => (hf j).2)
  refine ⟨fun j => (hw j).2.2.1,hi,ha,?_⟩
  exact split_signed (T:=familySpace T d w) (f:=clock τ) (W:=W) (B:=B) (P:=P) (Q:=Q)
    (embed (source k) _) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun j => Complex.I • global (source k) (H j)) hd hq hg
    (realizes_global (source k) H hi) htime ht hz hw

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Sequence
section

/-! Concatenating the true rows with their original, absolute indices.
Validity of the next row is propagated on the exact comparison state. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule

def Steps {α : Type} (R : ℕ → α → α → Prop) (r n : ℕ) (x y : α) : Prop :=
  ∃ z : ℕ → α, z 0 = x ∧ z n = y ∧ ∀ j < n, R (r+j) (z j) (z (j+1))

namespace Steps
variable {α : Type} {R : ℕ → α → α → Prop} {r n m : ℕ} {x y z : α}

theorem nil (R : ℕ → α → α → Prop) (r : ℕ) (x : α) : Steps R r 0 x x :=
  ⟨fun _ => x,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem cons (h : R r x y) (t : Steps R (r+1) n y z) : Steps R r (n+1) x z := by
  obtain ⟨s,rfl,hz,hs⟩ := t
  refine ⟨fun i => Nat.casesOn i x s,rfl,hz,?_⟩
  rintro (_|i) hi
  · exact h
  exact (show r+1+i = r+i.succ by omega) ▸ hs i (Nat.lt_of_succ_lt_succ hi)

theorem join (h : Steps R r n x y) (t : Steps R (r+n) m y z) :
    Steps R r (n+m) x z := by
  obtain ⟨p,hx,hy,hp⟩ := h
  obtain ⟨q,hy',hz,hq⟩ := t
  let s (i : ℕ) := if i ≤ n then p i else q (i-n)

  have hs (i : ℕ) : s (n+i) = q i := by
    unfold s
    cases i with
    | zero => rw [Nat.add_zero,if_pos le_rfl,hy,hy']
    | succ i => rw [if_neg (by omega : ¬n+i.succ ≤ n),Nat.add_sub_cancel_left]
  refine ⟨s,(if_pos (Nat.zero_le _)).trans hx,(hs _).trans hz,?_⟩
  intro j hj
  by_cases h : j < n
  · unfold s
    rw [if_pos h.le,if_pos (show j+1 ≤ n from h)]
    exact hp j h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [hs,Nat.add_assoc n i 1,hs,← Nat.add_assoc r n i]
  exact hq i (by omega)

end Steps

open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations tree)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open QuerySegmentsAncestry (Later)
open InteractionLayerNext.BandTree (Complete)
open Finset
variable [Timing]
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x y : X → Full k d} {h : ℝ}

def Chain (N M D w : ℕ) (u : ℕ → ℕ → ℕ → ℝ) (r n : ℕ) (x y : X → Full k d) :=
  Steps (fun j => Row N M D w j (u j)) r n x y

theorem turns (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {ls : List (List (O k d))} {rs : List (QueryCapacity.Row (Sites k))}
    (hr : ∀ z ∈ rs, z ∈ rotations k ∧ z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b))
    (hi : ∀ i (h : i < rs.length), ∃ e < Nat.clog 2 k,
      r+i = (finTwoEquiv.symm rs[i].b).val*Nat.clog 2 k+e ∧ Dyadic rs[i] e)
    (hf : List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls) :
    Chain N M D w u r rs.length x (fun j => ls.flatten.reverse.prod (x j)) ∧
    ∀ j, Both w (ls.flatten.reverse.prod (x j)) := by
  induction hf generalizing r x with
  | nil =>
    simpa [Chain] using And.intro (Steps.nil (fun j => Row N M D w j (u j)) r x) hv
  | @cons z fs rs ls hz _ ih =>
    obtain ⟨ha,hl,hu⟩ := hr z List.mem_cons_self
    obtain ⟨e,he,heq,hy⟩ := hi 0 (Nat.succ_pos _)
    obtain ⟨hh,hh'⟩ := turn_row hk hm hd hD hx hc ht hv ha hl hu he heq hy hz
    have hnext := ih (r:=r+1) hh' (fun _ h => hr _ (List.mem_cons_of_mem _ h))
      (fun i h => by
        have h₁ := hi (i+1) (Nat.succ_lt_succ h)
        rw [show r+1+i = r+(i+1) by omega]
        exact h₁)

    rw [List.flatten_cons,List.reverse_append,List.prod_append]
    simp only [List.length_cons,ContinuousLinearMap.mul_apply]
    exact ⟨Steps.cons hh hnext.1,hnext.2⟩

theorem cuts (hk : 0 < k) (hm : k ≤ M)
    (hx : Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {rows : List (QueryCutLevel.Row (Sites k) d)} {zs : List (List (QueryCapacity.Wire (Sites k) (Fin d)))}
    {bs : List (Finset ℕ)}
    (hv : ∀ j, Guard (source k) w rows (x j))
    (hy : ∀ xs ∈ rows, QueryCutLevelRows.Cuts xs) (hl : Later rows)
    (he : ∀ i (h : i < rows.length), ∃ j < (Nat.clog 2 k+2)*Nat.clog 2 d,
      r+i = 2*Nat.clog 2 k+j ∧ Complete (tree k) (Nat.clog 2 d) j rows[i])
    (hm' : List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) bs zs) :
    Chain N M D w u r rows.length x
      (fun j => (zs.map fun z => (z.map Prod.snd).prod).reverse.prod (x j)) := by
  induction hm' generalizing bs r x with
  | nil => simpa [Chain] using Steps.nil (fun i => Row N M D w i (u i)) r x
  | @cons xs ys rows zs hh _ ih =>
    cases hb with
    | cons hf hb =>
      obtain ⟨i,hi,heq,htime⟩ := he 0 (Nat.succ_pos _)
      obtain ⟨ha,hg⟩ := cut_row hk hm hx hc ht hv hh hf (hy _ List.mem_cons_self) hl hi heq htime

      have hnext := ih (r:=r+1) hg (fun _ h => hy _ (List.mem_cons_of_mem _ h))
        (List.pairwise_cons.mp hl).2
        (fun i h => by
          have h₁ := he (i+1) (Nat.succ_lt_succ h)
          rw [show r+1+i = r+(i+1) by omega]
          exact h₁) hb
      rw [List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton]
      exact Steps.cons ha hnext

theorem postpone (hr : rounds k d ≤ r) (n : ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (N M D w : ℕ) (x : X → Full k d) :
    Chain N M D w u r n x x := by
  refine ⟨fun _ => x,rfl,rfl,fun j _ => ⟨fun _ => rfl,fun _ => x,rfl,?_,?_⟩⟩
  · intro c _ l
    rw [inactive (hr.trans (Nat.le_add_right _ j)),Fired,if_neg Bool.false_ne_true]
  · intro i
    rw [sub_self,norm_zero]
    unfold InteractionLayerLedger.err
    positivity

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Bind Turn
section

/-! A concrete balancing rotation for the retained digital parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsRotation (source rescale)
open QuerySegmentsRows QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates
open Finset MixedConnection WordCasimir TwistSites InteractionLayerLedger
open InteractionLayerNext.BandTree (Chosen)
open QuerySegmentsLayer (Full)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
    {C D A h : ℝ} {τ : J → Model.Bits a}

theorem turn_active (hk : 0 < k) (hd' : 0 < d) (hd : Data (2*k) d w L p r C D A h)
    (ht : ∀ j, |clock τ j| ≤ 1) (cap : Capacity k L p)
    (z : QueryCapacity.Row (Sites k)) (hz : z ∈ Comb.rotations k)
    (hl : z.n ≤ 2^Nat.clog 2 k) (hv : z.Valid (zone k z.b))
    {fs : J → List (Full k d →L[ℂ] Full k d)}
    (hfs : ∀ j, z.matches Prod.fst univ (h * clock τ j) (fs j)) :
    Chosen D (Comb.turnAt D d z hl) ∧
    ActiveTape τ w L p r A C (Comb.turnAt D d z hl) (fun j => (fs j).reverse.prod)
      (RegisterBus.Program.finiteTape (Nat.clog 2 k) L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  obtain ⟨hu,he,hp⟩ := hv
  have hzone : ∀ i ∈ zone k z.b, ∀ j ∈ zone k z.b, i.1 = j.1 := by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨H,hEq,hH,hX,hY,hR⟩ := Comb.global_routed (source k) (b := Prod.fst)
    (lt_of_lt_of_le zero_lt_one hd.positive) hzone d 1 hl hu he hp
  subst H
  refine ⟨.inl ⟨z,hz,hl,⟨hu,he,hp⟩,rfl,hR⟩,?_⟩
  let X := fun j => ∑ i, pole Prod.fst (before ∅ z.A z.B i) (z.A i)
    (univ : Finset (Fin d)) (h * clock τ j)
  let Y := fun j => ∑ i, pole Prod.fst (z.A i) (z.B i)
    (univ : Finset (Fin d)) (h * clock τ j)
  refine turn_tape (X:=X) (Y:=Y) z.b hd ht cap.1 hH ?_ ?_ ?_ (fun j => (hfs j).2.2)
  · have hc : (Fintype.card (Sites k):ℝ) ≤ Real.exp (C*L) := by
      rw [← Fintype.card_congr (source k),Fintype.card_fin]; exact hd.sites
    have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
      rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
    obtain ⟨hp',hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
    have hv : (Fintype.card (Fin z.n):ℝ) ≤ volume (Sites k) (Fin d) := by
      unfold volume
      rw [← Fintype.card_congr (source k),Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      exact_mod_cast (hl.trans (QuerySegmentsRotation.power hk)).trans (Nat.le_mul_of_pos_left _ hd')
    have hn := QuerySegmentsTail.nonnegative (Sites k) (Fin d)
    have h1 : ‖X‖ ≤ volume (Sites k) (Fin d)^3 :=
      (pi_norm_le_iff_of_nonneg (pow_nonneg hn _)).mpr fun j =>
        pole_bound Prod.fst (before ∅ z.A z.B) z.A (univ : Finset (Fin d))
          (times hd.parameter ht j) hv
    have h2 : ‖Y‖ ≤ volume (Sites k) (Fin d)^3 :=
      (pi_norm_le_iff_of_nonneg (pow_nonneg hn _)).mpr fun j =>
        pole_bound Prod.fst z.A z.B (univ : Finset (Fin d)) (times hd.parameter ht j) hv
    have h3 := pow_le_pow_left₀ hn hp' 3
    have h4 := pow_le_pow_right₀ hp1 (by decide : (3:ℕ) ≤ 6)
    exact le_trans (by linarith [one_le_pow₀ (n := 3) hp1]) hp2
  · funext j
    simp only [X,batch,Pi.smul_apply,Finset.sum_apply,← Finset.smul_sum]
    rw [rescale _ _ _ hX,← mul_assoc,smul_smul]
    simp only [Finset.smul_sum]
  · funext j
    simp only [Y,batch,Pi.smul_apply]
    rw [rescale _ _ _ hY,← mul_assoc,smul_smul]

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Bind Cut
section

/-! Static masks, common grouping and product-norm tails for each
alphabet cut across all coherent values of h. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut QuerySegmentsTemplate
open QuerySegmentsFlow QuerySegments TransportBlocks PrefixCoordinates QuerySegmentsRows
open QuerySegmentsRotation (source)
open QueryCutTemplate (Matches)
open QueryCutLevelRows (Cuts)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
  {C D A h : ℝ} {τ : J → Model.Bits a}

theorem cut_active (hd : Data (2*k) d w L p r C D A h)
    (htime : ∀ j, |clock τ j| ≤ 1) (hcapa : Capacity k L p)
    {xs : List (Tile k d)} (hcuts : Cuts xs)
    {ys : J → List (Wire (Sites k) (Fin d))} {sizes : J → Finset ℕ}
    (hm : ∀ j, List.Forall₂ (Matches Prod.fst (h * clock τ j)) xs (ys j))
    (hy : ∀ j, QueryCut.Batch Prod.fst (h * clock τ j) univ univ (sizes j) (ys j)) :
    ActiveTape τ w L p r A C (cut D xs) (fun j => ((ys j).map Prod.snd).prod)
      (RegisterBus.Program.splitTape L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let e := source k
  let o : Sites k → Bool := Prod.fst
  have hx := hcuts.1
  have hT := QuerySegmentsParents.unique (lhs xs) (rhs xs) e hx.pulse.1 hx.aligned
  have ha (i : Fin xs.length) : (lhs xs i).Nonempty := (hx.sides i).1
  have hb (i : Fin xs.length) : (rhs xs i).Nonempty := (hx.sides i).2
  have hi (i : Fin xs.length) : (interval xs i).Nonempty := (hx.live i).2
  have hc : (Fintype.card (Sites k):ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr e,Fintype.card_fin]
    exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]
    exact hd.letters.trans hd.bound
  obtain ⟨hp,hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  choose X hX hv using fun j => QuerySegmentsStatic.signal (hm j) (hy j).base
  let B := fun j => (X j).b
  let P := fun j => (X j).p
  let Q := fun j => (X j).q
  have ht : Connection.twistCost B P Q ≤ Real.exp ((1+12*C)*L) := by
    refine (split_bound hp1 (fun t => ?_)).trans hp2
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg (by linarith) _)).mpr ?_
    intro j
    change ‖(X j).wave t‖ ≤ _
    rw [hv]
    exact field_estimate hx (times hd.parameter htime j) hp t
  have hp' := partition _ _ (interval xs) ha hb hx.pulse.2
  have hne := live (lhs xs) (rhs xs) e (interval xs) ha hi
  have hf (j : Fin 3) := level_fixed (lhs xs) (rhs xs) e o hT hx.pulse.1 ha D
    (interval xs) (child xs) (sample j)
  refine cut_tape (H := bank e o xs D) (B := B) (P := P) (Q := Q)
    (o := tone (lhs xs) (rhs xs) o) hd htime hcapa.2 hT hp' (small (lhs xs) (rhs xs))
    hne hf ht ?_ hX
  intro i
  funext j
  change (X j).wave (sample i) = (-D*h) • (clock τ j •
    (Complex.I • QueryFlow.global e (bank e o xs D i)))
  rw [hv,map_current,
    level_action (lhs xs) (rhs xs) e o (fun j => (hx.solid j).1) (fun j => (hx.solid j).2)
      (lt_of_lt_of_le zero_lt_one hd.positive) (interval xs) (child xs) (h * clock τ j) (sample i),
    ← mul_assoc,smul_smul]
  rfl

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Aligned
section

/-! Every length, row, cycle, band and retained column is aligned with its
printed action. Idle padding through the last public address is included. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (rotations rotation_count rotation_at)
open QueryNarrow
open InteractionLayerNext.BandTree (factor_at)
open InteractionLayerShare (FullFamily Positive)
open InteractionLayerLedger (evolveAll cycles)
open TwoGroupsCoherent (family)
variable {N M d D w k : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ} {h : ℝ}

theorem chain [Nonempty (Fin d)] (hN : least ≤ N)
    (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hdD : d ≤ D) (hkD : k ≤ D^2) (hw : w ≤ D)
    (hk' : (k:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (x : X → Full k d) (hv : ∀ i, Supported w (x i)) :
    Chain N M D w u 0 (N^6) x (fun i => op k d (family k d h) (x i)) := by
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd.trans_le hdD
  have hc := QueryPulseThreshold.data (k:=k) (d:=d) (w:=w)
    (by norm_num [A] : 1 ≤ A) le_rfl hN h₁ (by exact_mod_cast hkD)
    (Nat.cast_le.mpr hdD) (Nat.cast_le.mpr hw)
    (by simpa using hD) (by simpa using hk') hh.1 hh.2.1 hh.2.2

  obtain ⟨rs,rows,rfl,hn,hr,hz,hlev,hl,htime,hf⟩ := factor_at k d
  obtain ⟨ls,zs,hrot,hmap,hy,hprod⟩ := hf h
  obtain ⟨_,_,_,hm₀,hy₀,_⟩ := hf 0
  have hcut : ∀ xs ∈ rows, QueryCutLevelRows.Cuts xs :=
    QueryCutLevelRows.cut_rows hm₀ hy₀
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  obtain ⟨hturn,hafter⟩ := turns (r:=0) hk hm hd (hd.trans_le hdD) hc.1 hc.2 ht
    (fun j => original (hv j)) (fun z h => ⟨h,hr z h⟩)
    (fun i hi => by rw [Nat.zero_add]; exact rotation_at _ _ hi) hrot
  have hrows := cuts (r:=2*Nat.clog 2 k) hk hm hc.1 hc.2 ht
    (fun j => guard_initial (hafter j) hcut) hcut hl
    (fun i hi => ⟨i,hi.trans_eq hz,rfl,htime i hi⟩) hmap hy
  rw [hn] at hturn
  rw [hz] at hrows
  have hc' : Chain N M D w u 0 (rounds k d) x (fun i => op k d (family k d h) (x i)) := by
    rw [← hprod]
    apply Steps.join hturn
    rw [Nat.zero_add]
    exact hrows
  have hn' : rounds k d ≤ N^6 := QuerySegmentsBudget.rounds_bound hN (by simpa using hk')
    (by rw [one_mul]; exact (Nat.cast_le.mpr hdD).trans hD)
  have hz' := Steps.join hc' (postpone (Nat.le_add_left _ 0) (N^6-rounds k d) u N M D w _)
  rw [Nat.add_sub_of_le hn'] at hz'
  exact hz'

theorem track [Nonempty (Fin d)] (hN : least ≤ N)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (N:ℝ)^Timing.power)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    (v : FullFamily M d X) (hv : ∀ k i, Supported w (v k i)) :
    Track N M d D w (-(D:ℝ)*h) u v (evolveAll h v) := by
  have all (k : Positive M) : Chain N M D w u 0 (N^6) (v k) (evolveAll h v k) := by
    have hk : k.val.val ≤ M := Nat.le_of_lt_succ k.val.isLt
    exact chain hN k.property hk hd hdD (hk.trans hMD) hw
      ((Nat.cast_le.mpr hk).trans hM) hD hh ht _ (hv k)
  unfold Chain Steps at all
  choose z h₀ h₁ hz using all
  have hrow (k : Positive M) (r : ℕ) (hr : r < N^6) :
      Row N M D w r (u r) (z k r) (z k (r+1)) := by
    simpa only [Nat.zero_add] using hz k r hr
  choose f hf using fun (k : Positive M) (r : ℕ) (hr : r < N^6) => (hrow k r hr).2
  let g (r t : ℕ) : FullFamily M d X :=
    fun k => if hr : r < N^6 then f k r hr t else z k r

  refine ⟨ht,fun r k => z k r,g,funext h₀,funext h₁,fun r hr =>
    ⟨?_,?_,?_,fun k => (hrow k r hr).1⟩⟩
  · funext k
    exact (dif_pos hr).trans (hf k r hr).1
  · intro c hc l k
    simp only [g,dif_pos hr]
    exact (hf k r hr).2.1 c hc l
  · intro k i
    simp only [g,dif_pos hr]
    exact (hf k r hr).2.2 i

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Apply
section

/-! Translating the alignment choices into exact physical stage actions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution
open RegisterBus RegisterBus.Schedule
variable [Timing]
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse Duhamel
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations turnAt tree printedArm)
open QuerySegmentsFlow (Data)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open InteractionLayerNext.BandTree (Complete)
open Finset
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x : X → Full k d} {h : ℝ}
variable {a : ℕ} {θ : Model.Bits a}

abbrev gain (θ : Model.Bits a) := clock (fun _ : Unit => θ) ()

theorem turn_row (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {fs : List (O k d)} {z : QueryCapacity.Row (Sites k)}
    (hz : z ∈ rotations k) (hl : z.n ≤ 2^Nat.clog 2 k) (ha : z.Valid (zone k z.b))

    {e : ℕ} (he : e < Nat.clog 2 k)
    (hr : r = (finTwoEquiv.symm z.b).val*Nat.clog 2 k+e) (hy : Dyadic z e)
    (hf : QueryCapacity.Row.matches Prod.fst univ (h * gain θ) z fs) :
    Row N M D w r a (gain θ) (u r) x (fun j => fs.reverse.prod (x j)) ∧
    ∀ j, Both w (fs.reverse.prod (x j)) := by
  obtain ⟨h₁,h₂,h₃⟩ := ha
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  have hv' := (turn_active (τ:=fun _ : Unit => θ) (fs:=fun _ => fs)
    hk hd hx (fun _ => hθ) hc z hz hl ⟨h₁,h₂,h₃⟩ (fun _ => hf)).2
  refine ⟨?_,fun j => rotation_keeps hp hl h₁ h₂ h₃ hf.2.2 _ (hv j)⟩
  let g := Nat.clog 2 k
  refine dispatch (σ:=fun _ : Unit => θ) (turnAt D d z hl) () hθ (turnLetter N g) (fun c => turnTime N g c (-(D:ℝ)*h))
    (turnLane hm z.b he N d) (turnWord N g (-(D:ℝ)*h)) (fun _ => fs.reverse.prod)
    (turn_size _ _ _) (fun _ ha => turn_at _ ha) ?_ hv'.2 (hv'.1 ())
    (fun j => pair_sector _ (hv j)) (fun _ => turn_choice hk hm z.b he hr) ?_
  · intro c
    have hh := ht r c (turnLane hm z.b he N d c).val
    have hv : value N M d c (turnLane hm z.b he N d c).val (-(D:ℝ)*h) =
        turnTime N g c (-(D:ℝ)*h) := by
      have hle := Nat.clog_mono_right 2 hm
      let i : Fin (InteractionLayerNext.bandCount M) := ⟨g,by unfold InteractionLayerNext.bandCount g; omega⟩
      let l : Fin (InteractionLayerNext.bandCount M) := ⟨e,by unfold InteractionLayerNext.bandCount; omega⟩
      let j := turnLetter N g c
      have hj : j.val < InteractionLayerNext.bandCount M := by
        unfold InteractionLayerNext.bandCount
        have := j.isLt
        dsimp [g] at this
        omega
      exact turn_value (N:=N) (M:=M) (d:=d) (c:=c) i z.b l ⟨j.val,hj⟩ _
    rw [hv] at hh
    exact hh
  intro c a b hab
  unfold turnLane
  rw [Equiv.symm_apply_apply,Fired,if_pos rfl]
  exact ⟨rfl,z,hz,hl,⟨h₁,h₂,h₃⟩,rfl,hy,_,rfl,hab⟩

theorem cut_row (hk : 0 < k) (hm : k ≤ M)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {xs : QueryCutLevel.Row (Sites k) d} {ys : List (QueryCapacity.Wire (Sites k) (Fin d))}
    {rows : List (QueryCutLevel.Row (Sites k) d)} {sizes : Finset ℕ}
    (hv : ∀ j, Guard (source k) w (xs::rows) (x j))
    (hm' : List.Forall₂ (Matches Prod.fst (h * gain θ)) xs ys)
    (hb : QueryCut.Batch Prod.fst (h * gain θ) univ univ sizes ys)
    (hy : QueryCutLevelRows.Cuts xs) (hl : QuerySegmentsAncestry.Later (xs::rows))
    {i : ℕ} (hi : i < (Nat.clog 2 k+2)*Nat.clog 2 d) (hr : r = 2*Nat.clog 2 k+i)
    (he : Complete (tree k) (Nat.clog 2 d) i xs) :
    Row N M D w r a (gain θ) (u r) x (fun j => (ys.map Prod.snd).prod (x j)) ∧
    ∀ j, Guard (source k) w rows ((ys.map Prod.snd).prod (x j)) := by
  have hv' := cut_active (τ:=fun _ : Unit => θ) (ys:=fun _ => ys) (sizes:=fun _ => sizes)
    hx (fun _ => hθ) hc hy (fun _ => hm') (fun _ => hb)
  refine ⟨?_,fun j => guard_step hy.1 hl (row_protects _ _ hm' hb.base) (hv j)⟩

  refine dispatch (σ:=fun _ : Unit => θ) (cut D xs) () hθ (cutLetter N) (fun c => cutTime N c (-(D:ℝ)*h))
    (cutLane hm hi N) (cutWord N (-(D:ℝ)*h)) (fun _ => (ys.map Prod.snd).prod)
    (cut_size _ _) (fun _ ha => cut_at _ ha) ?_
    hv'.2 (hv'.1 ())
    (fun j => guard_sector (hv j)) (fun _ => cut_choice hk hm hi hr) ?_
  · intro c
    have hh := ht r c (cutLane hm hi N c).val
    have hv : value N M d c (cutLane hm hi N c).val (-(D:ℝ)*h) =
        cutTime N c (-(D:ℝ)*h) := by
      have ht := Nat.clog_mono_right 2 hm
      have hi' := hi.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 2))
      exact cut_value (N:=N) (M:=M) (d:=d) (c:=c)
        ⟨Nat.clog 2 k,by unfold InteractionLayerNext.bandCount; omega⟩ ⟨i,hi'⟩ (cutLetter N c) _
    rw [hv] at hh
    exact hh
  intro c a b hab
  unfold cutLane
  rw [Equiv.symm_apply_apply,Fired,if_pos rfl]
  exact ⟨rfl,xs,hy,hi,he,hab⟩

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Retained Registers Chain
section

/-! Concatenating the true rows with their original, absolute indices.
Validity of the next row is propagated on the exact comparison state. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Distribution

open RegisterBus RegisterBus.Schedule

open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open InteractionLayerLedger.Comb (Band enumerate Dyadic rotations tree)
open QueryNarrow
open QueryCapacity (zone)
open QueryCutTemplate (Matches)
open QuerySegmentsAncestry (Later)
open InteractionLayerNext.BandTree (Complete)
open Finset
variable [Timing]
variable {N M d k D w r n : ℕ} {X : Type} {u : ℕ → ℕ → ℕ → ℝ}
  {x y : X → Full k d} {h : ℝ}
variable {a : ℕ} {θ : Model.Bits a}

def Chain (θ : Model.Bits a) (N M D w : ℕ) (u : ℕ → ℕ → ℕ → ℝ) (r n : ℕ) (x y : X → Full k d) :=
  Steps (fun j => Row N M D w j a (gain θ) (u j)) r n x y

theorem turns (hk : 0 < k) (hm : k ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u) (hv : ∀ j, Both w (x j))
    {ls : List (List (O k d))} {rs : List (QueryCapacity.Row (Sites k))}
    (hr : ∀ z ∈ rs, z ∈ rotations k ∧ z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b))
    (hi : ∀ i (h : i < rs.length), ∃ e < Nat.clog 2 k,
      r+i = (finTwoEquiv.symm rs[i].b).val*Nat.clog 2 k+e ∧ Dyadic rs[i] e)
    (hf : List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ (h * gain θ)) rs ls) :
    Chain θ N M D w u r rs.length x (fun j => ls.flatten.reverse.prod (x j)) ∧
    ∀ j, Both w (ls.flatten.reverse.prod (x j)) := by
  induction hf generalizing r x with
  | nil =>
    simpa [Chain] using And.intro (Steps.nil (fun j => Row N M D w j a (gain θ) (u j)) r x) hv
  | @cons z fs rs ls hz _ ih =>
    obtain ⟨ha,hl,hu⟩ := hr z List.mem_cons_self
    obtain ⟨e,he,heq,hy⟩ := hi 0 (Nat.succ_pos _)
    obtain ⟨hh,hh'⟩ := turn_row hk hm hd hD hθ hx hc ht hv ha hl hu he heq hy hz
    have hnext := ih (r:=r+1) hh' (fun _ h => hr _ (List.mem_cons_of_mem _ h))
      (fun i h => by
        have h₁ := hi (i+1) (Nat.succ_lt_succ h)
        rw [show r+1+i = r+(i+1) by omega]
        exact h₁)

    rw [List.flatten_cons,List.reverse_append,List.prod_append]
    simp only [List.length_cons,ContinuousLinearMap.mul_apply]
    exact ⟨Steps.cons hh hnext.1,hnext.2⟩

theorem cuts (hk : 0 < k) (hm : k ≤ M)
    (hθ : |gain θ| ≤ 1) (hx : Schedule.Ready N k d D w h) (hc : Capacity k N 2)
    (ht : Accurate N M d (-(D:ℝ)*h) u)
    {rows : List (QueryCutLevel.Row (Sites k) d)} {zs : List (List (QueryCapacity.Wire (Sites k) (Fin d)))}
    {bs : List (Finset ℕ)}
    (hv : ∀ j, Guard (source k) w rows (x j))
    (hy : ∀ xs ∈ rows, QueryCutLevelRows.Cuts xs) (hl : Later rows)
    (he : ∀ i (h : i < rows.length), ∃ j < (Nat.clog 2 k+2)*Nat.clog 2 d,
      r+i = 2*Nat.clog 2 k+j ∧ Complete (tree k) (Nat.clog 2 d) j rows[i])
    (hm' : List.Forall₂ (List.Forall₂ (Matches Prod.fst (h * gain θ))) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst (h * gain θ) univ univ) bs zs) :
    Chain θ N M D w u r rows.length x
      (fun j => (zs.map fun z => (z.map Prod.snd).prod).reverse.prod (x j)) := by
  induction hm' generalizing bs r x with
  | nil => simpa [Chain] using Steps.nil (fun i => Row N M D w i a (gain θ) (u i)) r x
  | @cons xs ys rows zs hh _ ih =>
    cases hb with
    | cons hf hb =>
      obtain ⟨i,hi,heq,htime⟩ := he 0 (Nat.succ_pos _)
      obtain ⟨ha,hg⟩ := cut_row hk hm hθ hx hc ht hv hh hf (hy _ List.mem_cons_self) hl hi heq htime

      have hnext := ih (r:=r+1) hg (fun _ h => hy _ (List.mem_cons_of_mem _ h))
        (List.pairwise_cons.mp hl).2
        (fun i h => by
          have h₁ := he (i+1) (Nat.succ_lt_succ h)
          rw [show r+1+i = r+(i+1) by omega]
          exact h₁) hb
      rw [List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton]
      exact Steps.cons ha hnext

theorem postpone (θ : Model.Bits a) (hr : rounds k d ≤ r) (n : ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (N M D w : ℕ) (x : X → Full k d) :
    Chain θ N M D w u r n x x := by
  refine ⟨fun _ => x,rfl,rfl,fun j _ => ⟨fun _ => rfl,fun _ => x,rfl,?_,?_⟩⟩
  · intro c _ l
    rw [inactive (hr.trans (Nat.le_add_right _ j)),Fired,if_neg Bool.false_ne_true]
  · intro i
    rw [sub_self,norm_zero]
    unfold InteractionLayerLedger.err
    positivity

end FourierSchur.RetainedRegisters.Distribution

end
end

-- Circuit Printer Panel
section

/-! One enable lookup followed by parallel lane lookups at their own
cut positions. The resulting bits are arranged in the physical row order. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
open OriginalAlphabet.Hot (rows)
open GridTensorCore (read)
def fee (w h M r : ℕ) := Clock.count w 1 M + span w h r * (2*M)
def base (n w h M r i : ℕ) := n + Clock.count w 1 M + span w h r * i
def flag (n w M : ℕ) := word n w 1 M 0
def taps (n w h M r j : ℕ) :=
  muxWord (mask (base n w h M r (j/h)) w h r) (j%h)
def gates (n w h M r : ℕ) (X : ℕ → ℕ) (Y : ℕ → Walls) (T : ℕ → Values) (en u : Field) :=
  concatAt (Clock.count w 1 M) (Clock.rows n w 1 X (fun k _ => en k))
    (tile (span w h r) (fun i =>
      lane (base n w h M r i) w h r (flag n w M) X (Y i) (T i) u))

theorem taps_before (n w h M r : ℕ) : Accepts (n+fee w h M r) (2*M*h) (taps n w h M r) := by
  intro j hj
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro he; simp [he] at hj)
  have hi : j/h < 2*M := (Nat.div_lt_iff_lt_mul hp).mpr hj
  have he := Nat.mul_le_mul_left (span w h r) (show j/h + 1 ≤ 2*M from hi)
  rw [Nat.mul_succ] at he
  exact (lane_before (base n w h M r (j/h)) w h r _ (Nat.mod_lt j hp)).trans_le
    (by unfold base fee; omega)

theorem gates_safe {n w : ℕ} (h M r : ℕ) {X : ℕ → ℕ} (hx : Accepts n w X)
    (Y : ℕ → Walls) (T : ℕ → Values) (en u : Field) :
    Live n (fee w h M r) (gates n w h M r X Y T en u) := by
  apply concat_safe (Clock.safe hx 1 M (fun k _ => en k))
  apply tile_safe
  intro i _
  have he := Clock.before n w 1 M 0 (by decide)
  exact lane_safe (hx.weaken (by omega)) (he.trans_le (Nat.le_add_right _ _)) h r (Y i) (T i) u

def rule (n w h M r : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X)
    (Y : ℕ → Walls) (T : ℕ → Values) (en u : Field) :
    WireRule n (2*M*h) (fee w h M r) where
  rows := gates n w h M r X Y T en u
  taps := taps n w h M r
  live := gates_safe h M r hx Y T en u
  before := taps_before _ _ _ _ _

theorem rule_run {n w h M r k : ℕ} {X : ℕ → ℕ} (hx : Accepts n w X)
    {Y : ℕ → Walls} {T : ℕ → Values} {en u : Field} {v : ℕ → Bool}
    (hk : k ≤ M) (hw : M < 2^w) (hy : ∀ i < 2*M, ∀ j ≤ r, Y i j < 2^w)
    (he : Encodes v w X k)
    (hr : Runs n (fee w h M r) (rule n w h M r X hx Y T en u).rows v) :
    Reads v (rule n w h M r X hx Y T en u).taps
      ((read (rows (2*M) h)).symm (fun i =>
        if en k then bits h (choose k (Y i.val) (T i.val) u (r+1)) else bits h u)) := by
  change Runs n (fee w h M r) (gates n w h M r X Y T en u) v at hr
  obtain ⟨hc,ht⟩ := concat_run hr
  have hf : v (flag n w M) = en k := Clock.run_to he hk hw hc ⟨0,by decide⟩
  suffices (fun i : Fin (2*M*h) => v (taps n w h M r i.val)) =
      ((read (rows (2*M) h)).symm (fun i =>
        if en k then bits h (choose k (Y i.val) (T i.val) u (r+1)) else bits h u))
      from fun i => congrFun this i
  apply (read (rows (2*M) h)).injective
  rw [Equiv.apply_symm_apply]
  funext i j
  have hl := lane_run he (hk.trans_lt hw) (hy i.val i.isLt) (tile_run ht i.val i.isLt)
  rw [hf] at hl
  rw [GridTensorCore.read_at]
  change v (taps n w h M r (j.val + h*i.val)) = _
  rw [taps,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  exact hl j

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Prepare
section

/-! Physical entry to a common band. The low register contains the word
and the high register its length. A single bounded lookup supplies the
shared clock. The site taps and length are kept coherent. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open Model Model.Generation EffectiveLibraryBits SmallUniform
open NandCompiler (ket join zeros)
open RegisterBus
open InteractionLayerNext (Printed)
open SmallEraseTM (parameters)
variable {M b w m h t : ℕ}

def source (b w : ℕ) := b+w
def target (b w m h : ℕ) := (w+1)+((h+m)+b)
def span (w h M t : ℕ) := t+Clock.count w h M
def bank (b w m h M t : ℕ) := source b w + target b w m h + span w h M t + 1

def forward (a : WireRule (b+w) m t) (T : Clock.Plan) (M h : ℕ) :
    WireRule (source b w) (target b w m h) (span w h M t) where
  rows := concatAt t a.rows (Clock.rows (b+w+t) w h (fun i => b+i) T)
  taps := joinAt (w+1) (joinAt w (fun i => b+i) (fun _ => b+w+t))
    (joinAt (h+m) (joinAt h (Clock.word (b+w+t) w h M) a.taps) id)
  live := concat_safe a.live (Clock.safe ((seq_at b w).weaken (Nat.le_add_right _ _)) h M T)
  before := by
    unfold source target span
    rw [← Nat.add_assoc]
    refine join_safe (join_safe ((seq_at b w).weaken (by omega)) ?_)
      (join_safe (join_safe (Clock.before _ _ _ _) (a.before.weaken (by omega)))
        ((seq_safe b).weaken (by omega)))
    intro i _
    dsimp only
    unfold Clock.count
    omega

def back (b w m h M t : ℕ) :
    WireRule (target b w m h) (source b w) (span w h M t) where
  rows := firstPair
  taps := joinAt b (fun i => w+1+(h+m)+i) id
  live := by
    intro i _ e
    simp [firstPair,fixedStep] at e
  before := by
    unfold source target
    rw [← Nat.add_assoc (w+1) (h+m) b]
    exact join_safe ((seq_at (w+1+(h+m)) b).weaken (Nat.le_add_right _ _))
      ((seq_safe w).weaken (((Nat.le_add_right w 1).trans (Nat.le_add_right _ _)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))

def encoded (k : Bits w) (x : Bits b) (tag : Bits h) (arms : Bits m) :=
  join (join k (zeros 1)) (join (join tag arms) x)

theorem forward_maps {a : WireRule (b+w) m t} (T : Clock.Plan) {k : Bits w} {x : Bits b}
    {i : ℕ} (hi : i ≤ M) (hw : M < 2^w) (hk : ∀ j : Fin w, k j = i.testBit j.val)
    {arms : Bits m} (ha : a.Maps (join x k) arms) (h : ℕ) :
    (forward a T M h).Maps (join x k) (encoded k x (Clock.row T i h) arms) := by
  intro v hx hv
  obtain ⟨hr,hc⟩ := concat_run hv
  have hm := ha v hx hr
  obtain ⟨hx,hk'⟩ := at_join.mp hx
  rw [Nat.zero_add] at hk'
  have he : Encodes v w (fun j => b+j) i :=
    fun j hj => (hk' ⟨j,hj⟩).trans (hk ⟨j,hj⟩)
  have ht := Clock.run_to he hi hw hc
  have h₀ : Reads v (fun _ => b+w+t) (zeros 1) :=
    fun _ => (firstPair_run (concat_run hc).1).1
  exact ((reads_at hk').joined h₀).joined ((ht.joined hm).joined (reads_seq hx))

theorem back_maps (M t : ℕ) (k : Bits w) (x : Bits b) (tag : Bits h) (arms : Bits m) :
    (back b w m h M t).Maps (encoded k x tag arms) (join x k) := by
  intro v hx _
  obtain ⟨hk,hx⟩ := at_join.mp hx
  have hk' := (at_join.mp hk).1
  have hx' := (at_join.mp hx).2
  rw [Nat.zero_add] at hx'
  exact (reads_at hx').joined (reads_seq hk')

theorem source_pos (b : ℕ) (hw : 0 < w) : 0 < source b w :=
  by unfold source; omega

theorem target_pos (b w m h : ℕ) : 0 < target b w m h := by unfold target; omega

def pack (a : WireRule (b+w) m t) (T : Clock.Plan) (M h : ℕ) (hw : 0 < w) :
    Σ n, Circuit n :=
  ⟨bank b w m h M t, wireBridge (forward a T M h) (back b w m h M t)
    (source_pos b hw) (target_pos _ _ _ _) (Nat.lt_succ_self _)⟩

theorem pack_cost (a : WireRule (b+w) m t) (T : Clock.Plan) (M h : ℕ) (hw : 0 < w) :
    (pack a T M h hw).2.length ≤ 24*span w h M t+source b w+2*target b w m h :=
  (wireBridge_fee (forward a T M h) (back b w m h M t)
    (source_pos b hw) (target_pos _ _ _ _) (Nat.lt_succ_self _)).2

theorem pack_run {a : WireRule (b+w) m t} (T : Clock.Plan) (h : ℕ) (hw : 0 < w)
    {k : Bits w} {x : Bits b} {i : ℕ} (hi : i ≤ M) (hm : M < 2^w)
    (hk : ∀ j : Fin w, k j = i.testBit j.val)
    {arms : Bits m} (ha : a.Maps (join x k) arms)
    (hin : b+w ≤ (pack a T M h hw).1)
    (hout : target b w m h ≤ (pack a T M h hw).1) :
    run (pack a T M h hw).2 (ReachPad hin (ket (join x k))) =
      ReachPad hout (ket (encoded k x (Clock.row T i h) arms)) :=
  wireBridge_run (source_pos b hw) (target_pos _ _ _ _) (Nat.lt_succ_self _) hin hout
    (forward_maps T hi hm hk ha h) (back_maps M t k x _ arms)

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Main Swap Load Guard
section

/-! A binary test on the whole length header.  The input NAND
table does not need any specification at the zero word. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open Model SmallUniform
open NandCompiler (join zeros left right join_left join_right)
open SmallCycleControl (registers off Digit)
variable {n m h t M : ℕ} {v : ℕ → Bool}

def shift (h : ℕ) (s : Step) : Step := (s.1,s.2.1,h+s.2.2.1,h+s.2.2.2)

def align (h : ℕ) (r : ℕ → Step) (i : ℕ) := shift h (r i)

theorem align_live {r : ℕ → Step} (hr : Live n t r) (h : ℕ) :
    Live (h+n) t (align h r) := by
  intro i hi he
  obtain ⟨hx,hy⟩ := hr i hi he
  change h+(r i).2.2.1 < h+n+i ∧ h+(r i).2.2.2 < h+n+i
  omega

theorem align_run {r : ℕ → Step} (hr : Runs (h+n) t (align h r) v) :
    Runs n t r (fun i => v (h+i)) := by
  intro i hi
  change v (h+(n+i)) = _
  rw [← Nat.add_assoc]
  exact hr i hi

def work (h m t : ℕ) := t + 2 + (1+7*h) + 4*m

def count (h n t : ℕ) := h+n+t+2+(1+7*h)

def rows (h n t : ℕ) (r : ℕ → Step) (b : ℕ → ℕ) :=
  let a := h+n+t
  concatAt (t+2+(1+7*h))
    (concatAt (t+2) (concatAt t (align h r) firstPair)
      (compareRows (a+2) (fixedWord a 0) id))
    (moveRows (count h n t) (a+2+7*h) (fun i => h+b i) (fun _ => a))

def taps (h n t : ℕ) := joinAt h id (moved (count h n t))

theorem safe (r : WireRule n m t) (h : ℕ) :
    Live (h+n) (work h m t) (rows h n t r.rows r.taps) := by
  refine concat_safe (concat_safe (concat_safe (align_live r.live h) ?_) ?_) ?_
  · exact firstPair_safe _
  · rw [← Nat.add_assoc]
    exact compare_safe (fixedWord_safe _ _ _) (fun i hi => by change i < _; omega)
  · rw [← Nat.add_assoc (h+n) (t+2) (1+7*h),← Nat.add_assoc (h+n) t 2]
    apply move_safe
    · intro i hi
      have := r.before i hi
      change h+r.taps i < _
      omega
    · intro i _
      change h+n+t < _
      omega
    · omega

def guardRule (h : ℕ) (r : WireRule n m t) : WireRule (h+n) (h+m) (work h m t) :=
  ⟨rows h n t r.rows r.taps,taps h n t,safe r h,by
    refine join_safe (fun i hi => Nat.lt_of_lt_of_le hi (by omega)) ?_
    exact (moved_before _ _).weaken (by unfold count work; omega)⟩

theorem word {k : Digit M} (h : AtBits v 0 (off k)) :
    Encodes v (registers M) id k.val := by
  rw [off_bits] at h
  intro i hi
  have e := h ⟨i,hi⟩
  rw [Nat.zero_add] at e
  change v i = (BitVec.ofNat (registers M) k.val).toNat.testBit i at e
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (k.isLt.trans (digit_lt_pow M))] at e
  exact e

theorem apply_guard {k : Digit M} {r : WireRule n m t} {x : Bits n} {y : Bits m}
    (hr : 0 < k.val → r.Maps x y) (hz : k.val = 0 → y = zeros m) :
    (guardRule (registers M) r).Maps (join (off k) x) (join (off k) y) := by
  intro v hx hv
  let H := registers M
  let a := H+n+t
  obtain ⟨hk,hx⟩ := at_join.mp hx
  change Runs (H+n) (t+2+(1+7*H)+4*m) (rows H n t r.rows r.taps) v at hv
  obtain ⟨hf,hm⟩ := concat_run hv
  obtain ⟨he,hc⟩ := concat_run hf
  obtain ⟨hu,hs⟩ := concat_run he
  have hp := firstPair_run hs
  rw [← Nat.add_assoc] at hc
  rw [← Nat.add_assoc (H+n) (t+2) (1+7*H),← Nat.add_assoc (H+n) t 2] at hm
  have htest := compare_result hc (fixedWord_run hp 0 H) (word hk)
    (Nat.two_pow_pos _) (k.isLt.trans (digit_lt_pow M))
  refine Reads.joined (X:=id) (Y:=moved (count H n t)) ?_ ?_
  · intro i
    simpa only [Nat.zero_add,id] using hk i
  · intro i
    rw [move_action (n:=count H n t) hm i.val i.isLt,htest]
    by_cases hk' : 0 < k.val
    · rw [if_pos (decide_eq_true hk')]
      have hi : AtBits (fun j => v (H+j)) 0 x := by
        intro j
        simpa only [Nat.zero_add] using hx j
      exact hr hk' _ hi (align_run hu) i
    · rw [if_neg (by simp [hk']),hz (by omega)]
      exact hp.1

theorem vacuum (r : WireRule n m t) (M : ℕ) :
    (guardRule (registers M) r).Maps (join (off (0 : Fin (M+1))) (zeros n))
      (join (off (0 : Fin (M+1))) (zeros m)) :=
  apply_guard (fun h => (Nat.lt_irrefl 0 h).elim) (fun _ => rfl)

end FourierSchur.RegisterLoading.Guard

end
end

-- Circuit Printer Panel TM
section

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
def FieldFast (u : ℕ → Field) :=
  ∀ {j : ℕ → ℕ}, Fast j → Fast (fun q => u q (j q))
def WallsFast (Y : ℕ → ℕ → Walls) :=
  ∀ {i : ℕ → ℕ}, Fast i → TableBits (fun q => Y q (i q))
def ValuesFast (T : ℕ → ℕ → Values) :=
  ∀ {i : ℕ → ℕ}, Fast i → Clock.Indexed (fun q => T q (i q))
variable {n i w h r c M : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {u en : ℕ → Field}

theorem span_fast (hw : Fast w) (hh : Fast h) (hr : Fast r) :
    Fast (fun q => span (w q) (h q) (r q)) :=
  nplus (Clock.count_fast hw hh hr) (nplus (fast_const 1) (nprod (fast_const 3) hh))

theorem fee_fast (hw : Fast w) (hh : Fast h) (hM : Fast M) (hr : Fast r) :
    Fast (fun q => fee (w q) (h q) (M q) (r q)) :=
  nplus (Clock.count_fast hw (fast_const 1) hM)
    (nprod (span_fast hw hh hr) (nprod (fast_const 2) hM))

theorem base_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M)
    (hr : Fast r) (hi : Fast i) : Fast (fun q => base (n q) (w q) (h q) (M q) (r q) (i q)) :=
  nplus (nplus hn (Clock.count_fast hw (fast_const 1) hM)) (nprod (span_fast hw hh hr) hi)

theorem addr_fast (hn : Fast n) (hu : FieldFast u) : TableBits (fun q => addr (n q) (u q)) :=
  fun {_} hj => bitAddr_fast hn (hu hj)

theorem prior_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hi : Fast i)
    (hu : FieldFast u) : TableBits (fun q => prior (n q) (w q) (h q) (i q) (u q)) :=
  fun {_} hj => fast_if_eq (z:=0) hi (addr_fast hn hu hj)
    (Clock.word_fast hn hw hh (EffectiveLibraryBinary.nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem tick_fast {Y : ℕ → Walls} {T : ℕ → Values}
    (hn : Fast n) (hw : Fast w) (hh : Fast h) (hx : TableBits X)
    (hy : TableBits Y) (ht : Clock.Indexed T) (hu : FieldFast u) (hi : Fast i) :
    TableRows (fun q => tick (n q) (w q) (h q) (X q) (Y q) (T q) (u q) (i q)) := by
  have hs := Clock.start_fast hn hw hh hi
  have hg := Clock.gate_fast hn hw hh hi
  have ha : FieldFast (fun q => T q (i q)) := fun {_} hj => ht hi hj
  intro j hj
  exact concat_fast (nplus (fast_const 1) (nprod (fast_const 7) hw))
    (fun {_} hz => compare_fast hs (fixedWord_fast hn (hy hi)) hx hz)
    (muxRows_fast hg (nplus hs (nprod (fast_const 7) hw)) (addr_fast hn ha)
      (prior_fast hn hw hh hi hu)) hj

theorem lane_fast {Y : ℕ → Walls} {T : ℕ → Values}
    (hn : Fast n) (hw : Fast w) (hh : Fast h) (hr : Fast r) (hc : Fast c)
    (hx : TableBits X) (hy : TableBits Y) (ht : Clock.Indexed T) (hu : FieldFast u) :
    TableRows (fun q => lane (n q) (w q) (h q) (r q) (c q) (X q) (Y q) (T q) (u q)) := by
  have hj := Clock.count_fast hw hh hr
  intro i hi
  apply concat_fast hj _
    (muxRows_fast (nplus hn hj) hc (Clock.word_fast hn hw hh hr) (addr_fast hn hu)) hi
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro k hk
  apply tile_fast (Clock.fee_fast hw hh) hk
  intro a b ha hb
  exact tick_fast hn hw hh hx hy ht hu ha hb

variable {Y : ℕ → ℕ → Walls} {T : ℕ → ℕ → Values}

theorem gates_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M)
    (hr : Fast r) (hx : TableBits X) (hy : WallsFast Y) (ht : ValuesFast T)
    (he : FieldFast en) (hu : FieldFast u) :
    TableRows (fun q => gates (n q) (w q) (h q) (M q) (r q) (X q) (Y q) (T q) (en q) (u q)) := by
  have hd : Clock.Indexed (fun q i _ => en q i) := fun {_ _} hi _ => he hi
  have hf := Clock.word_fast hn hw (fast_const 1) hM (fast_const 0)
  intro i hi
  apply concat_fast (Clock.count_fast hw (fast_const 1) hM)
    (Clock.rows_fast hn hw (fast_const 1) hx hd) _ hi
  intro j hj
  apply tile_fast (span_fast hw hh hr) hj
  intro a b ha hb
  exact lane_fast (base_fast hn hw hh hM hr ha) hw hh hr hf hx (hy ha) (ht ha) hu hb

theorem taps_fast (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M) (hr : Fast r) :
    TableBits (fun q => taps (n q) (w q) (h q) (M q) (r q)) := by
  intro j hj
  exact muxWord_fast
    (nplus (base_fast hn hw hh hM hr (TMDiv.nat_div.comp (hj.pair hh)))
      (Clock.count_fast hw hh hr)) (TMDiv.nat_mod.comp (hj.pair hh))

theorem rule_printed (hn : Fast n) (hw : Fast w) (hh : Fast h) (hM : Fast M) (hr : Fast r)
    (hx : TableBits (fun z : ℕ => X z.unpair.1))
    (hy : WallsFast (fun z => Y z.unpair.1)) (ht : ValuesFast (fun z => T z.unpair.1))
    (he : FieldFast (fun z => en z.unpair.1)) (hu : FieldFast (fun z => u z.unpair.1))
    (ha : ∀ z, Accepts (n z) (w z) (X z)) :
    WireRule.Printed (fun q => rule (n q) (w q) (h q) (M q) (r q) (X q) (ha q)
      (Y q) (T q) (en q) (u q)) := by
  have f := TMPair.unpair.fst
  exact ⟨gates_fast (hn.comp f) (hw.comp f) (hh.comp f) (hM.comp f) (hr.comp f)
    hx hy ht he hu, taps_fast (hn.comp f) (hw.comp f) (hh.comp f) (hM.comp f) (hr.comp f)⟩

end FourierSchur.CircuitPrinter.Panel

end
end

-- Circuit Printer Prepare TM
section

/-! Uniform compilation of the in-place length-to-clock adapter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open Model Model.Generation EffectiveLibraryBits SmallUniform
open RegisterBus
open InteractionLayerNext (Printed)
open SmallEraseTM (parameters)
variable {M b w m h t : ℕ → ℕ}
    {A : ∀ q, WireRule (b q+w q) (m q) (t q)} {T : ℕ → Clock.Plan}

theorem side_fast {l : ℕ → ℕ} (hl : Fast l) : TableBits (fun z j => l z + j) :=
  fun {_} hj => nplus hl hj

theorem low_fast : TableBits (fun _ : ℕ => id) := fun {_} hj => hj

theorem forward_print (hb : Fast b) (hw : Fast w) (hm : Fast m) (hh : Fast h)
    (ht : Fast t) (hM : Fast M) (ha : WireRule.Printed A)
    (hT : Clock.Indexed (fun z => T z.unpair.1)) :
    WireRule.Printed (fun z => forward (A z) (T z) (M z) (h z)) := by
  have f := TMPair.unpair.fst
  have hj := nplus (nplus (hb.comp f) (hw.comp f)) (ht.comp f)
  constructor
  · intro i hi
    exact concat_fast (ht.comp f) ha.1
      (Clock.rows_fast hj (hw.comp f) (hh.comp f) (side_fast (hb.comp f)) hT) hi
  · intro i hi
    exact joinAt_fast (nplus (hw.comp f) (fast_const 1))
      (joinAt_fast (hw.comp f) (side_fast (hb.comp f)) (fun {_} _ => hj))
      (joinAt_fast (nplus (hh.comp f) (hm.comp f))
        (joinAt_fast (hh.comp f) (Clock.word_fast hj (hw.comp f) (hh.comp f) (hM.comp f))
          ha.2) low_fast) hi

theorem back_print (M t : ℕ → ℕ) (hb : Fast b) (hw : Fast w) (hm : Fast m) (hh : Fast h) :
    WireRule.Printed (fun z => back (b z) (w z) (m z) (h z) (M z) (t z)) := by
  have f := TMPair.unpair.fst
  exact ⟨firstPair_fast, joinAt_fast (hb.comp f)
    (side_fast ((nplus (nplus hw (fast_const 1)) (nplus hh hm)).comp f)) low_fast⟩

theorem pack_printed (hb : Fast b) (hw : Fast w) (hm : Fast m) (hh : Fast h)
    (ht : Fast t) (hM : Fast M) (ha : WireRule.Printed A)
    (hT : Clock.Indexed (fun z => T z.unpair.1)) (hp : ∀ z, 0 < w z) :
    Printed (fun z => pack (A z) (T z) (M z) (h z) (hp z)) := by
  have hi := nplus hb hw
  have ho := nplus (nplus hw (fast_const 1)) (nplus (nplus hh hm) hb)
  have hs := nplus ht (Clock.count_fast hw hh hM)
  have hg := nplus (nplus (nplus hi ho) hs) (fast_const 1)
  have hu := wireBridge_print (r:=fun z => forward (A z) (T z) (M z) (h z))
    (s:=fun z => back (b z) (w z) (m z) (h z) (M z) (t z))
    hi ho hs hg (forward_print hb hw hm hh ht hM ha hT) (back_print M t hb hw hm hh)
    (fun z => source_pos _ (hp z)) (fun z => target_pos _ _ _ _) (fun _ => Nat.lt_succ_self _)
  exact ⟨hg,hu,TMAdjoint.uniform_dagger hu⟩

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Circuit Printer Lane Budget
section

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
theorem pair_bound {L M b w n h : ℕ} (hl : 1 ≤ L) (hm : 1 ≤ M) (hb : b ≤ 2*M*L)
    (hw : w ≤ L) (hn : n+1 ≤ L) (hh : h ≤ 14*L) :
    let t := Panel.fee w 1 M n
    bank b (1+w) (2*M) h (2*M+1) t ≤ 16384*(M*(L*L)) ∧
      24*span (1+w) h (2*M+1) t+source b (1+w)+2*target b (1+w) (2*M) h ≤ 16384*(M*(L*L)) := by
  intro t
  have h1 := Nat.le_mul_of_pos_right M hl
  have h2 := Nat.le_mul_of_pos_left L hm
  have h3 : M*L ≤ M*(L*L) := Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left L hl)
  have h4 := Nat.le_mul_of_pos_left (L*L) hm
  have h5 := Nat.le_mul_of_pos_right L hl
  have h6 : Clock.fee w 1 ≤ 12*L := by unfold Clock.fee; omega
  have h7 : Clock.fee (1+w) h ≤ 60*L := by unfold Clock.fee; omega
  have h8 := Nat.mul_le_mul h6 (by omega : M+1 ≤ 2*M)
  rw [show 12*L*(2*M)=24*(M*L) by ring] at h8
  have h9 := Nat.mul_le_mul h7 (by omega : 2*M+1+1 ≤ 4*M)
  have ht := Nat.mul_le_mul h6 hn
  rw [show 60*L*(4*M)=240*(M*L) by ring] at h9
  rw [Nat.mul_assoc] at ht
  have hs : Panel.span w 1 n ≤ 18*(L*L) := by
    unfold Panel.span Clock.count
    omega
  have hu := Nat.mul_le_mul_right (2*M) hs
  rw [show 18*(L*L)*(2*M)=36*(M*(L*L)) by ring] at hu
  have he : span (1+w) h (2*M+1) t ≤ 320*(M*(L*L)) := by
    unfold span t Panel.fee Clock.count
    omega
  rw [Nat.mul_assoc] at hb
  unfold bank source target
  constructor <;> omega

theorem pair_budget {N M b w n h : ℕ}
    (a : WireRule (b+(1+w)) (2*M) (Panel.fee w 1 M n))
    (T : Clock.Plan)
    (hN : 4 ≤ N) (hm : 1 ≤ M) (hb : b ≤ 2*M*N^2)
    (hw : w ≤ N^2) (hn : n+1 ≤ N^2) (hh : h ≤ 14*N^2) :
    let p := pack a T (2*M+1) h (by omega)
    p.1 ≤ M*N^11 ∧ p.2.length ≤ M*N^11 := by
  intro p
  have he : 16384*(M*(N^2*N^2)) ≤ M*N^11 := by
    calc
      _ ≤ N^7*(M*(N^2*N^2)) := Nat.mul_le_mul_right _
        ((by decide : 16384 ≤ 4^7).trans (Nat.pow_le_pow_left hN _))
      _ = _ := by ring
  have hL : 1 ≤ N^2 := Nat.pow_pos (by omega)
  obtain ⟨ha,hc⟩ := pair_bound hL hm hb hw hn hh
  exact ⟨ha.trans he,(pack_cost a T (2*M+1) h (by omega)).trans (hc.trans he)⟩

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Circuit Printer Budget
section

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open RegisterBus
theorem bound {L M b w n h : ℕ} (hl : 1 ≤ L) (hm : 1 ≤ M) (hb : b ≤ 2*M*L)
    (hw : w ≤ L) (hn : n+1 ≤ L) (hh : h ≤ 14*L) :
    let t := Panel.fee w 1 M n
    bank b w (2*M) h M t ≤ 4096*(M*(L*L)) ∧
      24*span w h M t+source b w+2*target b w (2*M) h ≤ 4096*(M*(L*L)) := by
  intro t
  have h1 := Nat.le_mul_of_pos_right M hl
  have h2 := Nat.le_mul_of_pos_left L hm
  have h3 : M*L ≤ M*(L*L) := Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left L hl)
  have h4 := Nat.le_mul_of_pos_left (L*L) hm
  have h5 := Nat.le_mul_of_pos_right L hl
  have h6 : Clock.fee w 1 ≤ 12*L := by unfold Clock.fee; omega
  have h7 : Clock.fee w h ≤ 51*L := by unfold Clock.fee; omega
  have h8 := Nat.mul_le_mul h6 (by omega : M+1 ≤ 2*M)
  have h9 := Nat.mul_le_mul h7 (by omega : M+1 ≤ 2*M)
  have ht := Nat.mul_le_mul h6 hn
  rw [show 12*L*(2*M)=24*(M*L) by ring] at h8
  rw [show 51*L*(2*M)=102*(M*L) by ring] at h9
  rw [Nat.mul_assoc] at ht
  have hs : Panel.span w 1 n ≤ 18*(L*L) := by
    unfold Panel.span Clock.count
    omega
  have hu := Nat.mul_le_mul_right (2*M) hs
  rw [show 18*(L*L)*(2*M)=36*(M*(L*L)) by ring] at hu
  have he : span w h M t ≤ 166*(M*(L*L)) := by
    unfold span t Panel.fee Clock.count
    omega
  rw [Nat.mul_assoc] at hb
  unfold bank source target
  constructor <;> omega

theorem budget {N M b w n h : ℕ} (a : WireRule (b+w) (2*M) (Panel.fee w 1 M n))
    (T : Clock.Plan) (hp : 0 < w)
    (hN : 4 ≤ N) (hm : 1 ≤ M) (hb : b ≤ 2*M*N^2)
    (hw : w ≤ N^2) (hn : n+1 ≤ N^2) (hh : h ≤ 14*N^2) :
    (pack a T M h hp).1 ≤ M*N^10 ∧ (pack a T M h hp).2.length ≤ M*N^10 := by
  have he : 4096*(M*(N^2*N^2)) ≤ M*N^10 := by
    calc
      _ ≤ N^6*(M*(N^2*N^2)) := Nat.mul_le_mul_right _
        ((by decide : 4096 ≤ 4^6).trans (Nat.pow_le_pow_left hN _))
      _ = _ := by ring
  have hL : 1 ≤ N^2 := Nat.pow_pos (by omega)
  obtain ⟨ha,hc⟩ := bound hL hm hb hw hn hh
  exact ⟨ha.trans he,(pack_cost a T M h hp).trans (hc.trans he)⟩

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Main Swap Load Port
section

/-! Bidirectional length-preserving headers and clean NAND work.
No assumption is made about the tables at length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open Model SmallUniform
open InteractionLayerNext (Trace)
open InteractionLayerShare (Positive ordering)
open InteractionLayerCommonPhase (Arms)
open SmallCycleControl (registers off)
open RegisterBus (basisPort Outputs input bits)
open PrefixCoordinates (Sites)
open NandCompiler (join ket)
variable {n m t u M : ℕ}

def volume (M n m t u : ℕ) :=
  let h := registers M
  (h+n)+(h+m)+work h m t+work h n u+1

def fee (M n m t u : ℕ) := 256*(registers M+n+m+t+u)

theorem before (M n m t u : ℕ) :
    (registers M+n)+(registers M+m)+work (registers M) m t < volume M n m t u ∧
    (registers M+m)+(registers M+n)+work (registers M) n u < volume M n m t u := by
  dsimp [volume]
  omega

theorem nonempty (M n : ℕ) : 0 < registers M+n := by
  unfold registers
  omega

def build (M : ℕ) (r : WireRule n m t) (s : WireRule m n u) : Σ N, Circuit N :=
  let hw := before M n m t u
  let a := nonempty M n
  let b := nonempty M m
  ⟨volume M n m t u,frontBridge (show (registers M+n)+(registers M+m) ≤ volume M n m t u by omega)
    (wireGate (guardRule (registers M) r) a b hw.1)
    (wireGate (guardRule (registers M) s) b a hw.2)⟩

theorem price (M : ℕ) (r : WireRule n m t) (s : WireRule m n u) :
    (build M r s).1 ≤ fee M n m t u ∧ (build M r s).2.length ≤ fee M n m t u := by
  obtain ⟨h₁,h₂⟩ := before M n m t u
  let R := guardRule (registers M) r
  let S := guardRule (registers M) s
  have a := nonempty M n
  have b := nonempty M m
  have ha := (window_cost (ruleWin a b h₁) R.live R.before).2
  have hb := (window_cost (ruleWin b a h₂) S.live S.before).2
  dsimp only [build,wireGate]
  rw [bridge_length _ a]
  dsimp only [R,S] at ha hb
  have hp := nonempty M 0
  unfold fee
  constructor
  · dsimp only [volume,work]
    omega
  · unfold work at ha hb ⊢
    omega

theorem trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N d D : ℕ} {H : ℝ}
    (M : ℕ) (r : WireRule n m t) (s : WireRule m n u) :
    Trace V lib N M d D (fee M n m t u) H (build M r s) [] :=
  Trace.gates _ (price M r s).1 (price M r s).2

theorem effect {r : WireRule n m t} {s : WireRule m n u}
    {x : Bits (registers M+n)} {y : Bits (registers M+m)}
    (hl : registers M+n ≤ (build M r s).1) (hr : registers M+m ≤ (build M r s).1)
    (hf : (guardRule (registers M) r).Maps x y)
    (hg : (guardRule (registers M) s).Maps y x) :
    run (build M r s).2 (ReachPad hl (ket x)) = ReachPad hr (ket y) := by
  obtain ⟨h₁,h₂⟩ := before M n m t u
  let R := guardRule (registers M) r
  let S := guardRule (registers M) s
  have a := nonempty M n
  have b := nonempty M m
  exact clean_bridge (show (registers M+n)+(registers M+m) ≤ volume M n m t u by omega)
    a hl hr h₁.le h₂.le
    (window_transfer (ruleWin a b h₁) R.live R.before hf)
    (window_transfer (ruleWin b a h₂) S.live S.before hg)

theorem port {d : ℕ} {a : Arms M} {p : Positive M → Bits n} {f : Outputs M d m}
    {r : WireRule (RegisterBus.input n (2*M) d) m t} {s : WireRule m (RegisterBus.input n (2*M) d) u}
    (hr : ∀ k : Positive M, ∀ x : Sites M → Fin d,
      r.Maps (bits (p k) (a k) (x ∘ ordering M)) (f k x))
    (hs : ∀ k : Positive M, ∀ x : Sites M → Fin d,
      s.Maps (f k x) (bits (p k) (a k) (x ∘ ordering M))) :
    basisPort a p f (build M r s).2 := by
  have hw := (before M (RegisterBus.input n (2*M) d) m t u).1
  have hl : registers M+RegisterBus.input n (2*M) d ≤ volume M (RegisterBus.input n (2*M) d) m t u := by omega
  have hm : registers M+m ≤ volume M (RegisterBus.input n (2*M) d) m t u := by omega
  refine ⟨hl,hm,effect hl hm (vacuum r M) (vacuum s M),?_⟩
  intro k x
  have h : 0 < k.val.val := k.property
  exact effect hl hm (apply_guard (fun _ => hr k x) (fun h' => (h.ne' h').elim))
    (apply_guard (fun _ => hs k x) (fun h' => (h.ne' h').elim))

end FourierSchur.RegisterLoading.Guard

end
end

-- Circuit Printer Records
section

/-! Real clock-driven routing records. The same table printer supports
both four-field records and the one-bit view needed in the phase stage. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open ExactPanel InteractionLayerNext
open EffectiveLibraryBinary (nat_sub nat_lt)
open GridTensorCore (read)
open OriginalAlphabet.Hot (rows)
def east (M i : ℕ) := decide (M ≤ i)
def localX (M i : ℕ) := if i < M then i else i-M
def fences (M i : ℕ) := fence M (localX M i)
def head (M : ℕ) := Nat.clog 2 (2*M+1)
def info (M D i k : ℕ) :=
  eval M k (localX M i) (east M i) (Nat.clog 2 M) D
def window (M p : ℕ) (v : Code) : Field := fun j => atBit (head M) (p+j) v
def fields (M D p i : ℕ) : Values :=
  fun j => window M p (info M D i (fences M i j + 1))
def blank (M p : ℕ) := window M p (empty M)
def cost (M w h : ℕ) := fee w h M (Nat.clog 2 M)
def extract (n w M D p h : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X) (en : Field) :
    WireRule n (2*M*h) (cost M w h) :=
  rule n w h M (Nat.clog 2 M) X hx (fences M) (fields M D p) en (blank M p)
def bank (n w M D : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X) (en : Field) :=
  extract n w M D 0 (head M+3) X hx en
def sides (n w M D : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X) (en : Field) :=
  extract n w M D (head M+1) 1 X hx en

section
variable {M k x l n w d r : ℕ}
theorem stack_same (b : Bool) (hk : l ≤ k)
    (hp : ∀ e < r, fork x e < k → fork x e < l) (d : ℕ) :
    stack M l x b r d = stack M k x b r d := by
  induction r generalizing d with
  | zero => rfl
  | succ r ih =>
    have he : fork x r < l ↔ fork x r < k :=
      ⟨fun h => h.trans_le hk,hp r (Nat.lt_succ_self _)⟩
    have ht := ih (fun e h => hp _ (Nat.lt_succ_of_lt h))
    simp only [stack_more,he,ht]

theorem fields_eq (hk : k ≤ M) (D p i : ℕ) :
    choose k (fences M i) (fields M D p i) (blank M p) (Nat.clog 2 M+1) =
      window M p (info M D i k) := by
  apply fence_choose (x:=localX M i) hk _ (fun l => window M p (info M D i l))
  · intro hn
    simp [info,blank,eval,not_lt.mpr hn]
  · intro l hl hl' hp
    simp only [info,eval,if_pos hl,if_pos (hl.trans_le hl'),stack_same _ hl' hp]

theorem extract_run {X : ℕ → ℕ} (hx : Accepts n w X) {en : Field} {v : ℕ → Bool}
    {D p h : ℕ} (hk : k ≤ M) (hw : M < 2^w)
    (he : Encodes v w X k) (hr : Runs n (cost M w h) (extract n w M D p h X hx en).rows v) :
    Reads v (extract n w M D p h X hx en).taps
      ((read (rows (2*M) h)).symm (fun i =>
        bits h (window M p (if en k then info M D i.val k else empty M)))) := by
  have hy (i : ℕ) (_ : i < 2*M) (j : ℕ) (_ : j ≤ Nat.clog 2 M) :
      fences M i j < 2^w := (min_le_left M _).trans_lt hw
  have ht := rule_run (T:=fields M D p) (en:=en) (u:=blank M p) (h:=h)
    hx hk hw hy he hr
  by_cases ha : en k = true
  · simpa only [extract,cost,fields_eq hk,if_pos ha] using ht
  · simpa only [extract,cost,blank,if_neg ha] using ht

end
section
variable {M n w D i p h : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {en : ℕ → Field}

theorem localX_fast (hm : Fast M) (hi : Fast i) :
    Fast (fun q => localX (M q) (i q)) :=
  A2TM.choose (p:=fun q => i q < M q) (nat_lt.comp (hi.pair hm)) hi
    (nat_sub.comp (hi.pair hm))

theorem head_fast (hm : Fast M) : Fast (fun q => head (M q)) :=
  (bandLog_small (nplus (nprod (fast_const 2) hm) (fast_const 1))).binary

theorem fences_fast (hm : Fast M) : WallsFast (fun q => fences (M q)) :=
  fun {_} hi {_} hj => fence_fast hm (localX_fast hm hi) hj

theorem fields_fast (hm : Fast M) (hd : Fast D) (hp : Fast p) :
    ValuesFast (fun q => fields (M q) (D q) (p q)) := by
  intro i hi j k hj hk
  exact eval_fast hm (nplus (fences_fast hm hi hj) (fast_const 1))
    (localX_fast hm hi) (EffectiveLibraryBinary.nat_le.comp (hm.pair hi))
    (bandLog_small hm) hd (head_fast hm) (nplus hp hk)

theorem extract_printed (hn : Fast n) (hw : Fast w) (hm : Fast M) (hd : Fast D)
    (hp : Fast p) (hh : Fast h) (hx : TableBits (fun z : ℕ => X z.unpair.1))
    (he : FieldFast (fun z => en z.unpair.1)) (ha : ∀ z, Accepts (n z) (w z) (X z)) :
    WireRule.Printed (fun q => extract (n q) (w q) (M q) (D q) (p q) (h q)
      (X q) (ha q) (en q)) := by
  have f := TMPair.unpair.fst
  have hu : FieldFast (fun z : ℕ => blank (M z.unpair.1) (p z.unpair.1)) :=
    fun {_} hj => atBit_fast ((head_fast hm).comp f) (nplus (hp.comp f) hj)
      ((empty_fast hm).comp f)
  exact rule_printed hn hw hh hm (bandLog_small hm).binary hx
    (fences_fast (hm.comp f)) (fields_fast (hm.comp f) (hd.comp f) (hp.comp f))
    he hu ha

end
end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Bus Turn Pair
section

/-! The owner of a static rotation site is an explicit dyadic quotient.
Inactive arms receive disjoint singleton addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterLoading.TurnPair
open InteractionLayerAddress InteractionLayerEvolve
open InteractionLayerShare (ordering)
open PrefixCoordinates (Sites)
open InteractionLayerCommon (index)
open BitCircuit (code)
open CircuitPrinter.Panel (Field bits)
open scoped Classical
variable {M g : ℕ}

def pos (M i : ℕ) : ℕ := if i < M then i else i-M
def orient (M i : ℕ) := !decide (i < M)

theorem site (i : Fin (2*M)) :
    pos M i.val = (ordering M i).2.val ∧ orient M i.val = (ordering M i).1 := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (ordering M).symm.surjective i
  rw [InteractionLayerPanel.position,Equiv.apply_symm_apply]
  cases b <;> simp [pos,orient,j.isLt]

def hop (g j : ℕ) := if j < g+1 then j else 0

theorem hop_eq (g j : ℕ) : hop g j = (index g j).val := by
  unfold hop index
  split <;> rfl

def quotient (x p : ℕ) := x / 2^p
def good (x p : ℕ) := decide (quotient x p % 2 = 0) || decide (p = 0) || decide (x % 2 = 0)
def second (x p : ℕ) := decide (quotient x p % 2 = 1)

theorem picks (e : ℕ) (j : Fin (g+1)) (l : Fin (2^g)) (a : Sites M) :
    (pickSide e j l a false ↔ quotient (ix e a) j.val = 2*l.val) ∧
    (pickSide e j l a true ↔ (j.val = 0 ∨ ix e a % 2 = 0) ∧
      quotient (ix e a) j.val = 2*l.val+1) := by
  cases j using Fin.cases with
  | zero => simp [pickSide,quotient]
  | succ h => simp [pickSide,quotient,pow_succ',← Nat.div_div_eq_div_mul]

def hit (g x p : ℕ) (b a : Bool) :=
  decide (a = b) && decide (quotient x p / 2 < 2^g) && good x p

abbrev mask (M e : ℕ) (b : Bool) (j : Fin (g+1)) := staticMask M e b j

theorem covered (e : ℕ) (j : Fin (g+1)) (b : Bool) (a : Sites M) (l : Fin (2^g)) :
    a ∈ mask M e b j false l ∪ mask M e b j true l ↔
      hit g (ix e a) j.val b a.1 = true ∧ quotient (ix e a) j.val / 2 = l.val := by
  simp only [mask,staticMask,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    (picks e j l a).1,(picks e j l a).2,hit,good,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq]
  by_cases h : a.1 = b
  · simp only [h,true_and]
    omega
  simp [h]

theorem assigned (e : ℕ) (j : Fin (g+1)) (b : Bool) (a : Sites M) :
    (∃ l, a ∈ mask M e b j false l ∪ mask M e b j true l) ↔
      hit g (ix e a) j.val b a.1 = true := by
  constructor
  · rintro ⟨l,h⟩
    exact ((covered e j b a l).mp h).1
  · intro h
    have h' := h
    simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at h'
    have hl := h'.1.2
    exact ⟨⟨_,hl⟩,(covered e j b a _).mpr ⟨h,rfl⟩⟩

theorem assigned_right (e : ℕ) (j : Fin (g+1)) (b : Bool) (a : Sites M) :
    (∃ l, a ∈ mask M e b j true l) ↔
      hit g (ix e a) j.val b a.1 = true ∧ second (ix e a) j.val = true := by
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨(assigned e j b a).mp ⟨l,Finset.mem_union_right _ hl⟩,?_⟩
    have h := ((picks e j l a).2.mp (Finset.mem_filter.mp hl).2.2).2
    simp only [second,decide_eq_true_eq]
    omega
  · rintro ⟨h,hh⟩
    obtain ⟨l,hl⟩ := (assigned e j b a).mpr h
    rcases Finset.mem_union.mp hl with h₁|h₂
    · have hh' := (picks e j l a).1.mp (Finset.mem_filter.mp h₁).2.2
      simp only [second,decide_eq_true_eq] at hh
      omega
    exact ⟨l,h₂⟩

def raw (g x p i : ℕ) (b a : Bool) : ℕ × Bool :=
  if hit g x p b a then (quotient x p / 2,second x p) else (2^g+i,false)

def record (M g e j i : ℕ) (side : Bool) :=
  raw g (pos M i / 2^e) (hop g j) i side (orient M i)

def off (g i : ℕ) : ℕ × Bool := (2^g+i,false)

def shape (s : Fin (2^g+2*M)) (b : Bool) : ℕ × Bool := (s.val,b)

theorem shape_record (e j : ℕ) (b : Bool) (i : Fin (2*M)) :
    let l := index g j
    let P := mask M e b l false
    let Q := mask M e b l true
    shape (M:=M) (g:=g) (finSumFinEquiv (owner (ordering M) P Q i))
      (decide (∃ u, ordering M i ∈ Q u)) = record M g e j i.val b := by
  dsimp only
  rw [record,(site i).1,(site i).2,hop_eq]
  rw [← ix]
  unfold owner shape raw
  by_cases h : ∃ u, ordering M i ∈ mask M e b (index g j) false u ∪ mask M e b (index g j) true u
  · have hh := (assigned _ _ _ _).mp h
    have hv := ((covered _ _ _ _ _).mp h.choose_spec).2
    rw [dif_pos h,if_pos hh]
    refine Prod.ext hv.symm ?_
    simp [assigned_right,hh]
  · have hh := mt (assigned _ _ _ _).mpr h
    rw [dif_neg h,if_neg hh]
    refine Prod.ext rfl ?_
    simp [assigned_right,hh]

def word (w : ℕ) (t : ℕ × Bool) (i : ℕ) :=
  if i < w then t.1.testBit i else t.2

abbrev width (M g : ℕ) := Nat.clog 2 (2^g+2*M)

open SmallUniform InteractionLayerWindow
variable {v : ℕ → Bool} {X : ℕ → ℕ}

theorem encode (s : Fin (2^g+2*M)) (b : Bool) :
    Reads v X (bits (width M g+1) (word (width M g) (shape (M:=M) (g:=g) s b))) →
    Reads v X (code (RectMark.addr s,b)) := by
  intro h
  have hs : Reads v X (code s) := by
    intro i
    have he := h (Fin.castAdd 1 i)
    change v (X i.val) = (if i.val < width M g then s.val.testBit i.val else b) at he
    exact (he.trans (if_pos i.isLt)).trans (LabelRankBits.code_fin s i).symm
  have hb : Reads v (fun i => X (width M g+i)) (code b) := by
    intro i
    have he := h (Fin.natAdd (width M g) i)
    change v (X (width M g+i.val)) =
      (if width M g+i.val < width M g then s.val.testBit (width M g+i.val) else b) at he
    exact he.trans (if_neg (by omega))
  have hh := (addr_reads hs).paired hb
  rw [SortedJoin.width_word] at hh
  change Reads v (joinAt (width M g) X (fun i => X (width M g+i))) _ at hh
  have hl : joinAt (width M g) X (fun i => X (width M g+i)) = X := by
    funext i
    rw [joinAt]
    split
    · rfl
    · congr 1
      omega
  rw [hl] at hh
  exact hh

theorem live_word (e j : ℕ) (b : Bool) (i : Fin (2*M)) :
    Reads v X (bits (width M g+1) (word (width M g) (record M g e j i.val b))) →
    Reads v X (code (rotationKey (ordering M) (mask M e b (index g j) false)
        (mask M e b (index g j) true) i)) := by
  rw [← shape_record]
  exact encode (g:=g) (M:=M) _ _

theorem idle_word (i : Fin (2*M)) :
    Reads v X (bits (width M g+1) (word (width M g) (off g i.val))) →
    Reads v X (code (rotationKey (ordering M) (blankArm M (2^g)) (blankArm M (2^g)) i)) := by
  have h : ¬∃ l, ordering M i ∈ blankArm M (2^g) l ∪ blankArm M (2^g) l := by
    simp [blankArm]
  have h' : ¬∃ l, ordering M i ∈ blankArm M (2^g) l := by simp [blankArm]
  rw [rotationKey,owner,dif_neg h,decide_eq_false h']
  exact encode (M:=M) (g:=g) (finSumFinEquiv (.inr i)) false

def edge (M e i : ℕ) :=
  min M (max (pos M i) ((2*((pos M i / 2^e) / 2)+1)*2^e))

theorem edge_eq (e : ℕ) (i : Fin (2*M)) (k : Fin (M+1)) :
    edge M e i.val < k.val ↔ cutoff e (ordering M i) < k.val := by
  rw [edge,(site i).1,min_comm]
  exact boundary k (cutoff e (ordering M i))

end FourierSchur.RegisterLoading.TurnPair

end
end

-- Circuit Printer Charge
section

/-! Spending the length of the physical output on a local precision
index. All public requests are still purely binary. -/
set_option autoImplicit false
set_option maxHeartbeats 190000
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

open SmallUniform
def work (z : ℕ) := reqN (requestAt z)
def fallback := itemKey (request 0 0 0 0 0 0 0) 0 0 0 0 0
def clamp (f : ℕ → ℕ) (k z : ℕ) :=
  if f z.unpair.1 ≤ unaryValue z then z.unpair.1 else k
def funded := clamp work fallback
def extend (q : ℕ) := unaryIndex work q
theorem work_fast : Fast work := reqN_fast.comp requestAt_fast

theorem clamp_fast {f : ℕ → ℕ} (hf : Fast f) (k : ℕ) : Fast (clamp f k) := by
  have hx := TMPair.unpair.fst
  have hb := EffectiveLibraryBinary.nat_le.comp ((hf.comp hx).pair unaryValue_small.binary)
  exact A2TM.choose (p:=fun z : ℕ => f z.unpair.1 ≤ unaryValue z) hb hx (fast_const k)

theorem funded_fast : Fast funded := clamp_fast work_fast _

theorem clamp_small {f : ℕ → ℕ} (hf : Fast f) {k : ℕ} (hk : f k = 0) :
    Small (fun z => f (clamp f k z)) := by
  obtain ⟨P,hP⟩ := unaryValue_small.bound
  have h := hf.comp (clamp_fast hf k)
  refine EffectiveLibraryArithmetic.decode (EffectiveLibraryInteger.unsigned_iff.mpr h) P ?_
  intro z
  change f (clamp f k z) ≤ _
  unfold clamp
  split
  · exact le_trans (by assumption) (hP z)
  · rw [hk]; exact Nat.zero_le _

theorem funded_small : Small (fun z => reqN (requestAt (funded z))) :=
  clamp_small work_fast (k:=fallback) (by rw [work,fallback,requestAt_itemKey,reqN_request])

@[simp] theorem restore (q : ℕ) : funded (extend q) = q := by
  simp [funded,clamp,extend,unaryIndex_right,unaryIndex_left]

theorem unpad {U : ℕ → Σ n, Circuit n} (hu : Printed U)
    (hw : Fast (fun q => (U (extend q)).1))
    (hc : ∀ q, work q ≤ (U (extend q)).2.length) :
    Printed (fun q => U (extend q)) := by
  have ht := uniform_generated_index (f:=extend) hu.2.1 (unaryIndex_print work_fast hc)
  exact ⟨hw,ht,TMAdjoint.uniform_dagger ht⟩

namespace Prepare
theorem pack_floor {b w m h M t : ℕ} (a : WireRule (b+w) m t) (T : RegisterBus.Clock.Plan)
    (hw : 0 < w) : h ≤ (pack a T M h hw).2.length := by
  dsimp only [pack,wireBridge]
  rw [bridge_length _ (source_pos b hw)]
  unfold target
  omega

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Main Swap Load Print
section

/-! Binary row addresses for the guarded bidirectional circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open Model SmallUniform EffectiveLibraryBits A2TM
open InteractionLayerNext (Printed)
open SmallCycleControl (registers)
open SmallEraseTM (parameters)
variable {n m h t u M : ℕ → ℕ}

theorem header_fast (hM : Fast M) : Fast (fun z => registers (M z)) :=
  nplus (SmallEraseTM.bits_small.binary.comp hM) (fast_const 1)

theorem test_fast (hh : Fast h) : Fast (fun z => 1+7*h z) :=
  nplus (fast_const 1) (nprod (fast_const 7) hh)

theorem work_fast (hh : Fast h) (hm : Fast m) (ht : Fast t) :
    Fast (fun z => work (h z) (m z) (t z)) :=
  nplus (nplus (nplus ht (fast_const 2)) (test_fast hh)) (nprod (fast_const 4) hm)

theorem align_fast {r : ℕ → ℕ → Step} (hh : Fast h) (hr : TableRows r) :
    TableRows (fun q => align (h q) (r q)) := by
  intro i hi
  have a := hr hi
  exact a.fst.pair (a.snd.fst.pair ((nplus hh a.snd.snd.fst).pair (nplus hh a.snd.snd.snd)))

theorem rows_fast {r : ℕ → ℕ → Step} {b : ℕ → ℕ → ℕ}
    (hh : Fast h) (hn : Fast n) (ht : Fast t) (hr : TableRows r) (hb : TableBits b) :
    TableRows (fun q => rows (h q) (n q) (t q) (r q) (b q)) := by
  have ha := nplus (nplus hh hn) ht
  have h₁ := nplus ha (fast_const 2)
  have h₂ := nplus h₁ (test_fast hh)
  have h₃ := nplus h₁ (nprod (fast_const 7) hh)
  intro i hi
  refine concat_fast (nplus (nplus ht (fast_const 2)) (test_fast hh)) ?_ ?_ hi
  · intro j hj
    refine concat_fast (nplus ht (fast_const 2)) ?_ ?_ hj
    · intro k hk
      exact concat_fast ht (align_fast hh hr) firstPair_fast hk
    · intro k hk
      exact compare_fast h₁ (fixedWord_fast ha (fast_const 0)) (fun {_} h => h) hk
  · intro j hj
    exact move_fast h₂ h₃ (fun {_} h => nplus hh (hb h)) (fun {_} _ => ha) hj

theorem taps_fast (hh : Fast h) (hn : Fast n) (ht : Fast t) :
    TableBits (fun q => taps (h q) (n q) (t q)) :=
  joinAt_fast hh (fun {_} h => h) (fun {_} hi =>
    moved_fast (nplus (nplus (nplus (nplus hh hn) ht) (fast_const 2)) (test_fast hh)) hi)

variable {r : ∀ q, WireRule (n q) (m q) (t q)} {s : ∀ q, WireRule (m q) (n q) (u q)}

theorem guarded_printed (hh : Fast h) (hn : Fast n) (ht : Fast t)
    (hr : WireRule.Printed r) :
    WireRule.Printed (fun q => guardRule (h q) (r q)) := by
  have ha := hh.comp TMPair.unpair.fst
  have hb := hn.comp TMPair.unpair.fst
  have hc := ht.comp TMPair.unpair.fst
  exact ⟨rows_fast ha hb hc hr.1 hr.2,taps_fast ha hb hc⟩

theorem printed (hM : Fast M) (hn : Fast n) (hm : Fast m) (ht : Fast t) (hu : Fast u)
    (hr : WireRule.Printed r) (hs : WireRule.Printed s) :
    Printed (fun q => build (M q) (r q) (s q)) := by
  have h := header_fast hM
  have hl := nplus h hn
  have he := nplus h hm
  have hf := work_fast h hm ht
  have hg := work_fast h hn hu
  have hw := nplus (nplus (nplus (nplus hl he) hf) hg) (fast_const 1)
  have h₁ q := (before (M q) (n q) (m q) (t q) (u q)).1
  have h₂ q := (before (M q) (n q) (m q) (t q) (u q)).2
  have h₃ q := nonempty (M q) (n q)
  have h₄ q := nonempty (M q) (m q)
  have hp := uniform_frontBridge hw hl he (fun q => by have := h₁ q; dsimp [volume] at *; omega) h₃
    (wireGate_print hl he hf hw (guarded_printed h hn ht hr) h₃ h₄ h₁)
    (wireGate_print he hl hg hw (guarded_printed h hm hu hs) h₄ h₃ h₂)
  exact ⟨hw,hp,TMAdjoint.uniform_dagger hp⟩

end FourierSchur.RegisterLoading.Guard

end
end
