import Reference.PulseCircuits.RegisterLoadingPatch
import Reference.PulseCircuits.CircuitPrinterAssemble
import Reference.Synthesis.UniformSynthesis
import Reference.PulseCircuits.RegisterLoadingCut
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.CircuitAssembly.PhysicalIdle
import Reference.AlphabetCircuits.GridRequestTM
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.Interactions.NextTracePlan
import Reference.PulseCircuits.RetainedRegistersPath
import Reference.TensorPowers.ControlledTransform
import Reference.Interactions.LayoutReady
import Reference.Interactions.PriceChecked
import Reference.Interactions.LedgerChosen
import Reference.Gaussian.StatePreparation
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.RowOperations.RowCutBound

-- Register Loading Front TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => fee (M q) (p q) (d q) (m q)) := by sorry

theorem out_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m)
    (ht : Fast t) (hP : BinaryBank P) (hz : TableBits Z) :
    TableBits (fun q => out (n q) (M q) (p q) (d q) (m q) (t q) (P q) (Z q)) := by sorry

theorem rows_fast (hn : Fast n) (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m)
    (hP : BinaryBank P) (hw : BinaryBank W) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => rows (n q) (M q) (p q) (d q) (m q) (P q) (W q) (X q) (Y q)) := by sorry

end FourierSchur.RegisterLoading.Front

end
end

-- Main Swap Load Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Nat.clog 2 (6*M+1) + 2 ≤ H^2 := by sorry

structure Scale (M d p H : ℕ) : Prop where
  level : 4 ≤ H
  positive : 0 < M
  sites : Nat.clog 2 (6*M+1)+2 ≤ H^2
  alphabet : Nat.clog 2 (6*d+1)+2 ≤ H^2
  clock : p ≤ H^2

theorem Scale.bits (h : Scale M d p H) :
    registers M ≤ H^2 ∧ bandCount M ≤ H^2 ∧ QueryScan.bits (2*M) ≤ H^2 ∧
    QueryKey.bits d ≤ H^2 ∧ Nat.clog 2 (d+1) ≤ H^2 ∧ QueryKey.size (2*M) d ≤ 2*H^2 := by sorry

theorem lift_degree {c s t : ℕ} (hh : 4 ≤ H) (hc : c ≤ 4^s) :
    c*H^t ≤ H^(s+t) := by sorry

theorem Scale.sort_cost (h : Scale M d p H) :
    RegisterLoading.price M (extent M (2*p+4+QueryKey.bits d)) ≤ M*H^13 := by sorry

theorem Scale.tape (h : Scale M d p H) :
    timeline M p d ≤ M*H^20 := by sorry

theorem Scale.notice (h : Scale M d p H) :
    noticeCount (2*M) d ≤ M*H^7 := by sorry

theorem Scale.pass_cost (h : Scale M d p H) (hm : m ≤ Nat.clog 2 d) :
    Site.passFee (2*M) d m ≤ M*H^16 := by sorry

theorem Scale.front (h : Scale M d p H) (hm : m ≤ Nat.clog 2 d) :
    Front.fee M p d m ≤ M*H^22 := by sorry

theorem Scale.gates {n k t u s : ℕ} (h : Scale M d p H)
    (hs : 2 ≤ s) (hn : n ≤ M*H^s) (hk : k ≤ M*H^s) (ht : t ≤ M*H^s) (hu : u ≤ M*H^s) :
    fee M n k t u ≤ M*H^(6+s) := by sorry

end FourierSchur.RegisterLoading.Guard

end
end

-- Ordering Inverse Rule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (fun i => code (x (e i))))) := by sorry

theorem rule_encode (hm : 0 < M) (hd : 0 < d) (hm' : m ≤ Nat.clog 2 d)
    (e : Fin (2*M) ≃ Sites M) (hl : Level m rs) (hc : QueryCutLevelRows.Cuts rs)
    (s : Bool → ℝ) (tag : Bits t) (x : Sites M → Fin d) :
    let z := QueryKey.encode e rs m (x ∘ e)
    (rule p m t hm hd).Maps
      (rows₀ p (payload (cutBits p s e Prod.fst rs m z x)) (retag t M d (cutTag e z x tag))
        (orderedTable M (two (lowerSize d m) (upperSize d m))))
      (join tag ((GridTensorCore.read (Hot.rows (2*M) (Nat.clog 2 d))).symm
        (fun i => code (x (e i))))) := by sorry

theorem steps_bound (hm : 0 < M) (p d : ℕ) :
    steps M p d ≤ 2 + (2*M*(10000*QueryKey.size (2*M) d^3+2)+9*Rack.timeline M p d) := by sorry

section
open A2TM EffectiveLibraryBits
open InteractionLayerWindow (clog_fast keyBits_fast)
variable {M p d m t : ℕ → ℕ}

theorem steps_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun q => steps (M q) (p q) (d q)) := by sorry

theorem rule_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (ht : Fast t)
    (hM : ∀ q, 0 < M q) (hD : ∀ q, 0 < d q) :
    WireRule.Printed (fun q => rule (p q) (m q) (t q) (hM q) (hD q)) := by sorry

end

end FourierSchur.OrderingInverse.Back

end
end

-- Main Swap Turn Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Trace V lib N M d D (charge M p d g) δ (gates hM p d g e j c) [] := by sorry

variable {n a M p d g e j : ℕ → ℕ} {c : ℕ → Bool}

theorem cost_fast (hm : Fast M) (hg : Small g) :
    Fast (fun z => cost (M z) (g z)) := by sorry

theorem space_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) :
    Fast (fun z => space (M z) (p z) (d z)) := by sorry

theorem marks_fast (hn : Fast n) (hm : Fast M) (hg : Small g) :
    BinaryBank (fun z => bank (n z) (M z) (g z)) := by sorry

theorem steps_fast (hn : Fast n) (ha : Fast a) (hm : Fast M) (hg : Small g) (he : Small e)
    (hj : Fast j) (hc : Fast c) :
    TableRows (fun z => rows (n z) (a z) (M z) (g z) (e z) (j z) (c z)) := by sorry

theorem encode_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hg : Small g)
    (he : Small e) (hj : Fast j) (hc : Fast c) (hM : ∀ z, 0 < M z) :
    WireRule.Printed (fun q => encode (hM q) (p q) (d q) (g q) (e q) (j q) (c q)) := by sorry

theorem recover_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hg : Small g)
    (he : Small e) (hj : Fast j) (hc : Fast c) (hM : ∀ z, 0 < M z) :
    WireRule.Printed (fun q => recover (hM q) (p q) (d q) (g q) (e q) (j q) (c q)) := by sorry

theorem printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hg : Small g) (he : Small e)
    (hj : Fast j) (hc : Fast c) (hM : ∀ z, 0 < M z) :
    Printed (fun z => gates (hM z) (p z) (d z) (g z) (e z) (j z) (c z)) := by sorry

end FourierSchur.RegisterLoading.TurnPort

end
end

-- Register Loading Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem start (M p d : ℕ) : Accepts (size p M d) (Nat.clog 2 (M+1)) id := by sorry

def headTape (M p d D : ℕ) (on : Field) :=
  Panel.bank (size p M d) (Nat.clog 2 (M+1)) M D id (start M p d) on

def headBank (M p d D : ℕ) (on : Field) : DataBank := fun i j =>
  (headTape M p d D on).taps (j+(Panel.head M+3)*i)

theorem head_before (M p d D : ℕ) (on : Field) :
    Available (headEnd M p d) (2*M) (Site.head (2*M)+3) (headBank M p d D on) := by sorry

theorem head_read {v : ℕ → Bool} {k : Fin (M+1)}
    {f : Fin (2*M) → InteractionLayerRoute.Instruction (2*M)}
    (hk : Reads v id (code k)) (ha : Matches M D k.val on f)
    (hr : Runs (size p M d) (headFee M) (headTape M p d D on).rows v) (i : Fin (2*M)) :
    Reads v (headBank M p d D on i.val) (code (f i)) := by sorry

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
        (orderedTable M (two (lowerSize d m) (upperSize d m)))) := by sorry

end FourierSchur.RegisterLoading.Front

end
end

-- Main Swap Load Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    slab p M j i ≤ M*H^5 := by sorry

theorem used_bound (h : Scale M d p H) (hj : j ≤ d) :
    used p M j ≤ M*H^7 := by sorry

theorem two_bound (h : Scale M d p H) (hf : f ≤ d) (hg : g ≤ d) (n : ℕ) :
    InteractionLayerNext.Slot.span p n (orderedTable M (two f g)) ≤ M*H^7 + M*H^7 + n := by sorry

theorem header_bound (h : Scale M d p H) :
    keep p M ≤ M*H^4 ∧ size p M d ≤ M*H^4 := by sorry

end FourierSchur.RegisterLoading.Guard.Scale

end
end

-- Register Loading Forward TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem headFee_fast (hm : Fast M) : Fast (fun q => headFee (M q)) := by sorry

theorem steps_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    Fast (fun q => steps (M q) (p q) (d q) (m q)) := by sorry

theorem finish_fast (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) :
    Fast (fun q => finish (M q) (p q) (d q) (m q)) := by sorry

theorem head_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (hD : Fast D)
    (hen : FieldFast (fun z : ℕ => on z.unpair.1)) :
    WireRule.Printed (fun q => headTape (M q) (p q) (d q) (D q) (on q)) := by sorry

theorem rule_printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (hD : Fast D)
    (hen : FieldFast (fun z : ℕ => on z.unpair.1))
    (hM : ∀ q, 0 < M q) (h₀ : ∀ q, 0 < d q) :
    WireRule.Printed (fun q => rule (p q) (m q) (D q) (on q) (hM q) (h₀ q)) := by sorry

end FourierSchur.RegisterLoading.Front

end
end

-- Main Swap Turn Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    markCount m u ≤ markCount m v := by sorry

theorem Guard.Scale.scans (h : Scale M d p H) :
    2*M*(10000*QueryKey.size (2*M) d^3+2) ≤ M*H^16 := by sorry

namespace TurnPort

theorem word_bound (hm : 0 < M) (hg : g ≤ Nat.clog 2 M) (d : ℕ) :
    TurnPair.width M g ≤ QueryKey.keyBits (2*M) d := by sorry

theorem key_bound (h : Scale M d p H) (hg : g ≤ Nat.clog 2 M) :
    cost M g ≤ M*H^17 := by sorry

theorem bound (h : Scale M d p H) (hg : g ≤ Nat.clog 2 M) :
    charge M p d g ≤ M*H^40 := by sorry

end TurnPort
end FourierSchur.RegisterLoading

end
end

-- Register Loading Cut Bus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Trace V lib N M d D (charge M p d m) δ (gates p m k en hm hd) [] := by sorry

theorem carried (H : ℕ) (hm : 0 < M) (hd : 1 < d) (τ : ℝ)
    {rs : Strips M d} (ha : Panel.Assigned rs en i) :
    RegisterBus.basisPort (arms M (i/Nat.clog 2 d) en) (headerAt H en τ)
      (cutOutput H i en τ rs)
      (gates (Slot.bits H) (i%Nat.clog 2 d) (i/Nat.clog 2 d) en hm (by omega : 0 < d)).2 := by sorry

section
open A2TM EffectiveLibraryBits
variable {M d p m D : ℕ → ℕ} {en : ℕ → Panel.Field}
theorem printed (hm : Fast M) (hp : Fast p) (hd : Fast d) (he : Fast m) (hD : Fast D)
    (hen : Panel.FieldFast (fun z : ℕ => en z.unpair.1))
    (hM : ∀ q, 0 < M q) (h₀ : ∀ q, 0 < d q) :
    Printed (fun q => gates (p q) (m q) (D q) (en q) (hM q) (h₀ q)) := by sorry

end
end FourierSchur.RegisterLoading.Cut

end
end

-- Register Loading Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem side_read (b : Bool) : side (finTwoEquiv.symm b).val = b := by sorry

def sites (z : ℕ) := max 1 (reqM (requestAt z))
def width (z : ℕ) := max 1 (reqd (requestAt z))
theorem hs (z : ℕ) : 0 < sites z := by sorry

theorem hw (z : ℕ) : 0 < width z := by sorry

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
theorem sites_fast : Fast sites := by sorry

omit [Timing] in
theorem width_fast : Fast width := by sorry

theorem printed (L : ℕ) : Printed (loader L) := by sorry

variable {L N M d w D a b i j r c s : ℕ}

theorem at_key (L i j r c s : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 0 < d) :
    loader L (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then
        TurnPort.gates hM (Slot.bits (L*N)) d (min (group M d s) (Nat.clog 2 M))
          (min (stage M d s) (Nat.clog 2 M)) (digit M d s) (side (arm M d s))
      else Cut.gates (Slot.bits (L*N)) (cell M d s%Nat.clog 2 d) (cell M d s/Nat.clog 2 d)
          (active N M d r c s) hM hd := by sorry

theorem turns (L : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 ≤ d) :
    Guard.TurnRows (loader L) (L*N) N M d w D a b hd := by sorry

theorem splits (L : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 1 < d) :
    Guard.CutRows (loader L) (L*N) N M d w D a b := by sorry

end FourierSchur.RegisterLoading.Device

end
end

-- Main Swap Cut Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem setup (h : Scale M d p H) : Front.headFee M ≤ M*H^8 := by sorry

theorem size_bound (h : Scale M d p H) (hd : 0 < d) (m : ℕ) :
    Front.finish M p d m ≤ M*H^34 := by sorry

theorem bound (h : Scale M d p H) (hd : 0 < d) (hm : m ≤ Nat.clog 2 d) :
    charge M p d m ≤ M*H^40 := by sorry

end FourierSchur.RegisterLoading.Cut

end
end

-- Register Loading Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Guard.Scale M d (Slot.bits (multiplier r*N)) (multiplier r*N) := by sorry

variable [Timing] {w a b : ℕ}
open RegisterBus.Schedule (least active)

def price (M p d s : ℕ) :=
  if isTurn M d s then TurnPort.charge M p d (min (group M d s) (Nat.clog 2 M))
  else Cut.charge M p d (cell M d s % Nat.clog 2 d)

theorem charged (L i j r c s : ℕ) (hN : least ≤ N) (hM : 0 < M) (hd : 0 < d) :
    boundedAt (loader L) (itemKey (request N M d w D a b) i j r c s)
      (price M (Slot.bits (L*N)) d s) := by sorry

end FourierSchur.RegisterLoading.Device

end
end

-- Main Physical Tariff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (((M / D + 1)^3 * R : ℕ) : ℝ) ≤ max 1 ((M:ℝ)/D) ^ (3:ℝ) * (L:ℝ)^(2*t+3) := by sorry

theorem tariff {V : Machine} {t K L : ℕ} (h : hardware V t K)
    (hL : 2 ≤ L) (hK : K ≤ L^2) : LocalRates V t L 3 (2*t+3) := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    L ≤ N ∧ ((max 1 M : ℕ) : ℝ) ≤ Real.exp N ∧ (D:ℝ) ≤ Real.exp N := by sorry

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
    operative V t A C p L M d w D e h v := by sorry

theorem basis (hi : hardware V t K) (ht : 2 ≤ t) (A C p : ℝ) :
    ∃ (L₀ e : ℕ) (T : Machine), Fast (fun q => (T q).1) ∧ 0 < required A C p ∧
    ∀ L ≥ L₀, ∀ M d w D a b : ℕ, 0 < b →
      let h := -((a:ℝ)/b)
      Range C p L M d w D h →
      operative V t A C p L M d w D e h (T (request L M d w D a b)) := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Digital
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        Real.exp (-QueryPulseThreshold.callExponent target 1 10 * frequency A C p L) := by sorry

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
    Realized V t A C p L M d w D a hd := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Receive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PhysicalAction v M d w h η := by sorry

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
    Calls V lib H 0 d D G (0*L^e) δ ⟨(idle 0 d).1,inModel 0 d (idle 0 d)⟩ := by sorry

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
    Calls V lib H M d D G (M*L^e) δ (interpret T key) := by sorry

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
        Ready V lib H M D G rate δ ∧ Physical V lib H M d w D L G rate e A z δ (T key) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Main Physical Public Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      request (frequency A C p L) M d w D (L^⌈p⌉₊) a := by sorry

theorem public_printer (hT : Printed T) (A C p : ℝ) :
    Printed (fun q => complete T (externalKey A C p q)) := by sorry

theorem at_scale (hL : 4 ≤ L) (hf : stretchFactor A C p ≤ L)
    (hd : 1 ≤ d) (hj : d ≤ D) (hw : w ≤ D) (hm : M ≤ D^2)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) :
    let N := frequency A C p L
    L ≤ N ∧ N ≤ L^2 ∧ (M:ℝ) ≤ Real.exp N ∧ (D:ℝ) ≤ Real.exp N ∧
    0 < L^⌈p⌉₊ ∧ 4*((L^⌈p⌉₊ : ℕ):ℝ) ≤ (N:ℝ)^(⌈p⌉₊+1) ∧
    Real.exp (-3*N) ≤ Real.exp (-A*L) := by sorry

theorem control_bound (hL : 1 ≤ L) (j : Words a D L p) :
    (D:ℝ)*RetainedRegisters.magnitude (bits a D L p) j ≤ ((L^⌈p⌉₊:ℕ):ℝ) := by sorry

theorem public_error {c : Σ n, Circuit n} {x y : Space n} {δ ε : ℝ}
    (h : step c x y δ) (he : δ ≤ ε) : step c x y ε := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model QueryPhysical RetainedRegisters InteractionLayerNext
open TransformReduction (Machine)

theorem widen {V : Machine} {t K : ℕ} (hi : hardware V t K) (p : ℕ) :
    hardware V (max t p) (max K 1) := by sorry

def Coherent (V : Machine) (A C p : ℝ) (u L₀ t : ℕ) : Prop :=
  0 < rate A C p ∧ 0 < stretchFactor A C p ∧ ∀ L ≥ L₀, ∀ M d w D a : ℕ,
    ∀ hd : 1 ≤ d, d ≤ D → w ≤ D → M ≤ D^2 → (D:ℝ) ≤ Real.exp (C*L) → a ≤ L^u →
      Realized V t A C p L M d w D a hd

theorem family {V : Machine} {t K : ℕ} (hi : hardware V t K)
    (A C p : ℝ) (u : ℕ) :
    ∃ L₀ t' : ℕ, Coherent V A C p u L₀ t' := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Compiler
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Tables V (driver V B u t) Timing.power (sizeCost t) t (thresholdAt J) := by sorry

theorem installed_tables (hv : Printed V) (hp : Printed B) (ht : 10 ≤ t)
    (hb : loadAt B t J) :
    ∃ u, Good funded u ∧ Printed (driver V B u t) ∧
      Tables V (driver V B u t) Timing.power (sizeCost t) t (thresholdAt J) := by sorry

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Main Physical Claim
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    action (rest M d a) A p L M d w D a hd := by sorry

theorem enlarge_bill (h : Calls V lib N M d D G b δ c) (hB : b ≤ B) :
    Calls V lib N M d D G B δ c := by sorry

theorem public_size (hN : N ≤ L^2) (M y : ℕ) :
    M*N^(y+2) ≤ M*L^(2*(y+2)) := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    price M p d s ≤ M*H^40 := by sorry

variable [Timing]
theorem placed :
    loadAt (loader (multiplier Timing.power)) 40 minimum := by sorry

theorem ready : ∃ B : Family, Printed B ∧ loadAt B 40 (max 4 (Slot.bits 1)) := by sorry

end FourierSchur.RegisterLoading.Device

end
end

-- Main Physical Stock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (0 < M → Installed V lib N M D G ((M/D+1)^3 * R) δ) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Circuit Printer Planes Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Config V (loader 1) lib N M d w D α β G R t a δ := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Compiled
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
              ReachPad hn (register τ (by omega) x f)‖ ≤ Real.exp (-3*N) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Physical Ordered
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            step (Slot.undoCall c) v u (Real.exp (-3*N)) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∃ (U : Family) (t' e L₀ : ℕ), basis_change U V A C p u t' e L₀ := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Interaction Layer General Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Pointwise (CircuitPrinter.unit V A B t W z) x y δ := by sorry

theorem current_action (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t)
    (hd : 2 ≤ d) (hj : d ≤ D) (hw : w ≤ D)
    (ht : Turns B N M d w D a b (by omega)) (hc : Splits B N M d w D a b (by omega))
    (u : ℕ → ℝ) :
    Signal (CircuitPrinter.current V B u t) u N M d w D a b δ (by omega) := by sorry

def Loader (B : Family) (t K : ℕ) : Prop :=
  ∀ N ≥ K, ∀ M d w D a b : ℕ, ∀ hd : 2 ≤ d, 0 < M → M ≤ D^2 → w ≤ D → d ≤ D →
    QueryPulseThreshold.threshold target 1 10 ≤ N →
    (M:ℝ) ≤ Real.exp N → (d:ℝ) ≤ Real.exp N →
    (∀ i j r c s, boundedAt B (itemKey (request N M d w D a b) i j r c s) (M*N^t)) ∧
    Turns B N M d w D a b (by omega) ∧ Splits B N M d w D a b (by omega)

theorem connected (h : Loader B t K) : Load V B t K := by sorry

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
      (MainPhysical.interpret T q).2.length = (T q).2.length := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Main Physical Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Receipt V lib N M d D (peakSize M D G) c 0 g [K] l := by sorry

theorem all_slots (h : Billed (Extended (Legal V lib N M d D G δ)) c k ks) :
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (peakSize M D G) c k g ks l := by sorry

theorem actual_trace (h : Calls V lib N M d D G b δ v) (hw : v.1 ≤ a + b) :
    ∃ l, squares l ≤ b*G ∧
      Trace V lib N M d D (a+b+b*G) (peakSize M D G) v l ∧
      Trace V lib N M d D (a+b+b*G) (peakSize M D G) (Slot.undoCall v) l.reverse := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Dyadic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coverage of the signed dyadic convention in the public theorem.
The sign of h is fixed, so the first retained bit has weight one. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model RetainedRegisters

theorem append_fraction {a : ℕ} (x : Bits a) (b : Bool) :
    magnitude id (Fin.snoc x b : Bits (a+1)) =
    magnitude id x + (if b then ((2:ℝ)^a)⁻¹ else 0) := by sorry

theorem dyadic_word (a m : ℕ) (hm : m ≤ 2^a) :
    ∃ x : Bits (a+1), magnitude id x = (m:ℝ)/2^a := by sorry

theorem retained_dyadic {a m D L : ℕ} {p : ℝ} {h : ℝ}
    (repr : -h = (m:ℝ)/2^a) (lo : -1 ≤ h) (hi : h ≤ 0)
    (size : (D:ℝ)*|h| ≤ (L:ℝ)^p) :
    ∃ j : Words (a+1) D L p, -magnitude (bits (a+1) D L p) j = h := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Row Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Loader (loader 1) t (Slot.bits 1) := by sorry

def row_program (V T : Family) (t J e : ℕ) : Prop :=
  Printed T ∧ MainPhysical.Ordered V T t J e ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
  Layer61 V (MainPhysical.interpret T) t J e ∧
  Rows52 V (MainPhysical.interpret T) t J e ∧
  ∀ q, (MainPhysical.interpret T q).1 = (T q).1 ∧
    (MainPhysical.interpret T q).2.length = (T q).2.length

theorem row_printer {V : Family} {t : ℕ} (hv : Printed V) (ht : 40 ≤ t) :
    ∃ (T : Family) (J e : ℕ), row_program V T t J e := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Expanded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    physical U V A C p t e L M d w D a hd := by sorry

def recorded (U V : Family) (A C p : ℝ) (u t e L₀ : ℕ) : Prop :=
  Printed U ∧ Printed V ∧ 0 < rate A C p ∧ 0 < stretchFactor A C p ∧
    ∀ L ≥ L₀, ∀ M d w D a : ℕ, ∀ hd : 1 ≤ d,
      d ≤ D → w ≤ D → M ≤ D^2 → (D:ℝ) ≤ Real.exp (C*L) → a ≤ L^u →
      physical U V A C p t e L M d w D a hd

theorem record_change (h : basis_change U V A C p u t e L₀) :
    recorded U V A C p u t e (max L₀ (max 4 (stretchFactor A C p))) := by sorry

end FourierSchur.MainPhysical.Digital

end
end

-- Pulse Slot Bank Join Costs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    i * Real.exp (-(A+6)*L) ≤ Real.exp (-A*L) := by sorry

def programCap (M L r t : ℕ) (A : ℝ) := M * L^(pulseDegree (A+4+6) 1 r + 4*t + 21)

theorem program_limits (M L r t : ℕ) (A : ℝ) (hi : i ≤ L^3) :
    i * cap M L r t (A+4) 1 ≤ programCap M L r t A := by sorry

end FourierSchur.QuerySegmentsBudget

end
end

-- Pulse Slot Bank Join Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          (fun i => pack P (data h (x i))) 0 (Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsTargets

end
end

-- Pulse Slot Bank Join Decorate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ys.map Layer.T = ts ∧ ∀ y ∈ ys, Checked P X L p r A C y := by sorry

theorem controlled_checked (hL : 4 ≤ L) (xs : List I) (T : J → O k d)
    (ht : ∀ j, ∃ Ws, List.Forall₂ (fun i W => Works w L p r (A+1) C (stage i) W ∧
      extra i W) xs Ws ∧ Ws.reverse.prod = T j) :
    ∃ ys : List (Layer J k d w (bits L p r A C)), List.Forall₂ (BuiltOn stage extra) xs ys ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧ ∀ j, total ys j = T j := by sorry

end FourierSchur.QueryNarrow

end
end

-- Pulse Slot Bank Join Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by sorry

end FourierSchur.QueryNarrow

end
end

-- Pulse Slot Bank Join Paid Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            (cap M L r t A C) (cap M L r t A C) (peak M D G) (Real.exp (-A*L)) := by sorry

end FourierSchur.QuerySegmentsLayer

end
end

-- Pulse Slot Bank Join Paid Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
            (l.length * Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsSession

end
end

-- Pulse Slot Bank Join Paid Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          (programCap M L r t A) (programCap M L r t A) (peak M D G) (Real.exp (-A*L))) := by sorry

end FourierSchur.QuerySegmentsSession

end
end
