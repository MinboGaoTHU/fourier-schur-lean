import Reference.RowOperations.RowRecursionPrintJoin
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Uniformity.Program
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Recursion.RecursionNodeBatch
import Reference.PulseGeneration.Flag
import Reference.Interactions.WindowMarks
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.LinkPlan
import Reference.Recursion.RecursionNodeTreeCost

-- Row Extension Stop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical cut in the extension circuit just after testing overflow.
The suffix preserves every overflow vector at this cut, including
coherent, unnormalised vectors. The adjoint restores the same vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model NandCompiler Control ShuffleLift QueryPhysical RowRecursionLedger
open RowRecursion (flagged region ideal liftWords Upper branchBits rawBits)
open RowCut (Words)
open AppendInsert (Source)
variable {M r d h w v n m : ℕ} {t G P δ ε : ℝ} {lib : Library}
  {l l₁ l₂ : List ℕ} {hd : 1 ≤ d}

def Cut (lib : Library) (M r d : ℕ) (hd : 1 ≤ d) (l₁ l : List ℕ)
    {N : ℕ} (c : Circuit N) (j : ℕ) : Prop :=
  ∃ p u : Circuit N, ∃ i k : ℕ, ∃ l₂,
    c = p++u ∧ j = i+k ∧ l = l₁++l₂ ∧
    Billed (Extended lib) p i l₁ ∧ Billed (Extended (Under lib)) u k l₂ ∧
    Billed (Extended (Under lib)) (dagger u) k l₂.reverse ∧
    ∃ K : ℕ, ∃ hx : region M d ≤ K, ∃ hK : K+1 ≤ N, ∃ hp : flagged M d ≤ N,
      ∀ z : Words (Upper M r d),
        let a := ReachPad hp (liftWords (fun i => branchBits hd i true) z)
        let b := ReachPad hK (slot (flat K 1) (fun _ => true) (ReachPad hx (liftWords (rawBits hd) z)))
        run u a = b ∧ run (dagger u) b = a

def WithCut (lib : Library) (hd : 1 ≤ d)
    (x : Words (Source M r d h w) → Space n) (y : Words (Source M r d h w) → Space m)
    (G δ : ℝ) (l₁ l : List ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ j : ℕ,
    (j:ℝ) ≤ G ∧ Billed (Extended (Under lib)) c j l ∧ Cut lib M r d hd l₁ l c j ∧
    ∀ ψ, ‖run c (ReachPad hn (x ψ)) - ReachPad hm (y ψ)‖ ≤ δ * ‖ψ‖

theorem splice {x : Words (Source M r d h w) → Space n}
    {y : Words (Source M r d h w) → Space m}
    (s : Step lib (fun ψ => ‖ψ‖) x (ideal hd t v) G δ l₁)
    (q : Guarded (Under lib) hd t v y P ε l₂) :
    WithCut lib hd x y (G+P) (δ+ε) l₁ (l₁++l₂) := by sorry

open RowRecursion (entry entry_norm exit_norm grouped)
open RowHalvingScale (Extend)
open RectShift (front)

def Stopped (lib : Library) (M r d h w : ℕ)
    (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h)) (hd : 1 ≤ d) (G δ : ℝ) (l₁ l : List ℕ) : Prop :=
  let x := fun q : Source M r d h w => front (AppendPort.lower r d h q)
    (RectEncoder.output hu (AppendPort.label (AppendInsert.restrict r d h q)))
  let y := fun q : Source M r d h w => RectEncoder.output hs (AppendPort.label q)
  ∃ N, ∃ hn : _ ≤ N, ∃ hm : _ ≤ N, ∃ c : Circuit N, ∃ j : ℕ, (j:ℝ) ≤ G ∧
    Billed (Extended (Under lib)) c j l ∧ Billed (Extended (Under lib)) (dagger c) j l.reverse ∧
    Cut lib M r d hd l₁ l c j ∧
    ∀ {I : Type} [Fintype I] (f : I → Source M r d h w) (a : I → ℂ),
      let p := ∑ i, a i • x (f i)
      let q := ∑ i, a i • y (f i)
      ‖p‖ = ‖q‖ ∧
      ‖run c (ReachPad hn p) - ReachPad hm q‖ ≤ δ*‖p‖ ∧
      ‖run (dagger c) (ReachPad hm q) - ReachPad hn p‖ ≤ δ*‖q‖

theorem stop {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (he : WithCut lib (by omega : 1 ≤ d) (entry hu)
      (fun ψ : Words (Source M r d h w) => ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x))
      G δ l₁ l) (hδ : δ ≤ ε) :
    Stopped lib M r d h w hu hs (by omega) G ε l₁ l := by sorry

theorem Stopped.extend {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (a : Stopped lib M r d h w hu hs hd G ε l₁ l) :
    Extend (Under lib) M r d h w hu hs G ε l := by sorry

end FourierSchur.RowExtension

end
end

-- Permutation Network Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, final inverse extension. The two supplied Fourier
subcircuits retain their own transcripts. This uses the controlled
suffix, and the two Fourier error budgets are exp(-(A+2)L)/80. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open RowHalvingPaid (Compiled allot nested last weaken)
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open RowRecursionLedger (Fourier triple Encoder)
open RowHalving (loss)
open QueryPhysical (Library)

theorem guarded_end (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℝ}, 0 ≤ A → ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      Extend (RowRecursionLedger.Under lib) M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingScale.endPrice L M r v (fun _ => Q) g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Row Recursion Ledger Stage Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed clock/split and comparator gate lists appear at
identified locations in the physical prefix. The same lists, in
reverse order, act on every output superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5700
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler BitCircuit
open RowRecursionPrint
open AppendInsert (Source)
open RowCut (Words)
open RowRecursion (rawBits input tested splitPrice region)
open RowRecursionLength (unclocked)
open SmallUniform (widen widen_run widen_length)
variable {M r d h w N : ℕ} {t : ℝ}

theorem transmit (hd : 2 ≤ d) (ht : 0 < t) {x : incoming M r d ≤ N}
    {y : region M d ≤ N} {c : Circuit N}
    (hc : ∀ i : Basis M r d h w, run c (ReachPad x (ket (code (old hd (index i))))) =
      ReachPad y (ket (rawBits (d:=d) (by omega) (index i)))) (ψ : Words (Source M r d h w)) :
    run c (ReachPad x (unclocked (by omega) t ψ)) = ReachPad y (input (by omega) t ψ) := by sorry

theorem locations (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (ht : 0 < t) (h w v : ℕ) :
    ∃ N, ∃ hx : incoming M r d ≤ N, ∃ hp : RowRecursionPrint.Stage.room M ≤ N,
    ∃ ho : room M d ≤ N, ∃ a b : Circuit N,
      let y := (flag_le M d).trans ho
      let c := a ++ widen hp (RowRecursionPrint.Stage.gates hm d) ++ b ++
        widen ho (circuit M d (d*v))
      c.length ≤ splitPrice M ∧ (dagger c).length ≤ splitPrice M ∧
      ∀ ψ : Words (Source M r d h w),
        let x := ReachPad hx (unclocked (by omega) t ψ)
        let z := ReachPad y (tested (by omega) t v ψ)
        run c x = z ∧ run (dagger c) z = x := by sorry

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Small Uniform Chronology Skip Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact identity on unused lengths and unchanged norm error on the selected length -/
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

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {ha : w≤V} {hn : n≤V} {x y : Space n} {U : Circuit V}

theorem routedTag_skip {j : ℕ} (hu : quiet U) (hj : j≠k)
    (hx : taggedAt ha hn j k x) :
    run (routedTag ha k U) (ReachPad (room_data hn w) x) = ReachPad (room_data hn w) x := by sorry

theorem routedTag_apply (hu : quiet U) (hx : taggedAt ha hn k k x) (hy : taggedAt ha hn k k y) :
    ‖run (routedTag ha k U) (ReachPad (room_data hn w) x) - ReachPad (room_data hn w) y‖ =
      ‖run U (ReachPad hn x) - ReachPad hn y‖ := by sorry

theorem widen_error {c : Circuit m} (h : m≤V) (hx : n≤m) (hn' : n≤V) (x y : Space n) :
    ‖run (widen h c) (ReachPad hn' x) - ReachPad hn' y‖ =
      ‖run c (ReachPad hx x)-ReachPad hx y‖ := by sorry

theorem poly_nondec {x y : ℕ} (h : x≤y) : SmallCost.poly x ≤ SmallCost.poly y := by sorry

theorem allot_nondec (h : k≤n) (D : ℕ) : allot k D ≤ allot n D := by sorry

theorem splitRoom_nondec (h : k≤n) : splitRoom k ≤ splitRoom n := by sorry

theorem frameWidth_mono (hk : 2≤k) (h : k≤n) (D : ℕ) :
    frameWidth n (request k D) ≤ frameWidth n (request n D) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Convert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Forward and inverse tap lists for both the upper and residual words.
The two maps are inverse on all valid padded words, including the empty word. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrint.Split (digitWidth)
open RowRecursionSplit (Coded Rotate source target original small residualLength)
open AppendRoute (Reg)
open NandCompiler (ket)
open scoped Classical
variable {M n r d : ℕ}

def upRule (M n r d : ℕ) :=
  rule M n (2*M+1) le_rfl false r (shift (digitWidth M) (d+1) 0)
    (shift (digitWidth M) 1 r)
def downRule (hn : n ≤ 2*M+1) (r d : ℕ) :=
  rule M (2*M+1) n hn true d (shift (digitWidth M) 0 (d+1))
    (shift (digitWidth M) r 1)

theorem up_run {k : Fin (M+1)} {x : Fin M → Fin n} {y : Reg M}
    (hn : n ≤ 2*M+1) (hu : r+d ≤ 2*M) (h : Coded r d k x y) :
    (upRule M n r d).Maps (packet k x) (packet k y) := by sorry

theorem down_run {k : Fin (M+1)} {x : Fin M → Fin n} {y : Reg M}
    (hn : n ≤ 2*M+1) (hu : r+d ≤ 2*M) (hl : n ≤ r+d) (h : Coded r d k x y) :
    (downRule hn r d).Maps (packet k y) (packet k x) := by sorry

def space (M n : ℕ) := span M n+span M (2*M+1)+amount M+1
def cost (M n : ℕ) := 24*amount M+span M n+2*span M (2*M+1)
theorem first (M n : ℕ) : span M n ≤ space M n := by sorry

theorem second (M n : ℕ) : span M (2*M+1) ≤ space M n := by sorry

theorem positive (hm : 1 ≤ M) (n : ℕ) : 0 < span M n := by sorry

def converter (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (r d : ℕ) : Circuit (space M n) :=
  wireBridge (upRule M n r d) (downRule hn r d) (positive hm _) (positive hm _)
    (Nat.lt_succ_self _)

theorem silent (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (r d : ℕ) : quiet (converter hm hn r d) := by sorry

theorem length (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (r d : ℕ) :
    1 ≤ (converter hm hn r d).length ∧ (converter hm hn r d).length ≤ cost M n := by sorry

theorem convert (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (hu : r+d ≤ 2*M) (hl : n ≤ r+d)
    {k : Fin (M+1)} {x : Fin M → Fin n} {y : Reg M} (h : Coded r d k x y) :
    let a := ReachPad (first M n) (ket (packet k x))
    let b := ReachPad (second M n) (ket (packet k y))
    let c := converter hm hn r d
    run c a = b ∧ run (dagger c) b = a := by sorry

theorem restore (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (z : RowRecursionSplit.Input M r d) :
    let a := ReachPad (first M (r+d)) (ket (packet z.1 (source hd z).2))
    let b := ReachPad (second M (r+d)) (ket (packet z.1 (original z)))
    let c := converter hm (hn.trans (Nat.le_succ _)) r d
    run c a = b ∧ run (dagger c) b = a := by sorry

theorem residual (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (z : RowRecursionSplit.Input M r d) :
    let a := ReachPad (first M d) (ket (packet (residualLength z) (target hd z).2.2))
    let b := ReachPad (second M d) (ket (packet (residualLength z) (small z)))
    let c := converter hm (show d ≤ 2*M+1 by omega) 0 d
    run (dagger c) b = a ∧ run c a = b := by sorry

section
variable {L N R D : ℕ → ℕ}

theorem wide_fast (hl : Fast L) : Fast (fun q => 2*L q+1) := by sorry

theorem space_fast (hl : Fast L) (hn : Fast N) : Fast (fun q => space (L q) (N q)) := by sorry

theorem converter_print (hl : Fast L) (hn : Fast N) (hr : Fast R) (hd : Fast D)
    (h : ∀ q, 1 ≤ L q) (h' : ∀ q, N q ≤ 2*L q+1) :
    Uniform parameters (fun q => space (L q) (N q))
      (fun q => converter (h q) (h' q) (R q) (D q)) := by sorry

end

end FourierSchur.RowExtensionPrinter

end
end

-- Row Encoding Slack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Assembly of a single gate sequence, retaining charges through
initialization, serial halving and inverse extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open RowHalvingScale
open InitLaunch (Domain)
open InitSchedule (size precision fits)
open InitCapacity (factor)
open HalfPhysical (state)
open RowHalving (permutation charge prefixPrice loss)
open QueryPhysical (Library)
variable {M v u r d B h : ℕ} {A C L g δ : ℝ} {lib : Library} {l : List ℕ}

theorem with_slack (lib : Library) (hu : 2 ≤ u) (hm : u ≤ M) (hb : 16 ≤ B) (hbu : B ≤ u)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 16*(factor A C+1) ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let Δ := Encoding.up u B
    let a := u + Δ
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size a j)) ∧ fits M q (size a J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A C * L ∧ size a J + M ≤ 2^b ∧
      ∃ hcut : u = (u-2*Δ) + 2*Δ,
      ∀ (G H : ℕ → ℝ) (U V : ℕ → List ℕ) (g : ℝ) (l : List ℕ),
      Receipts lib U V M v B a (A+1) L G H J (by unfold a; omega) →
      Extend lib M (u-2*Δ) (2*Δ) Δ v (by omega) (by omega)
        g (Real.exp (-((A+1+1)*L)) + loss (A+1) L) l →
      Trace lib (fun x : Domain M u v => InitWires.src x.val) (permutation hu)
        (charge M b J u A C L G H g) (Real.exp (-A*L)) (history U V J ++ l.reverse) := by sorry

end FourierSchur.RowEncoding

namespace FourierSchur.RowEncoding
open RowHalvingPaid (Compiled allot nested last)
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open RowRecursionLedger (Fourier triple Encoder)
open RowHalving (loss)
open QueryPhysical (Library)

theorem linear_end (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℝ}, 0 ≤ A → ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (tolerance A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      Extend lib M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (tolerance A L + loss (A+1) L) (nested L M r v T l l') ∧
      Extend (RowRecursionLedger.Under lib) M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (endPrice L M r v (fun _ => Q) g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by sorry

end FourierSchur.RowEncoding

namespace FourierSchur.RowEncoding
open RowHalvingScale
open RowHalvingPaid (Compiled upper lower time)
open InitSchedule (size)
open RowHalving (loss)
open QueryPhysical (Library)
open RowRecursionPrice (delta)
variable {L M r v J Q F : ℕ} {A H : ℝ} {lib : Library} {T : Call → List ℕ}

theorem paired (h : Input L M r v)
    (hs : Compiled lib L M r v J Q F H (tolerance A L) T) :
    Receipts lib (RowHalvingPaid.upper L M r v T) (lower L M r v T) M v (L^5)
      (base L r) (A+1) L (fun _ => Q) (fun _ => Q) J
      (le_trans (data h).2.2.1 (Nat.le_add_right ..)) := by sorry

end FourierSchur.RowEncoding

/-! Two choices of terminal, including the full overflow control.
The charged controlled bound in the public `bill` remains valid. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RowHalvingScale
open RowHalvingPaid (allot Compiled nested upper lower fullbook)
open RowHalvingPrint (explicitJ explicitJ_eq)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier)
open InitCapacity (factor)
open InitSchedule (size fits precision)

theorem paid_cost_le (L M r v J b Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ)
    (hg : 0 ≤ g) (hg' : 0 ≤ g') :
    RowHalvingPaid.cost L M r v J b Q A B g g' K C e c ≤
      cost L M r v J b A B (fun _ => Q) g g' |K| |C| e c := by sorry

theorem nonneg {lib : Library} {n v : ℕ} {g η : ℝ} {l : List ℕ}
    (hf : Fourier lib n v g η l) : 0 ≤ g := by sorry

def raise (stop : Bool) (lib : Library) : Library :=
  if stop then RowRecursionLedger.Under lib else lib

theorem liftF (stop : Bool) {lib : Library} {m W : ℕ} {g δ : ℝ} {l : List ℕ}
    (h : Fourier lib m W g δ l) : Fourier (raise stop lib) m W g δ l := by sorry

theorem liftS (stop : Bool) {lib : Library} {M d v : ℕ} {hd : 1 ≤ d} {t g δ : ℝ} {l : List ℕ}
    (h : Shift lib M d v hd t g δ l) : Shift (raise stop lib) M d v hd t g δ l := by sorry

theorem perm_uniform (stop : Bool) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v : ℕ},
    ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) →
    16*(factor A 2 + 1) ≤ (L:ℝ) → 850+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let q := precision A L
    ∃ b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a) ∧
      ∀ {Q F : ℕ} {H g g' : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      Compiled lib L M r v J Q F H (tolerance A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      V (raise stop lib) M r v (data h).2.2.1 (cost L M r v J b A 2 (fun _ => Q) g g' K C e c)
        (Real.exp (-(A:ℝ)*L)) (fullbook L M r v J T l l') := by sorry

end FourierSchur.RowEncoding

end
end
end

-- Row Extension Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Per-occurrence prices for whole subroutines. A key denotes an
actual circuit rather than a tensor dimension. Prefix calls retain
their original price when the suffix is controlled. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical RowRecursionLedger
variable {lib : Library} {g : ℕ → ℝ} {n j M r d : ℕ} {c : Circuit n}
  {hd : 1 ≤ d} {l s t : List ℕ}

def Fits (lib : Library) (g : ℕ → ℝ) : Prop :=
  ∀ n i c, lib n i c → (c.length:ℝ) ≤ g i

theorem Fits.extended (p : Fits lib g) : Fits (Extended lib) g := by sorry

theorem Fits.under (p : Fits lib g) : Fits (Under lib) (fun i => 22*g i) := by sorry

theorem Fits.billed (p : Fits lib g) (b : Billed lib c j l) :
    (c.length:ℝ) ≤ j + (l.map g).sum := by sorry

theorem scaled_sum (g : ℕ → ℝ) (t : List ℕ) :
    (t.map (fun i => 22*g i)).sum = 22*(t.map g).sum := by sorry

theorem Cut.payment (p : Fits lib g) (h : Cut lib M r d hd s (s++t) c j) :
    (c.length:ℝ) ≤ j + (s.map g).sum + 22*(t.map g).sum := by sorry

end FourierSchur.RowExtension

end
end

-- Row Extension Safety
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Price the clean and controlled extensions at the same rounded
dimensions. The guarded result retains a physical cut after the flag. -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model NandCompiler QueryPhysical RowRecursionLedger
open AppendInsert (parameter parameter_gt Source)
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm)

def Decoder (A B C : ℝ) (c : ℕ) : Prop :=
    ∀ {lib : Library} {l lF : List ℕ} {M d v w : ℕ} {L g t G δ : ℝ},
    ∀ hd : 2 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → 840+5*B+(A+1) ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Shift lib M d v (by omega) t G δ l →
    Fourier lib (d*v) w g (Real.exp (-((A+1)*L))/80) lF →
    ∀ {r h W : ℕ},
      TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=W) (by omega : 1 ≤ d) t v)
        (decoded t v) (G + (RowRecursionBoundary.price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-((A+1)*L))) (l.reverse ++ (triple lF).reverse)

theorem compose {A B C : ℝ} {c : ℕ} (decode : Decoder A B C c) :
    Plan Stopped A B C c := by sorry

abbrev Safe := BothUsing Stopped

theorem physical (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ, Safe A B C c := by sorry

theorem safe_uniform (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A → Safe A B C c := by sorry

end FourierSchur.RowExtension

end
end

-- Permutation Network Guarded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Controlled terminal assembly including the complete transcripts of both
recursive narrow inputs. Constants are chosen before the accuracy
index and before the program node. The budget retains the factor 22. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open RowHalvingScale
open RowHalvingPaid (printed Compiled Certificate certify guarded_budget allot fullbook
  fullbook_bound nested upper lower promote)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier Under)
open InitCapacity (factor)
open InitSchedule (size)
open InitLaunch (Domain)
open RowHalving (permutation)
open RowHalvingPrint (explicitJ explicitJ_eq callCode_eq decode)
open QueryPhysical (Library)

theorem guarded (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    let b := RowHalvingPrint.initialWidth L M r A
    J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
      ∀ {Q F Y Z : ℕ} {H U g g' : ℝ} {T : Call → List ℕ} {l l' : List ℕ},
      Compiled lib L M r v J Q F H (allot A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      Bounded Y U l → Bounded Z U l' →
      Certificate (Under lib) (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (guarded_budget M L J Q A B g g' K C e c) (Real.exp (-(A:ℝ)*L))
        ((2*J+4)*F+(3*Y+3*Z)) (max H U) (fullbook L M r v J T l l') := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A real uniform block controlled by the original length field of the packet -/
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

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

abbrev capacityBank (n D : ℕ) := frameWidth n (request n D)
abbrev capacityWidth (n D : ℕ) := skipWidth (capacityBank n D) (bits n)
theorem capPayload (n D : ℕ) : W n ≤ capacityBank n D := by sorry

theorem capLength (n D : ℕ) : bits n ≤ capacityBank n D := by sorry

theorem capData (n D : ℕ) : W n ≤ capacityWidth n D := by sorry

def sectorGate (hk : 2≤k) (h : k≤n) (D : ℕ) : Circuit (capacityWidth n D) :=
  routedTag (capLength n D) k (widen (frameWidth_mono hk h D) (packetQFT hk h (request k D)))

theorem capacityBank_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => capacityBank (l q) (f q)) := by sorry

theorem capacityWidth_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => capacityWidth (l q) (f q)) := by sorry

theorem sectorGate_print (hl : Fast l) (he : Fast e) (hf : Fast f)
    (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Uniform parameters (fun q => capacityWidth (l q) (f q))
      (fun q => sectorGate (hk q) (h q) (f q)) := by sorry

theorem sectorGate_fee (hk : 2≤k) (h : k≤n) (D : ℕ) :
    1 ≤ (sectorGate hk h D).length ∧
    (sectorGate hk h D).length ≤ 2*(12*skipFee (bits n)+1)+
      29*((generatedQFT (request k D)).length+(n+2)*rowCost n) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One branch of Algorithm 5.2 on the printed row-major registers:
translate, split stably, recover the residual length, decode the letters.
Only the retained mask and the two length fields survive with the data. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Path
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast)
open RowRecursionSplit (Input source target original small retained residualLength)
open NandCompiler (ket join)
open BitCircuit (code)
open SchurControl (carry)
open RowRecursionPrint
variable {M d r n m N k : ℕ}

def head (M : ℕ) := bits M + Split.span M
def work (M r d : ℕ) := space M (r+d) + (bits M + Split.room M) +
  (head M + Scan.space M 0) + (head M + space M d)
theorem a (M r d : ℕ) : space M (r+d) ≤ work M r d := by sorry

theorem b (M r d : ℕ) : bits M + Split.room M ≤ work M r d := by sorry

theorem c (M r d : ℕ) : head M + Scan.space M 0 ≤ work M r d := by sorry

theorem e (M r d : ℕ) : head M + space M d ≤ work M r d := by sorry

theorem upper (h : r+d ≤ 2*M) : r+d ≤ 2*M+1 := by sorry

theorem lower (h : r+d ≤ 2*M) : d ≤ 2*M+1 := by sorry

def gates (hm : 1 ≤ M) (h : r+d ≤ 2*M) : Circuit (work M r d) :=
  widen (a M r d) (converter hm (upper h) r d) ++
    widen (b M r d) (carry (bits M) (Split.gates hm d)) ++
    widen (c M r d) (carry (head M) (Scan.gates hm 0)) ++
    widen (e M r d) (carry (head M) (dagger (converter hm (lower h) 0 d)))

theorem quiet_path (hm : 1 ≤ M) (h : r+d ≤ 2*M) : quiet (gates hm h) := by sorry

def gateBound (M r d : ℕ) := cost M (r+d) +
  (24*Split.fee M+Split.span M+2*Split.length M) +
  (24*Scan.size M+Scan.span M 0+2*Scan.full M 0) + cost M d

theorem price (hm : 1 ≤ M) (h : r+d ≤ 2*M) : (gates hm h).length ≤ gateBound M r d := by sorry

def input (hd : 2 ≤ d) (z : Input M r d) := packet z.1 (source hd z).2
def label (z : Input M r d) : Bits (head M) := join (code z.1) (Split.word (retained z))
def output (hd : 2 ≤ d) (z : Input M r d) :=
  join (label z) (packet (residualLength z) (target hd z).2.2)

theorem start_run (h : k ≤ N) (f : Circuit k) (hx : n ≤ k) (hy : m ≤ k)
    {x : Bits n} {y : Bits m} (hg : run f (ReachPad hx (ket x)) = ReachPad hy (ket y)) :
    run (widen h f) (basisPad N x) = basisPad N y := by sorry

theorem split_run (hm : 1 ≤ M) (h : r+d ≤ 2*M) (z : Input M r d) :
    run (widen (b M r d) (carry (bits M) (Split.gates hm d)))
      (basisPad (work M r d) (packet z.1 (original z))) =
      basisPad (work M r d) (join (label z) (Split.word (small z))) := by sorry

theorem clock_run (hm : 1 ≤ M) (h : r+d ≤ 2*M) (z : Input M r d) :
    run (widen (c M r d) (carry (head M) (Scan.gates hm 0)))
      (basisPad (work M r d) (join (label z) (Split.word (small z)))) =
      basisPad (work M r d) (join (label z) (packet (residualLength z) (small z))) := by sorry

theorem action (hm : 1 ≤ M) (hd : 2 ≤ d) (h : r+d ≤ 2*M) (z : Input M r d) :
    let x := basisPad (work M r d) (input hd z)
    let y := basisPad (work M r d) (output hd z)
    run (gates hm h) x = y ∧ run (dagger (gates hm h)) y = x := by sorry

section
variable {L R D : ℕ → ℕ}

theorem head_fast (hl : Fast L) : Fast (fun q => head (L q)) := by sorry

theorem work_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) :
    Fast (fun q => work (L q) (R q) (D q)) := by sorry

theorem gates_print (hl : Fast L) (hr : Fast R) (hd : Fast D)
    (hm : ∀ q, 1 ≤ L q) (h : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => work (L q) (R q) (D q)) (fun q => gates (hm q) (h q)) := by sorry

end

end FourierSchur.RowExtensionPrinter.Path

end
end

-- Row Extension Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Record whole calls by address. Addresses 0 and 1 select the child
and the narrow Fourier transform. All larger addresses select a gate
list of the one printed layer family, with its full seven-field key. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice RowRecursionLedger
open RowHalvingScale (Shift)
variable {V T : ℕ → Σ n, Circuit n} {lib : Library} {N L M u s w B R n : ℕ}
  {a b : Σ n, Circuit n} {H ε E g : ℝ} {bills : Change → List ℕ}

def select (T : ℕ → Σ n, Circuit n) (a b : Σ n, Circuit n) : ℕ → Σ n, Circuit n
  | 0 => a
  | 1 => b
  | j+2 => T j

def address (T : ℕ → Σ n, Circuit n) (a b : Σ n, Circuit n) : Library :=
  fun n i c => (⟨n,c⟩ : Σ m, Circuit m) = select T a b i

def rate (T : ℕ → Σ n, Circuit n) (E g : ℝ) : ℕ → ℝ
  | 0 => E
  | 1 => g
  | j+2 => (T j).2.length

theorem fits_address (T : ℕ → Σ n, Circuit n) (ha : (a.2.length:ℝ) ≤ E)
    (hb : (b.2.length:ℝ) ≤ g) : Fits (address T a b) (rate T E g) := by sorry

def token (N L M u s w : ℕ) (z : Change) := [Rows.key N L M u s w z + 2]

def start (z : ℕ) := [Rows.index 0 z + 2]

def rest (z : ℕ) := [Rows.index 1 z + 2,1,1,1,0,Rows.index 2 z + 2,Rows.index 3 z + 2]

def itinerary (z : ℕ) := start z ++ rest z

open EffectiveLibraryBits
open SmallUniform (nplus)

abbrev Keys := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def keys (z : ℕ) : Keys :=
  ((Rows.index 0 z+2,Rows.index 1 z+2),(1,1),(1,0),(Rows.index 2 z+2,Rows.index 3 z+2))

def expandKeys (p : Keys) :=
  [p.1.1,p.1.2,p.2.1.1,p.2.1.2,p.2.2.1.1,p.2.2.1.2,p.2.2.2.1,p.2.2.2.2]

def backwards (z : ℕ) : Keys :=
  ((Rows.index 3 z+2,Rows.index 2 z+2),(0,1),(1,1),(Rows.index 1 z+2,Rows.index 0 z+2))

theorem keys_fast : Fast keys ∧ Fast backwards := by sorry

theorem keys_exact (z : ℕ) :
    expandKeys (keys z) = itinerary z ∧ expandKeys (backwards z) = (itinerary z).reverse := by sorry

theorem route (N L M u s w : ℕ) :
    fullScript L M u s w (token N L M u s w) [0] [1] =
      itinerary (Rows.pack N L M u s w) := by sorry

theorem Book.tagged (b0 : Book V T lib N L M u s w B R H ε bills) (a b : Σ n, Circuit n) :
    BilledSupply (address T a b) L M u s w (fun _ => 0) ε (token N L M u s w) := by sorry

theorem parts {d v : ℕ} (T : ℕ → Σ n, Circuit n) (hd : 1 ≤ d)
    (h : RowRecursionChild.Encoder M d v hd E ε) {η : ℝ}
    (hf : (GateBounds.narrow Main.data n w).has g η) :
    ∃ a b : Σ n, Circuit n, (a.2.length:ℝ) ≤ E ∧ (b.2.length:ℝ) ≤ g ∧
      Encoder (address T a b) M d v hd 0 ε [0] ∧
      Fourier (address T a b) n w 0 η [1] := by sorry

def gatePrice (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :=
  fun z => (Rows.cost T N L M u s w z:ℝ)

theorem plain_total (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (E g C : ℝ) (c : ℕ) :
    linearCost L M u s w (fun _ => 0) 0 0 C c +
      ((itinerary (Rows.pack N L M u s w)).map (rate T E g)).sum =
    linearCost L M u s w (gatePrice T N L M u s w) E g C c := by sorry

theorem controlled_total (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (E g C : ℝ) (c : ℕ) :
    cost L M u s w (fun _ => 0) 0 0 C c +
      ((start (Rows.pack N L M u s w)).map (rate T E g)).sum +
      22 * ((rest (Rows.pack N L M u s w)).map (rate T E g)).sum =
    cost L M u s w (gatePrice T N L M u s w) E g C c := by sorry

end FourierSchur.RowExtension

end
end

-- Permutation Network Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3, with the actual T and two specified narrow gate lists
installed as devices. The receipt for each T is indexed by the same call
as the actual instruction, and gives a second, inner bill down to the
matrix library. No requirement of a common bound R over the entire job. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open Model QueryPhysical InteractionLayerNext
open RowHalvingScale (Input Call Valid Bounded Shift calls rect tolerance overhead)
open RowHalvingPaid (Compiled allot time fullbook guarded_budget)
open RowHalvingPrint (explicitJ)
open RowRecursionPrice (boundary)
open InitCapacity (factor)
open InitLaunch (Domain)
open RowHalving (permutation)
variable {V T : Driver} {lib : Library} {t N₀ N L M r v e A J : ℕ} {B : ℝ}

def address (N L r v : ℕ) (a : Call) := key N (recover L r v a)

/-- Addresses themselves are labels, independent of the physical dimension
estimates. This finite bound is used only to instantiate the bill compiler. -/
theorem slot_bound (f : Call → ℕ) (as : List Call) :
    ∃ F : ℕ, ∃ H : ℝ, ∀ a ∈ as, Bounded F H (slots f a) := by sorry

theorem slot_compiled (x y : Device) {bills : Call → List ℕ}
    (hv : ∀ a ∈ calls L M r v J, Valid M r N a)
    (hd : Real.exp (-(N:ℝ)) ≤ allot A L)
    (hp : ∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a)) :
    ∃ F : ℕ, ∃ H : ℝ,
    Compiled (raw (devices T x y)) L M r v J 0 F H (allot A L)
      (slots (address N L r v)) := by sorry

def tape (N L M r v J : ℕ) :=
  fullbook L M r v J (slots (address N L r v)) [0] [1]

/-- The ordinary fee omits T and both children. All are charged at their
actual lengths on the same gate list, with the control factor retained. -/
theorem assemble (hT : Layer61 V T t N₀ e) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ i j : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v : ℕ},
    ∀ h : Input L M r v, N₀ ≤ L^2 → ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1) ≤ (L:ℝ) →
    let N := L^2
    let J := explicitJ L M r A
    (∀ a ∈ calls L M r v J, Ready V lib t N M a) →
    ∃ bills : Call → List ℕ,
      (∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a)) ∧
      Compiled lib L M r v J (M*N^e) (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) (allot A L) bills ∧
      ∀ x y : Device, Child x (rect L M r v) v (tolerance A L / 80) →
        Child y (boundary L M r v) v (tolerance A L / 80) →
        Executed (devices T x y)
          (fun z : Domain M r v => InitWires.src z.val)
          (permutation (RowHalvingScale.data h).2.2.1)
          (overhead L M A B K C i j) (Real.exp (-(A:ℝ)*L))
          (tape N L M r v J) (actualCost T x y (address N L r v) (calls L M r v J)) := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Padding the selected circuit does not disturb inactive sectors -/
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

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

theorem routedPacket_run (hk : 2≤k) (h : k≤n) (hq : degree q=k)
    (ha : SmallQFT.Action k (work q) (generatedQFT q) δ)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n))
    (x : Perm k → ℂ) :
    ‖run (routedTag hb k (widen hw (packetQFT hk h q))) (ReachPad hp (inSum h x)) -
      ReachPad hp (outSum h x)‖ ≤ δ * ‖coef x‖ := by sorry

theorem routedPacket_skips (hk : 2≤k) (h : k≤n) (hm : m≤n) (hne : m≠k)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n))
    (x : Perm m → ℂ) :
    run (routedTag hb k (widen hw (packetQFT hk h q))) (ReachPad hp (inSum hm x)) =
      ReachPad hp (inSum hm x) ∧
    run (routedTag hb k (widen hw (packetQFT hk h q))) (ReachPad hp (outSum hm x)) =
      ReachPad hp (outSum hm x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three actual disjoint banks. Decode the two compact lengths from
their nonzero digits and restore the original length from the lower path. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open RowRecursionLedger.Stage (Basis index)
open RowRecursionSplit (leftInput rightInput retained source target)
open AppendInsert (Source key record restrict)
open BitCircuit (code)
open NandCompiler (join ket zeros)
open LabelConversion (Packed)
variable {M d r h w : ℕ}
def size (M : ℕ) := bits M + Split.span M + Split.span M
def header (M : ℕ) := size M+bits M+(Split.span M+Split.span M)
def body (M d : ℕ) := M*dim d
def width (M r d : ℕ) := Layout.work (Scan.space M 0) (Path.work M r d)
def gates (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : Circuit (width M r d) :=
  together (Scan.gates hm 0) (together (Path.gates hm hn) (Path.gates hm hn))
theorem silent (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : quiet (gates hm hn) := by sorry

theorem fitsIn (M r d : ℕ) : span M (r+d) ≤ Path.work M r d := by sorry

theorem fitsLow (M : ℕ) : size M+bits M ≤ Scan.space M 0 := by sorry

theorem fitsOut (M r d : ℕ) : bits M+Split.span M+span M d ≤ Path.work M r d := by sorry

def lower (x : Source M r d h w) : Bits (size M) :=
  join (join (code x.1) (Split.word (record (key (r+d) x) false)))
    (Split.word (record (key (r+d) x) true))

theorem lower_run (hm : 1 ≤ M) (x : Source M r d h w) :
    run (Scan.gates hm 0) (ket (padBits (Scan.left M 0) (Scan.lower x (zeros 0)))) =
      ket (padBits (fitsLow M) (join (lower x) (code (restrict r d h x).1))) := by sorry

def payload (hd : 2 ≤ d) (z : RowRecursionSplit.Input M r d) : Bits (body M d) :=
  code (⟨(target hd z).2.2⟩ : Packed M (Fin d))
def labels (i : Basis M r d h w) : Bits (header M) :=
  join (join (lower i.1) (code (index i).2.1))
    (join (Split.word (retained (leftInput (index i)))) (Split.word (retained (rightInput (index i)))))
def initial (hd : 2 ≤ d) (i : Basis M r d h w) : Bits (width M r d) :=
  join (padBits (Scan.left M 0) (Scan.lower i.1 (zeros 0)))
    (join (padBits (fitsIn M r d) (Path.input hd (leftInput (index i))))
      (padBits (fitsIn M r d) (Path.input hd (rightInput (index i)))))
def final (hd : 2 ≤ d) (i : Basis M r d h w) : Bits (width M r d) :=
  let a := leftInput (index i)
  let b := rightInput (index i)
  Layout.banks (fitsLow M) (fitsOut M r d) (lower i.1) (code (index i).2.1)
    (Split.word (retained a)) (Split.word (retained b))
    (packet (RowRecursionSplit.residualLength a) (target hd a).2.2)
    (packet (RowRecursionSplit.residualLength b) (target hd b).2.2)

theorem path (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (z : RowRecursionSplit.Input M r d) :
    run (Path.gates hm hn) (ket (padBits (fitsIn M r d) (Path.input hd z))) =
      ket (padBits (fitsOut M r d) (Path.output hd z)) := by sorry

theorem action (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (i : Basis M r d h w) :
    run (gates hm hn) (ket (initial hd i)) = ket (final hd i) := by sorry

def cost (M r d : ℕ) := 24*Scan.size M+Scan.span M 0+2*Scan.full M 0+
  (Path.gateBound M r d+Path.gateBound M r d)
theorem bound (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : (gates hm hn).length ≤ cost M r d := by sorry

section
variable {L R D : ℕ → ℕ}
theorem size_fast (hl : Fast L) : Fast (fun q => size (L q)) := by sorry

theorem header_fast (hl : Fast L) : Fast (fun q => header (L q)) := by sorry

theorem body_fast (hl : Fast L) (hd : Fast D) : Fast (fun q => body (L q) (D q)) := by sorry

theorem width_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) :
    Fast (fun q => width (L q) (R q) (D q)) := by sorry

theorem gates_print (hl : Fast L) (hr : Fast R) (hd : Fast D)
    (hm : ∀ q, 1 ≤ L q) (h : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => width (L q) (R q) (D q)) (fun q => gates (hm q) (h q)) := by sorry

end

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Extension Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four row calls, three narrow Fourier calls and one recursive
encoder occur in order on the charged circuit. The first row call is
outside the control. The physical cut records the exact stopped action. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice RowRecursionLedger
open RowHalvingScale (TracedMove Extend)
open AppendInsert (Source restrict)
open AppendPort (lower label)
variable {M r d k w : ℕ} {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+k)} {hd : 1 ≤ d}
  {G P ε : ℝ} {lib : Library} {l l₁ l₂ : List ℕ} {f : ℕ → ℝ}
  {check : ∀ n, Circuit n → ℕ → Prop}

def Booked (lib : Library) (M r d k w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+k))
    (G P ε : ℝ) (l : List ℕ) (check : ∀ n, Circuit n → ℕ → Prop) : Prop :=
  let x := fun q : Source M r d k w => RectShift.front (lower r d k q)
    (RectEncoder.output hu (label (restrict r d k q)))
  let y := fun q : Source M r d k w => RectEncoder.output hs (label q)
  ∃ N, ∃ hx : _ ≤ N, ∃ hy : _ ≤ N, ∃ c : Circuit N, ∃ j : ℕ, (j:ℝ) ≤ G ∧
    Billed (Extended lib) c j l ∧ Billed (Extended lib) (dagger c) j l.reverse ∧
    check N c j ∧ (c.length:ℝ) ≤ P ∧ ((dagger c).length:ℝ) ≤ P ∧
    ∀ {I : Type} [Fintype I] (i : I → Source M r d k w) (a : I → ℂ),
      let u := ∑ t, a t • x (i t)
      let v := ∑ t, a t • y (i t)
      ‖u‖ = ‖v‖ ∧
      ‖run c (ReachPad hx u) - ReachPad hy v‖ ≤ ε*‖u‖ ∧
      ‖run (dagger c) (ReachPad hy v) - ReachPad hx u‖ ≤ ε*‖v‖

theorem Booked.export_both (h : Booked lib M r d k w hu hs G P ε l check) :
    AppendPort.Extension M r d k w hu hs P ε ∧ Extend lib M r d k w hu hs G ε l := by sorry

theorem book_plain (p : Fits lib f) (h : Extend lib M r d k w hu hs G ε l)
    (eq : G + (l.map f).sum = P) :
    Booked lib M r d k w hu hs G P ε l (fun _ _ _ => True) := by sorry

theorem book_stop (p : Fits lib f)
    (h : Stopped lib M r d k w hu hs hd G ε l₁ (l₁++l₂))
    (eq : G + (l₁.map f).sum + 22*(l₂.map f).sum = P) :
    Booked (Under lib) M r d k w hu hs G P ε (l₁++l₂)
      (fun _ c j => Cut lib M r d hd l₁ (l₁++l₂) c j) := by sorry

variable {V T : ℕ → Σ n, Circuit n} {N L u s B R c : ℕ}
  {A D C E g H η : ℝ} {bills : Change → List ℕ}

def Run (T : ℕ → Σ n, Circuit n) (N : ℕ) (h : Input L M u s w)
    (A E g η C : ℝ) (c : ℕ) : Prop :=
  let z := Rows.pack N L M u s w
  let P := gatePrice T N L M u s w
  let hu := (dimensions h).2.2.2.1
  let hs := (dimensions h).2.2.2.2
  ∃ a b : Σ n, Circuit n, (a.2.length:ℝ) ≤ E ∧ (b.2.length:ℝ) ≤ g ∧
    Booked (address T a b) M (retained L u) (2*delta L u) (s-u) w hu hs
      (linearCost L M u s w (fun _ => 0) 0 0 C c)
      (linearCost L M u s w P E g C c) (η+Real.exp (-A*L)) (itinerary z)
      (fun _ _ _ => True) ∧
    (η ≤ tolerance A L →
      Booked (Under (address T a b)) M (retained L u) (2*delta L u) (s-u) w hu hs
        (cost L M u s w (fun _ => 0) 0 0 C c)
        (cost L M u s w P E g C c) (Real.exp (-A*L)) (itinerary z)
        (fun _ v j => Cut (address T a b) M (retained L u) (2*delta L u)
          ((cut_ok h).2.1.trans (Nat.le_mul_of_pos_left _ (by decide))) (start z) (itinerary z) v j))

theorem Book.run (b₀ : Book V T lib N L M u s w B R H (tolerance A L) bills)
    (q : Safe A D C c) (h : Input L M u s w)
    (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (D*L)) (hl : 7 ≤ (L:ℝ))
    (hL : 840+5*D+(A+1) ≤ (L:ℝ)) (hη : 0 ≤ η)
    (ch : ∀ hp : 1 ≤ rows L u s,
      RowRecursionChild.Encoder M (rows L u s) (width M u w) hp E η)
    (hf : (GateBounds.narrow Main.data (boundary L M u w) w).has g (tolerance A L/80)) :
    Run T N h A E g η C c := by sorry

theorem Run.physical {h : Input L M u s w} (p : Run T N h A E g η C c) :
    let P := gatePrice T N L M u s w
    let hu := (dimensions h).2.2.2.1
    let hs := (dimensions h).2.2.2.2
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (linearCost L M u s w P E g C c) (η + Real.exp (-A*L)) ∧
    (η ≤ tolerance A L → AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (cost L M u s w P E g C c) (Real.exp (-A*L))) := by sorry

end FourierSchur.RowExtension

end
end

-- Row Extension Directed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direction-sensitive audit at the four printed positions of Algorithm 5.2.
Adjunction reverses the slot ledger and the physical ledger together. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice
open RowHalvingScale (Bounded)
variable {V T : ℕ → Σ n, Circuit n} {lib : Library}
  {N L M u s w B R : ℕ} {H ε : ℝ} {bills : Change → List ℕ}

theorem position (L M u s w i : ℕ) (hi : i < 4) :
    Rows.row L M u s w i ∈ changes L M u s w ∧
    Rows.inverse i = (Rows.row L M u s w i).inverse := by sorry

theorem Book.execute (b : Book V T lib N L M u s w B R H ε bills)
    (i : ℕ) (hi : i < 4) :
    let a := Rows.row L M u s w i
    let c := Rows.execute T i (Rows.pack N L M u s w)
    Trace V lib N M a.alphabet (s+w) B H c (emit bills a) ∧
    ∀ hd : 1 ≤ a.alphabet, Rows.Flow c M a.alphabet a.limit hd
      (Real.exp (-Real.pi * deformation L u)) ε (Rows.inverse i) := by sorry

def Four (V T : ℕ → Σ n, Circuit n) (lib : Library) (N L M u s w B R : ℕ)
    (H ε : ℝ) (bills : Change → List ℕ) : Prop :=
  let z := Rows.pack N L M u s w
  (∀ i < 4, Printed (Rows.execute T i) ∧
    let a := Rows.row L M u s w i
    let c := Rows.execute T i z
    Trace V lib N M a.alphabet (s+w) B H c (emit bills a) ∧
    ∀ hd : 1 ≤ a.alphabet, Rows.Flow c M a.alphabet a.limit hd
      (Real.exp (-Real.pi * deformation L u)) ε (Rows.inverse i)) ∧
  ([0,1,2,3].map (fun i => (Rows.execute T i z).2.length)).sum ≤ 4*B*(1+R) ∧
  Bounded (4*B) H ([0,1,2,3].flatMap (fun i => emit bills (Rows.row L M u s w i)))

theorem Book.four (b : Book V T lib N L M u s w B R H ε bills) (hp : Printed T) :
    Four V T lib N L M u s w B R H ε bills := by sorry

end FourierSchur.RowExtension

end
end

-- Permutation Network Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact interleaving of the six narrow Fourier occurrences with
the T instructions. Both child codes are reserved; every T key is shifted
by two. The statement covers J = 0, including both terminal pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PermutationNetwork
open EffectiveLibraryBits A2TM
open RowHalvingScale (Call Input calls)
open RowHalvingPrint (Token requestAt callCode explicitJ explicitJ_small requestAt_fast)
open RowHalvingPaid (emit split_history)
open RecursionNodePrint (single_fast append_fast)
open SmallUniform (nplus)

def named (N : ℕ) (a : Token) := (key N a+2,a.1.2.2.2)
def children : List (ℕ × Bool) :=
  [(0,false),(0,true),(0,false),(1,true),(1,false),(1,true)]

def program (N L M r v J : ℕ) :=
  let f := fun i => named N (requestAt L M r v J i)
  (List.range (2*J+2)).map f ++ children ++ [f (2*J+2)] ++ [f (2*J+3)]

theorem program_length (N L M r v J : ℕ) :
    (program N L M r v J).length = 2*J+10 := by sorry

theorem named_fast {α : Type} [Data α] {n : α → ℕ} {x : α → Token}
    (hn : Fast n) (hx : Fast x) : Fast (fun i => named (n i) (x i)) := by sorry

theorem program_fast {α : Type} [Data α] {n l m u w a : α → ℕ}
    (hn : Fast n) (hl : Small l) (hm : Fast m) (hu : Fast u) (hw : Fast w) (ha : Small a) :
    Fast (fun i => TMList.Rows.mk (program (n i) (l i) (m i) (u i) (w i)
      (explicitJ (l i) (m i) (u i) (a i)))) := by sorry

theorem flatten (N L r v : ℕ) (as : List Call) :
    as.flatMap (emit (slots (address N L r v))) =
      ((as.map (recover L r v)).map (named N)).map Prod.fst := by sorry

theorem program_eq {L M r v : ℕ} (h : Input L M r v) (N J : ℕ) :
    (program N L M r v J).map Prod.fst = tape N L M r v J := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Sound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sector action and relative error of the generated capacity block -/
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

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

def packetSelected (h : k≤n) (hn : W n ≤ N) (U : Circuit N) (δ : ℝ) :=
  ∀ x : Perm k → ℂ, ‖run U (ReachPad hn (inSum h x)) -
    ReachPad hn (outSum h x)‖ ≤ δ * ‖coef x‖
def packetIdle (h : k≤n) (hn : W n ≤ N) (U : Circuit N) :=
  ∀ x : Perm k → ℂ, run U (ReachPad hn (inSum h x)) = ReachPad hn (inSum h x) ∧
    run U (ReachPad hn (outSum h x)) = ReachPad hn (outSum h x)

theorem selected_raw (hk : 2≤k) (h : k≤n) (hq : degree q=k)
    (ha : SmallQFT.Action k (work q) (generatedQFT q) δ)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n)) :
    packetSelected h hp (routedTag hb k (widen hw (packetQFT hk h q))) δ := by sorry

theorem idle_raw (hk : 2≤k) (h : k≤n) (hm : m≤n) (hne : m≠k)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n)) :
    packetIdle hm hp (routedTag hb k (widen hw (packetQFT hk h q))) := by sorry

theorem sectorGate_run (hk : 2≤k) (h : k≤n) (D : ℕ) :
    packetSelected h (capData n D) (sectorGate hk h D) (((2:ℝ)^D)⁻¹) := by sorry

theorem sectorGate_skips (hk : 2≤k) (h : k≤n) (D : ℕ) (hm : m≤n) (hne : m≠k) :
    packetIdle hm (capData n D) (sectorGate hk h D) := by sorry

end FourierSchur.SmallUniform

end
end
