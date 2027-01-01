import Reference.CircuitAssembly.PhysicalRowSupply
import Reference.RowOperations.RowExtensionPrinterChain
import Reference.Recursion.Termination

-- Recursive Compiler Tape Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact billing under the embeddings used by the binary printer.
A physical gate list is charged directly against its own trace. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical SmallUniform
open RowExtension (Paid)
open InteractionLayerNext (chain Trace)
open RowRecursionLedger (Under)
open CircuitPrinter (Family)
variable {V : Family} {lib : Library} {M d N D B J J' K K' n : ℕ} {H : ℝ}
  {x y : Cell} {l : List ℕ} {c : Circuit n}

theorem serial (f : Paid lib x.2 J K H) (g : Paid lib y.2 J' K' H) :
    Paid lib (chain x y).2 (J+J') (K+K') H := by sorry

theorem spectator (f : Paid lib x.2 J K H) (m : ℕ) :
    Paid lib (leave m x).2 J K H := by sorry

theorem traced (f : Trace V lib N M d D B H x l) :
    x.1 ≤ B ∧ Paid lib x.2 B B H := by sorry

theorem control (f : Paid lib c J K H) :
    ∃ D : Circuit (n+1), Paid (Under lib) D (22*J) K H ∧
      D.length ≤ 22*c.length ∧ ∀ a b, run D (RowRecursionBoundary.branches a b) =
        RowRecursionBoundary.branches (run c a) b := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Four
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All four ordered calls have a separate bound on the ordinary gates
and on the dimension squares, regardless of their compiled length. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (Installed Printed)
open InteractionLayerNext.Rows (pack execute)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowRecursionPrice (Input changes)
variable {V T : Machine} {M N G R t K e B L u s w : ℕ} {A H δ : ℝ} {lib : Library}

def line (lib : Library) (B : ℕ) (H : ℝ) (c : Cell) : Prop :=
  c.1 ≤ B ∧ Paid lib c.2 B B H

def four (T : Machine) (lib : Library) (B : ℕ) (H : ℝ) (z : ℕ) :=
  line lib B H (execute T 0 z) ∧ line lib B H (execute T 1 z) ∧
  line lib B H (execute T 2 z) ∧ line lib B H (execute T 3 z)

theorem issue (ht : Printed T) (hT : Ordered V T t K e) (hn : K≤N)
    (x : Input L M u s w) (ha : 0<A) (hA : (A+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Installed V lib N M (s+w) G R δ) :
    four T lib (M*N^e) (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (pack N L M u s w) := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Open
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separate ordinary routing from the charges of the four calls.
Removing both calls in a half leaves precisely its routing lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical RowExtensionPrinter
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
variable {M r d c v B L u s w N : ℕ} {lib : Library} {H : ℝ} {T : Machine}

def empty : Cell := ⟨0,[]⟩

theorem routes (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) :
    (separator hm hn).2.length + (cutter hm d v).2.length ≤ AppendRoute.fee M := by sorry

theorem tail_routes (hm : 1≤M) (hs : r+c≤2*M) :
    (Tail.undo hm hs).2.length +
      (Erase.gate (Stage.pairSize M) (RowHalvingPrint.pairBits M (r+c))).2.length ≤
      AppendRoute.fee M := by sorry

theorem tail_pay (hm : 1≤M) (hs : r+c≤2*M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (Tail.suffix hm hs a b).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

theorem last_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (Tail.printer T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

theorem pass_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (pass hm hn v a b).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

theorem first_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (binaryPass T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reusable billing rule for the actual two rectangular ports. The
dimension lists pass through reindexing and through both inversions. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7300
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open RowExtensionPrinter.Stage (header)
open Insertion (openFrame openChild pathBody link merge)
open RowRecursionPrice (Input width retained delta)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
variable {M n r d h c v J K j k L u s w N : ℕ} {lib : Library}
  {H : ℝ} {x E F : Cell} {T : Machine}

theorem frame (hm : 1≤M) (hn : 1≤n) (p : Paid lib x.2 J K H) :
    Paid lib (openFrame hm hn x).2 (J+(pathBody hm hn).2.length) K H := by sorry

theorem child (hm : 1≤M) (ha : 1≤RowRecursionChild.cap M c v) (p : Paid lib x.2 J K H) :
    Paid lib (openChild hm c v ha x).2
      ((Direct.shrink hm c v).2.length+(J+(pathBody hm ha).2.length)) K H := by sorry

theorem insertion (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (e : Paid lib E.2 J K H) (f : Paid lib F.2 j k H) :
    Paid lib (link hm r d h v ha hb E F).2 (AppendRoute.fee M+J+j) (k+K) H := by sorry

theorem linear (x : Input L M u s w) (p : four T lib J H (pack N L M u s w))
    (E F : Machine) (e : Paid lib (E (pack N L M u s w)).2 j K H)
    (f : Paid lib (F (pack N L M u s w)).2 k n H) :
    let z := pack N L M u s w
    Paid lib (Insertion.program T E F z).2 (3*AppendRoute.fee M+4*J+j+k) (4*J+n+K) H := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Closed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Build the controlled version by controlling each billed block
separately. The replacement agrees on the full Hilbert space. -/
set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical SmallUniform
open RowExtension (Paid)
open InteractionLayerNext (chain)
open RowRecursionLedger (Under)
open RowRecursionBoundary (branches)
open RowExtensionPrinter.Stage (header pairSize)
open Strict (halted remaining compiled decoding sized safe)
variable {M d r v J K B n : ℕ} {lib : Library} {H : ℝ} {c f m g : Cell}

theorem controller (p : Paid lib c.2 J K H) :
    ∃ D : Circuit (c.1+3), halted c D ∧ D.length ≤ 22*c.2.length ∧
      Paid (Under lib) D (22*J) K H := by sorry

theorem identical {D D' : Circuit (c.1+3)} (a : halted c D) (b : halted c D') :
    run D = run D' := by sorry

theorem glue (p : Cell) {x y : Circuit n} (h : run x = run y) :
    run (chain p ⟨n,x⟩).2 = run (chain p ⟨n,y⟩).2 := by sorry

theorem same_compiled (hm : 1≤M) (hn : r+d≤2*M) (v : ℕ) (c f m g : Cell)
    {D D' : Circuit ((remaining hm d v f m g).1+3)}
    (a : halted (remaining hm d v f m g) D) (b : halted (remaining hm d v f m g) D') :
    run (compiled hm hn v c f m g D).2 = run (compiled hm hn v c f m g D').2 := by sorry

theorem all_remaining (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    (hf : line lib B H f) (hmid : Paid lib m.2 J K H)
    (hg : Paid lib g.2 (AppendRoute.fee M+2*B) (2*B) H) :
    Paid lib (remaining hm d v f m g).2 (2*AppendRoute.fee M+3*B+J) (3*B+K) H := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Stop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Guarding the entire suffix multiplies ordinary cost by at most
twenty-two, and leaves the list of charged dimensions intact. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain)
open RowRecursionLedger (Under)
open RowExtensionPrinter.Stage (pairSize)
open Strict (halted remaining compiled sized safe trigger trigger_price)
open RowRecursionPrint (bits)
variable {M d r v J K B n : ℕ} {lib : Library} {H : ℝ} {c f m g : Cell}

def stoppedCost (M B J : ℕ) :=
  B+AppendRoute.fee M+(12*RowRecursionPrint.count (bits M)+3)+22*(2*AppendRoute.fee M+3*B+J)

theorem stopped_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    (hc : line lib B H c) (hf : line lib B H f) (hmid : Paid lib m.2 J K H)
    (hg : Paid lib g.2 (AppendRoute.fee M+2*B) (2*B) H) :
    let u := remaining hm d v f m g
    ∃ D : Circuit (u.1+3), halted u D ∧
      (safe u (sized hm d v f m g) v D).2.length ≤
        12*RowRecursionPrint.count (bits M)+3+22*u.2.length ∧
      Paid (Under lib) (compiled hm hn v c f m g D).2 (stoppedCost M B J) (4*B+K) H := by sorry

theorem transfer {x y : Cell} {a : ℕ} {p : Space n} {q : Space a} {ε : ℝ}
    (w : x.1=y.1) (e : HEq (run x.2) (run y.2)) (h : Maps x p q ε) :
    Maps y p q ε := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical accounting of the very same stopped circuit, with
generic costs for its recursive and boundary ports. Both orientations
reverse the actual occurrence list. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain)
open RowRecursionLedger (Under)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
open RowCut (Words)
open Strict (halted remaining compiled certified)
open Insertion (link undo)
variable {L M u s w N B J K j k : ℕ} {lib : Library} {A H : ℝ} {T : Machine} {E F : Cell}

def result (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ) (E F : Cell)
    (lib : Library) (B J K j k : ℕ) (H : ℝ) : Prop :=
  let r := retained L u
  let d := 2*delta L u
  let v := width M u w
  let hd : 2≤d := by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega
  let hc : 2≤d+(s-u) := by omega
  let hm := (RowRecursionPrice.scale x).2.2.2
  let hv := (RowRecursionPrice.width_ok x).1
  let hs : r+(d+(s-u)) ≤ 2*M := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  let hn : r+d ≤ 2*M := by omega
  let z := pack N L M u s w
  let m := link hm r d (s-u) v (le_min hm (Nat.mul_pos (by omega) hv))
    (Nat.mul_pos (by omega) hv) E F
  let body := remaining hm d v (execute T 1 z) m (Tail.printer T z)
  ∃ D : Circuit (body.1+3), halted body D ∧
    let p := compiled hm hn v (execute T 0 z) (execute T 1 z) m (Tail.printer T z) D
    let cost := stoppedCost M B (AppendRoute.fee M+J+j)
    Paid (Under lib) p.2 cost (4*B+(k+K)) H ∧
    Paid (Under lib) (dagger p.2) cost (4*B+(k+K)) H ∧
    ∀ ψ : Words (RecursiveCompiler.Labels L M u s w),
      let err := Real.exp (-A*L)*‖ψ‖
      Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) err ∧
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err

theorem realize (x : Input L M u s w)
    (p : four T lib B H (pack N L M u s w))
    (e : Paid lib E.2 J K H) (f : Paid lib F.2 j k H)
    (q : certified x T N A E F) : result x T N A E F lib B J K j k H := by sorry

end FourierSchur.RecursiveCompiler.Ledger

end
end
