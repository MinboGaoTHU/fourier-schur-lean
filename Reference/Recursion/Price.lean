import Reference.Recursion.Rotate
import Reference.Recursion.Direct
import Reference.RowOperations.RowExtensionPrinterChain
import Reference.Recursion.Boundary

-- Recursive Compiler Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static widths and gate counts for the two stable partitions.
All estimates charge the actual number of padded wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Stage (allowance)
variable {M n : ℕ}

theorem lengths (hm : 1≤M) :
    bits M+1 ≤ allowance M ∧ Split.span M ≤ allowance M ∧
    RowExtensionPrinter.Stage.size M ≤ 3*allowance M := by sorry

theorem converter (hm : 1≤M) (hn : n≤2*M+1) :
    RowExtensionPrinter.space M n ≤ 41*allowance M ∧
    RowExtensionPrinter.cost M n ≤ 870*allowance M := by sorry

theorem split_charge (hm : 1≤M) :
    Stream.budget M (RowExtensionPrinter.Stage.size M) (bits M) +
      6*Stream.full M (RowExtensionPrinter.Stage.size M) (bits M) ≤ 160000*allowance M := by sorry

theorem rotated_charge (hm : 1≤M) (r d : ℕ) :
    amount (Rotation.read hm r d) ≤ 170000*allowance M := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Route Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The route printer receives the capacity in binary. Lengths and
row digits are quantum data, including for both inverse scans. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext (Printed chain_printed)
open RowExtensionPrinter RowRecursionPrint
variable {L : ℕ → ℕ}

theorem lane_fast (m : Fast L) : Fast (fun q => lane (L q)) := by sorry

theorem enter_printed (m : Fast L) (hm : ∀ q, 1≤L q) :
    Printed (fun q => ⟨inputRoom (L q),enter (hm q)⟩) := by sorry

theorem leave_printed (m : Fast L) (hm : ∀ q, 1≤L q) :
    Printed (fun q => ⟨outputRoom (L q),leave (hm q)⟩) := by sorry

theorem change_printed (m : Fast L) (hm : ∀ q, 1≤L q) :
    Printed (fun q => ⟨stageWidth (L q),changeBoth (hm q)⟩) := by sorry

theorem route_printed (m : Fast L) (hm : ∀ q, 1≤L q) : Printed (fun q => route (hm q)) := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Merge Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the rotations, recovery of lengths, disposal of the old
clock, and inverse stable partition on the exact concatenated circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Stage (allowance)
open RowExtensionPrinter.Stage (size)
open Tail (Body)
variable {M : ℕ}

theorem undo_amount (p : Body) : amount (undo p) = amount p := by sorry

theorem scan_bound (hm : 1≤M) :
    (Scan.gates hm 0).length + 6*Scan.space M 0 ≤ 100000*allowance M := by sorry

theorem clock_bound (hm : 1≤M) :
    (Clock.gates hm).length + 6*Clock.room M ≤ 100018*allowance M ∧
    (Clock.fill hm).length + 6*Clock.bank M ≤ 200*allowance M := by sorry

theorem gate_bound (hm : 1≤M) (r d : ℕ) :
    amount (gates hm r d) ≤ 261000*allowance M := by sorry

theorem merge_bound (hm : 1≤M) (r d h : ℕ) :
    amount (merge hm r d h) ≤ 601000*allowance M := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Route Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Length and scratch-space accounting of the two complete path readers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Stage (allowance)
open RowExtensionPrinter
open InteractionLayerNext (chain)
variable {M : ℕ}

theorem readers (hm : 1≤M) :
    (enter hm).length + 6*inputRoom M ≤ 900*allowance M ∧
    (leave hm).length + 6*outputRoom M ≤ 900*allowance M ∧
    (changeBoth hm).length + 6*stageWidth M ≤ 2300*allowance M := by sorry

theorem route_cost (hm : 1≤M) :
    RecursiveCompiler.amount (route hm) ≤ 120000*allowance M := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Combined Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each rectangular encoder occurs once. Widening, tags, path
conversion, insertion, and the two clocks fit one local allowance. -/
set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform
open RowExtensionPrinter.Stage (header tagPos)
open RowRecursionPrint.Stage (allowance)
open Tail (Body)
open Direct (shrink frames frame_bound header_cost)
variable {M n r d h v c : ℕ}

theorem frame_bill (hm : 1≤M) (hn : 1≤n) (h : n≤M) (F : Body) :
    amount (openFrame hm hn F) ≤ amount F + 121000*allowance M := by sorry

theorem child_bill (hm : 1≤M) (hs : c≤2*M) (ha : 1≤RowRecursionChild.cap M c v) (E : Body) :
    amount (openChild hm c v ha E) ≤ amount E + 122000*allowance M := by sorry

theorem link_bill (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (E F : Body) :
    amount (link hm r d h v ha hb E F) ≤ amount E + amount F + AppendRoute.fee M := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Scope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A total binary printer for the two actual encoders and all
intervening ordinary gates, using the same request for the four calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform EffectiveLibraryBits
open RowExtensionPrinter.Stage (header_fast tagPos)
open InteractionLayerNext (Printed chain_printed)
open RowExtension.Integrated (fields fields_fast)
open RowRecursionPrice (width)
open Tail (Body)
open EffectiveLibraryBinary (nat_sub)
open Direct (guard_pos)
variable {M D H R V N : ℕ → ℕ} {E F T : ℕ → Body}

theorem open_print (m : Fast M) (n : Fast N) (hm : ∀ q, 1≤M q) (hn : ∀ q, 1≤N q) (hf : Printed F) :
    Printed (fun q => openFrame (hm q) (hn q) (F q)) := by sorry

theorem link_print (m : Fast M) (r : Fast R) (d : Fast D) (h : Fast H) (v : Fast V)
    (hm : ∀ q, 1≤M q) (ha : ∀ q, 1≤RowRecursionChild.cap (M q) (D q+H q) (V q))
    (hb : ∀ q, 1≤D q*V q) (he : Printed E) (hf : Printed F) :
    Printed (fun q => link (hm q) (R q) (D q) (H q) (V q) (ha q) (hb q) (E q) (F q)) := by sorry

def choose (M r d h v : ℕ) (E F : Body) :=
  link (M:=max 1 M) (guard_pos M) r (max 1 d) h (max 1 v)
    (le_min (guard_pos M) (Nat.mul_pos (lt_of_lt_of_le (guard_pos d) (Nat.le_add_right _ _)) (guard_pos v)))
    (Nat.mul_pos (guard_pos d) (guard_pos v)) E F

theorem choose_print (m : Fast M) (r : Fast R) (d : Fast D) (h : Fast H) (v : Fast V)
    (he : Printed E) (hf : Printed F) :
    Printed (fun q => choose (M q) (R q) (D q) (H q) (V q) (E q) (F q)) := by sorry

def work (E F : ℕ → Body) (z : ℕ) :=
  let a := fields z
  choose a.1 a.2.1 a.2.2 (z.unpair.2.unpair.2.unpair.1-z.unpair.2.unpair.1.unpair.2)
    (Direct.requested z) (E z) (F z)

theorem work_print (he : Printed E) (hf : Printed F) : Printed (work E F) := by sorry

def program (T E F : ℕ → Body) (z : ℕ) := joinBody T z (work E F z)

theorem program_printed (ht : Printed T) (he : Printed E) (hf : Printed F) :
    Printed (program T E F) := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Interface
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The requested fields yield the same gates in the binary construction
and the estimates. All references to encoders use their charged frames. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input width retained delta tolerance)
open RowExtension.Integrated (fields)
open Tail (Body)
variable {M r d h v L u s w N : ℕ} {A : ℝ}

theorem choose_eq (hm : 1≤M) (hd : 1≤d) (hv : 1≤v) (r h : ℕ) (E F : Body) :
    choose M r d h v E F =
      link hm r d h v (le_min hm (Nat.mul_pos (by omega) hv)) (Nat.mul_pos hd hv) E F := by sorry

theorem work_eq (x : Input L M u s w) (E F : ℕ → Body) (N : ℕ) :
    let d := 2*delta L u
    let v := width M u w
    let hd : 1≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hv := (RowRecursionPrice.width_ok x).1
    let z := pack N L M u s w
    work E F z = link hm (retained L u) d (s-u) v
      (le_min hm (Nat.mul_pos (by omega) hv)) (Nat.mul_pos hd hv) (E z) (F z) := by sorry

theorem work_bill (x : Input L M u s w) (E F : ℕ → Body) (N : ℕ) :
    let z := pack N L M u s w
    amount (work E F z) ≤ amount (E z)+amount (F z)+AppendRoute.fee M := by sorry

theorem errors (hL : 7≤(L:ℝ)) :
    6*tolerance A L+tolerance A L+tolerance A L ≤ Real.exp (-A*L) := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end
