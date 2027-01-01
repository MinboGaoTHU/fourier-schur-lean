import Reference.Recursion.BrakeBill
import Reference.Recursion.RecursionNodeBatch
import Reference.Gaussian.StatePreparation

-- Recursive Compiler Relay Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Record a new failure only on the active branch. The three wires are the local test, the running stop bit and a fresh permanent flag. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

def post (xy : x≠y) (xz : x≠z) (yz : y≠z) : Circuit N :=
  [bitNot y] ++ triple x y z xy xz yz ++ [bitNot y] ++ [controlNot z y yz.symm]

theorem eight (xy : x≠y) (xz : x≠z) (yz : y≠z) : (post xy xz yz).length = 8 := by sorry

def tick (w : Bits N) (x y z : Fin N) : Bits N :=
  let hit := w x && !(w y)
  Function.update (Function.update w z hit) y (w y || hit)

theorem record (xy : x≠y) (xz : x≠z) (yz : y≠z) (w : Bits N) (hz : w z = false) :
    run (post xy xz yz) (ket w) = ket (tick w x y z) := by sorry

theorem asleep (xy : x≠y) (xz : x≠z) (yz : y≠z) (w : Bits N)
    (hy : w y = true) (hz : w z = false) : run (post xy xz yz) (ket w) = ket w := by sorry

theorem inactive (xy : x≠y) (xz : x≠z) (yz : y≠z) (w : Bits N)
    (hx : w x = false) (hz : w z = false) : run (post xy xz yz) (ket w) = ket w := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical locations. The new history wire is at the end, after the work registers, stop bit and previous history. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

abbrev index (D : ℕ) := (D+1)+(D+1)
abbrev room (D i : ℕ) := index D+1+i+1

def sense (D i p : ℕ) : Fin (room D i) := ⟨min p (index D-1),by unfold room index;omega⟩
def stop (D i : ℕ) : Fin (room D i) := ⟨index D,by unfold room;omega⟩
def slot (D i : ℕ) : Fin (room D i) := Fin.last (index D+1+i)

theorem earlier (D i p : ℕ) : sense D i p < stop D i := by sorry

theorem later (D i : ℕ) : stop D i < slot D i := by sorry

def write (D i p : ℕ) : Cell :=
  ⟨_,post (earlier D i p).ne ((earlier D i p).trans (later D i)).ne (later D i).ne⟩

theorem write_fee (D i p : ℕ) : (write D i p).2.length = 8 := by sorry

theorem write_run (w : Bits (room D i)) (hz : w (slot D i) = false) (p : ℕ) :
    run (write D i p).2 (ket w) =
      ket (tick w (sense D i p) (stop D i) (slot D i)) := by sorry

theorem write_off (w : Bits (room D i)) (hz : w (slot D i) = false)
    (hy : w (stop D i) = true) (p : ℕ) : run (write D i p).2 (ket w) = ket w := by sorry

theorem write_hit (w : Bits (room D i)) (hz : w (slot D i) = false)
    (hy : w (stop D i) = false) (p : ℕ) :
    let b := w (sense D i p)
    run (write D i p).2 (ket w) =
      ket (Function.update (Function.update w (slot D i) b) (stop D i) b) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Zero current flag and zero archive make the write operation exactly the identity on arbitrary earlier data. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

theorem margin (D i : ℕ) : D ≤ room D i := by sorry

theorem sense_at (h : p≤D) (i : ℕ) : (sense D i p).val = p := by sorry

theorem write_clean (hn : n ≤ p) (hp : p ≤ D) (i : ℕ) (ψ : Space n) :
    run (write D i p).2 (ReachPad ((hn.trans hp).trans (margin D i)) ψ) =
      ReachPad ((hn.trans hp).trans (margin D i)) ψ := by sorry

theorem write_map (hn : n ≤ p) (hp : p ≤ D) (i : ℕ) (ψ : Space n) :
    Maps (write D i p) ψ ψ 0 := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For each prefix the stop bit is the disjunction of the flags already written. No subsequent check changes an earlier flag. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}

def past (D i : ℕ) (q : Fin (i+1)) : Fin (room D i) :=
  ⟨index D+1+q.val,by unfold room;omega⟩

theorem past_last (D i : ℕ) : past D i (Fin.last i) = slot D i := by sorry

def ready (w : Bits (room D i)) : Prop :=
  w (slot D i) = false ∧
  (w (stop D i) = true ↔ ∃ q : Fin i, w (past D i q.castSucc) = true)

theorem prior (p : ℕ) (w : Bits (room D i)) (q : Fin i) :
    tick w (sense D i p) (stop D i) (slot D i) (past D i q.castSucc) =
      w (past D i q.castSucc) := by sorry

theorem prefix_test (p : ℕ) (w : Bits (room D i)) (hw : ready w) :
    let z := tick w (sense D i p) (stop D i) (slot D i)
    run (write D i p).2 (ket w) = ket z ∧
    (∀ q : Fin i, z (past D i q.castSucc) = w (past D i q.castSucc)) ∧
    (z (slot D i) = true ↔ w (sense D i p) = true ∧
      ∀ q : Fin i, w (past D i q.castSucc) = false) ∧
    (z (stop D i) = true ↔ ∃ q : Fin (i+1), z (past D i q) = true) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The stop update needs eight ordinary gates, also when the history index is supplied in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

theorem index_fast' (hf : Fast f) : Fast (fun q => index (f q)) := by sorry

theorem write_print (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Printed (fun q => write (f q) (g q) (h q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
