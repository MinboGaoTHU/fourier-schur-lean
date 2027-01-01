import FourierSchur.PulseGeneration.RouteStandalone
import FourierSchur.PulseGeneration.PathSwitch
import FourierSchur.PulseCircuits.VariableRepeat

-- Pulse Slot Masked Latch
section

/-! Save the incoming set bit, then use its conjunction with occupancy
as the Walsh control. The final bit is the only clean local scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

def topBit (n : ℕ) : Fin (n+3) := ⟨n,by omega⟩
def activeBit (n : ℕ) : Fin (n+3) := ⟨n+1,by omega⟩
def savedBit (n : ℕ) : Fin (n+3) := ⟨n+2,by omega⟩

theorem ts (n : ℕ) : topBit n ≠ savedBit n := by simp [topBit,savedBit]
theorem at' (n : ℕ) : activeBit n ≠ topBit n := by simp [activeBit,topBit]
theorem as' (n : ℕ) : activeBit n ≠ savedBit n := by simp [activeBit,savedBit]

def latch (n : ℕ) : Circuit (n+3) :=
  [controlNot (topBit n) (savedBit n) (ts n)] ++
  [controlNot (savedBit n) (topBit n) (ts n).symm] ++
  triple (activeBit n) (savedBit n) (topBit n) (as' n) (at' n) (ts n).symm

def toggle (n : ℕ) : Circuit (n+3) :=
  [controlNot (activeBit n) (topBit n) (at' n)]

def field (x : Bits n) (s : Bool) : Bits (n+1) := join x (fun _ : Fin 1 => s)
def cell (x : Bits n) (s o u : Bool) : Bits (n+3) := field (field (field x s) o) u

theorem ctop (x : Bits n) (s o u : Bool) : cell x s o u (topBit n) = s := by
  unfold cell field
  change join _ _ (left (n+2) 1 (left (n+1) 1 (right n 1 0))) = _
  rw [join_left,join_left,join_right]

theorem cactive (x : Bits n) (s o u : Bool) : cell x s o u (activeBit n) = o := by
  unfold cell field
  change join _ _ (left (n+2) 1 (right (n+1) 1 0)) = _
  rw [join_left,join_right]

theorem csaved (x : Bits n) (s o u : Bool) : cell x s o u (savedBit n) = u := by
  unfold cell field
  change join _ _ (right (n+2) 1 0) = _
  rw [join_right]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
