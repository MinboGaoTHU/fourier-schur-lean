import Reference.PulseCircuits.WireSparsePhysical

-- Pulse Slot Wire Sparse Fan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At the public fan request the sparse word physically occupies exactly the packet width. Both annotation registers are charged. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size Masked.total

def sparseFanWidth (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  SparseFees.machineWidth (fanAccuracy A r) (precisionFactor u) u dual T (fan z)

def sparseWork (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :=
  sparseExtent (fanAccuracy A r) (precisionFactor u) u dual (seedMemory u) T (fan z) +
    (2*fanBits A r u z+4)

theorem sparseWord_eq (z : ℕ) : SparseFees.wordWidth z = ActiveKeys.rawWidth z := by sorry

theorem sparseFan_labels (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ) :
    labels (fanAccuracy A r) (precisionFactor u) (fan z) = fanData z + (2*fanBits A r u z+4) := by sorry

theorem sparse_split (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    dataWidth (sites z) (high z) (low z) + sparseWork A r u T dual z =
      sparseFanWidth A r u T dual z := by sorry

theorem sparseWork_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (sparseWork A r u T dual) := by sorry

theorem sparseFanWidth_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) (dual : Bool) :
    Fast (sparseFanWidth A r u T dual) := by sorry

theorem sparseFanWidth_le (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    sparseFanWidth A r u T dual z ≤
      2*sparseExtent (fanAccuracy A r) (precisionFactor u) u dual (seedMemory u) T (fan z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
