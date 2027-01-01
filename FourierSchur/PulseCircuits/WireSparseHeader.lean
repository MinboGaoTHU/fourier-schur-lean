import FourierSchur.PulseCircuits.WireSparseAddress

-- Pulse Slot Wire Sparse Header
section

/-! The selected bank contains the physical trace labels and exact command values. -/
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

open OriginalAlphabet.Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
variable {θ : Times A C a₁ dual (Fan.Request.input z)}

theorem sparseBank_header (hr : Commands.Records A C a₁ dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (i : Fin (PulseAddress.total (All.L (Tape.request (Fan.Request.input z))))) :
    let j := All.address h o i
    let L := All.L (Tape.request (Fan.Request.input z))
    let y := Select.chosenTime A C a₁ dual (Fan.Request.input z) t h o
    let q := PulseGrid.traceLabels L dual y i.val
    let w := Port.values A C a₁ dual (Fan.Request.input z) t θ j
    read (Hot.rows (sparseCount z) (span (Fan.Request.depth A a₁ z))) (sparseBank θ t h o) i =
      BitCircuit.code (PulseSlot.header dual q w) := by
  have hh := Port.header_at hr t h o i
  have hu := sparseBank_read θ t h o i
  dsimp only [Fan.Request.count,Fan.Request.depth,sparseCount,Fan.Request.level] at hu ⊢
  dsimp only at hh
  exact hu.trans hh

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
