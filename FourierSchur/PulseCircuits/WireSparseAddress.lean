import FourierSchur.PulseGeneration.BookPulseStep

-- Pulse Slot Wire Sparse Address
section

/-! Exact chronological addresses of sparse cells in the manufactured command header bank. -/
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

open Interlock.Packet (ClockInput Times)
open GridTensorCore (read read_at)

abbrev sparseDigit (A C : ℝ) (z : ℕ) :=
  Fin (All.digits A C (Tape.request (Fan.Request.input z)))

abbrev sparseOuter (A a : ℝ) (dual : Bool) (z : ℕ) :=
  Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))

variable {h : sparseDigit A C z} {o : sparseOuter A a₁ dual z}
variable {θ : Times A C a₁ dual (Fan.Request.input z)}

theorem sparseBase_bound (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z) :
    sparseBase A a₁ dual z h.val o.val + sparseBlock A a₁ z ≤
      Port.extra A C a₁ dual (Fan.Request.input z) := by
  unfold sparseBase sparseBlock sparseCount Port.extra Fan.Request.depth Fan.Request.level
  unfold Tape.index All.cells
  rw [All.stride_eq,← Nat.succ_mul,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (All.block_lt h.isLt o.isLt))

def sparseBank (θ : Times A C a₁ dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z) :
    Bits (sparseBlock A a₁ z) :=
  Interlock.takeWord (sparseBase_bound h o)
    (Port.snapshot A C a₁ dual (Fan.Request.input z) t θ)

theorem sparseTake_read (u : Bits (m*c)) (ha : t+n*c ≤ m*c)
    (i : Fin n) (j : Fin m) (he : t + c*i.val = c*j.val) :
    read (Hot.rows n c) (Interlock.takeWord ha u) i = read (Hot.rows m c) u j := by
  funext l
  rw [read_at,read_at,Interlock.takeWord]
  apply congrArg u
  apply Fin.ext
  change t + (l.val+c*i.val) = l.val+c*j.val
  omega

theorem sparseBank_read (θ : Times A C a₁ dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (h : sparseDigit A C z) (o : sparseOuter A a₁ dual z)
    (i : Fin (sparseCount z)) :
    read (Hot.rows (sparseCount z) (span (Fan.Request.depth A a₁ z))) (sparseBank θ t h o) i =
      read (Hot.rows (Fan.Request.count A C a₁ dual z) (span (Fan.Request.depth A a₁ z)))
        (Port.snapshot A C a₁ dual (Fan.Request.input z) t θ) (All.address h o i) := by
  apply sparseTake_read (Port.snapshot A C a₁ dual (Fan.Request.input z) t θ)
    (sparseBase_bound h o) i (All.address h o i)
  unfold sparseBase sparseBlock sparseCount Fan.Request.level Fan.Request.depth All.address
  simp only [All.stride_eq]
  ring

theorem sparseChoice_trace (dual : Bool) (y : ℝ) (i : Fin (sparseCount z)) :
    sparseChoice z i.val = PulseGrid.traceLabels (Fan.Request.level z) dual y i.val :=
  (PulseAddress.trace_choice (L:=Fan.Request.level z) dual y i.isLt).symm

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
