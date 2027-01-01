import FourierSchur.AlphabetCircuits.SparseFeesDigitalCost

-- Pulse Slot Wire Sparse Physical
section

/-! Actual sparse circuit closed around a uniformly generated signed clock at the binary row index. -/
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

abbrev sparsePrecision (A C : ℝ) (z : ℕ) := Timed.precision A C (Fan.Request.input z)

def sparseWrite (A C a : ℝ) (dual : Bool) (T B : ℕ → ℕ) (z i : ℕ) :=
  sparseLoad A C a dual T z (timeLoad (sparsePrecision A C z) (B z) i)

def sparsePhysical (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (G : ∀ c, Circuit (2*c+T c))
    (Q : Tape.Loader A C a dual) (J B : ℕ → ℕ) (z i : ℕ) :=
  Interlock.close (sparseWrite A C a dual T B z i) (SparseFees.machine A C a dual ha T G Q J z)

theorem sparseWrite_uniform (A C a : ℝ) (dual : Bool) (ht : Fast T) (hb : Fast B) :
    Uniform parameters _ (indexed (sparseWrite A C a dual T B)) := by
  have hp := (Timed.precision_fast A C).comp Fan.Request.input_fast
  exact sparseLoad_uniform (A:=A) (C:=C) a dual ht TMPair.unpair.fst
    (V:=fun i => timeLoad (sparsePrecision A C i.unpair.1) (B i.unpair.1) i.unpair.2)
    (indexed_load hp hb)

theorem sparsePhysical_uniform (ha : 0 ≤ a₁) (ht : Fast T) (hg : Uniform parameters _ G)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) (hb : Fast B) :
    let U := sparsePhysical A C a₁ dual ha T G Q J B
    Fast (SparseFees.machineWidth A C a₁ dual T) ∧ Uniform parameters _ (indexed U) ∧
      Uniform parameters _ (indexed (fun z i => dagger (U z i))) := by
  intro U
  obtain ⟨hw,hm,_⟩ := SparseFees.machine_uniform ha ht hg hQ hj
  have hh := sparseWrite_uniform A C a₁ dual ht hb
  have hu := TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hh (uniform_reindex hm TMPair.unpair.fst)) (TMAdjoint.uniform_dagger hh)
  exact ⟨hw,hu,TMAdjoint.uniform_dagger hu⟩

theorem sparseWrite_length (A C a : ℝ) (dual : Bool) (T B : ℕ → ℕ) (z i : ℕ) :
    (sparseWrite A C a dual T B z i).length =
      (timeLoad (sparsePrecision A C z) (B z) i).length :=
  sparseLoad_length A C a dual T z _

theorem sparseWrite_cost (A C a : ℝ) (dual : Bool) (T B : ℕ → ℕ) (z i : ℕ) :
    (sparseWrite A C a dual T B z i).length ≤ SparseFees.machineWidth A C a dual T z := by
  rw [sparseWrite_length]
  have he : 2*sparsePrecision A C z+4 ≤ labels A C z := Nat.le_add_left _ _
  exact (load_length _ _ _).trans (he.trans (Nat.le_add_left _ _))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
