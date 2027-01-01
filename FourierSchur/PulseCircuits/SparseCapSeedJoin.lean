import FourierSchur.PulseCircuits.SparseCapSeedAction

-- Pulse Slot Sparse Cap Seed Join
section

/-! Full clock and mask coherence with the actual stamp program, in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation Control
open NandCompiler (zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open Fan.Request (limit level exponent dim)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open Vacua.Print (walk)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary (suffix_fast)
open scoped Classical
variable {k l z : ℕ} {A C a : ℝ} {dual : Bool} {T : ℕ → ℕ}

attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.input
  Fan.Request.limit Fan.Request.slots Fan.Request.depth

open ActiveKeys (Stamp Clocks)
open SparseFees (Branches labels sparseStamp)
open OriginalAlphabet.Retained
open scoped InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Fan.Request.exponent sparseExtent sparsePort sparseData
  seedStart sparseStamp
variable {j : ℕ}

theorem sparseBranch_join (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (x y : sparseFamily A C z j) (U : Circuit (sparseExtent A C a dual (seedMemory a) T z))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ i : sparseBranchIndex A C z,
      ‖run U (sparseBranch A C a dual T z hj hw x i) -
        sparseBranch A C a dual T z hj hw y i‖ ≤ ‖x i.1 i.2‖ * δ) :
    let B := sparseBundle A C a dual T z hj hw
    let G := (sparseStamp A C a dual (seedMemory a) T z).protect U
    ‖run G (B x) - B y‖ ≤ Real.sqrt (∑ t, ‖x t‖^2) * δ ∧
      ‖run (dagger G) (B y) - B x‖ ≤ Real.sqrt (∑ t, ‖x t‖^2) * δ := by
  intro B G
  rw [← sparseBranch_energy]
  unfold B sparseBundle G
  let u : sparseBranchIndex A C z → Bits (labels A C z) := fun i => Stamp.tagWord i.2 i.1
  have hu : Function.Injective u := Stamp.tag_injective (Fan.Request.limit z)
    (Fan.Request.exponent z) 0 (Timed.clock A C (Fan.Request.input z))
  with_reducible exact (Stamp.protect_estimate (sparseStamp A C a dual (seedMemory a) T z) U u hu
    (sparseBranch A C a dual T z hj hw x) (sparseBranch A C a dual T z hj hw y)
    (sparseBranch_stamped A C a dual T z hj hw x) (sparseBranch_stamped A C a dual T z hj hw y)
    (fun i => ‖x i.1 i.2‖) hδ hx)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
