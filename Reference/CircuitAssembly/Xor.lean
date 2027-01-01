import Reference.Workspace.Core
import Reference.CollectiveSwaps.WideBranches
import Reference.Workspace.Ledger
import Reference.MatrixMultiplication.Cost

-- Main Xor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Shared scratch-space gates, bounded iteration and inverse pairs. -/

end

-- Main Horner Grid Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printing of the exact finite grid permutation. The arithmetic
scratch space is recycled and no promise on the matrix is needed for
either direction. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.MainHorner

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (span Family)
open ShearGatesCost (Reg)
open ShearGatesPhysical (relative)
open ShearGatesHorner (control)
open ShearGatesBudget (work)
variable {n p d κ : ℕ} {τ : ℝ} {f u e r : ℕ → ℕ}

theorem reg_copies (hn : 0 < n) (p κ : ℕ)
    (F G : BinaryMap (regWidth n p (2*κ)) (regWidth n p (2*κ))) :
    max p κ ≤ (codec F G).length := by sorry

theorem program_binary (F : Family τ) (hf : Fast f) (hp : Fast u) (hκ : Fast e)
    (hd : Fast r) (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => room F (hn i) (h₁ i) (hk i) (r i))
      (fun i => program F (hn i) (h₁ i) (hk i) (r i)) := by sorry

theorem program_reverse (F : Family τ) (hn : 0 < n) (hp : 0 < p)
    (hk : 2 ≤ κ) (d : ℕ) (x : Reg n p (2*κ)) :
    run (dagger (program F hn hp hk d)) (basisPad (room F hn hp hk d) (reg x)) =
      basisPad (room F hn hp hk d)
        (reg ((relative (control κ d (work p κ d)) (2*κ)).symm x)) := by sorry

end FourierSchur.MainHorner

end
end
