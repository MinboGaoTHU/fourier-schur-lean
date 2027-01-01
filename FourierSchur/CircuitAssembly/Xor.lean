import FourierSchur.Workspace.Core
import FourierSchur.CollectiveSwaps.WideBranches
import FourierSchur.Workspace.Ledger
import FourierSchur.MatrixMultiplication.Cost

-- Main Xor
section

/-! Shared scratch-space gates, bounded iteration and inverse pairs. -/

end

-- Main Horner Grid Program
section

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
    max p κ ≤ (codec F G).length := by
  rw [codec,bridge_length _ G.pos]
  refine le_trans ?_ (Nat.le_add_left _ _)
  have h (w : ℕ) : w ≤ span n w :=
    (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_left _ hn)
  have hp := h p
  have hk := h (2*κ)
  unfold regWidth planeWidth size
  omega

theorem program_binary (F : Family τ) (hf : Fast f) (hp : Fast u) (hκ : Fast e)
    (hd : Fast r) (hn : ∀ i, 0 < f i) (h₁ : ∀ i, 0 < u i) (hk : ∀ i, 2 ≤ e i)
    (hr : ∀ i, r i ≤ u i) :
    Uniform parameters (fun i => room F (hn i) (h₁ i) (hk i) (r i))
      (fun i => program F (hn i) (h₁ i) (hk i) (r i)) := by
  refine binary_grid
    (w:=fun i _ _ h k d => room F (hn i) h k d)
    (fun i _ _ h k d => program F (hn i) h k d)
    (fun i p κ h k d => reg_copies (hn i) p κ (forward F (hn i) h k d) (backward F (hn i) h k d)) ?_
    hp hκ hd h₁ hk hr
  intro g a b c hg ha hb hc h k
  exact program_print F (hf.comp hg) ha hb hc (fun i => hn (g i)) h k

theorem program_reverse (F : Family τ) (hn : 0 < n) (hp : 0 < p)
    (hk : 2 ≤ κ) (d : ℕ) (x : Reg n p (2*κ)) :
    run (dagger (program F hn hp hk d)) (basisPad (room F hn hp hk d) (reg x)) =
      basisPad (room F hn hp hk d)
        (reg ((relative (control κ d (work p κ d)) (2*κ)).symm x)) := by
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq]
  rw [program_run,Equiv.apply_symm_apply]

end FourierSchur.MainHorner

end
end
