import Reference.Recursion.BrakeCompute
import Reference.Permutations.RegisterInitialization
import Reference.Permutations.PreparationError
import Reference.CollectiveSwaps.Paths
import Reference.Interactions.WindowMarks

-- Recursive Compiler Brake Value
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained collision branch is included in the coherent error bound. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.StopLoop
open PermutationPreparation
open Model NandCompiler
open InitLayout (Input Index)
open InitLaunch (Domain)
open InitPacking (Out addr)
open Tableaux (Word)
open RowHalvingPrint (pairBits enc state)
open scoped Classical Matrix
variable {M d r v N : ℕ}

def tagColumn (hm : 2≤M) (hd : 2≤d) :=
  PermutationPreparation.column hd (launch hm hd).2 (launch_in hm hd) (launch_pair hm hd)

theorem tag_at (hm : 2≤M) (hd : 2≤d) (z : Index M) (x : Word z.1.val d) :
    tagColumn hm hd (InitPacking.addr ⟨z,x⟩) =
      run (launch hm hd).2 (ReachPad (launch_in hm hd) (ket (PermutationPreparation.entry hd z x))) := by sorry

theorem tag_input (hm : 2≤M) (hd : 2≤d) (a : Input M) :
    ∑ z, (InitCoherent.start M d *ᵥ a.val) z • tagColumn hm hd z =
      run (launch hm hd).2 (ReachPad (launch_in hm hd) (PermutationPreparation.sample hd a)) := by sorry

theorem tag_target (hm : 2≤M) (hd : 2≤d) (hr : r≤d) (a : Domain M r v) :
    ∑ z, (InitCoherent.target M d *ᵥ a.val.val) z • tagColumn hm hd z =
      ReachPad (launch_pair hm hd) (RowHalvingPrint.state hd hr 1 a) := by sorry

theorem tag_error (hm : 2≤M) (hd : M≤d) (hr : r≤d) (a : Domain M r v) :
    ‖run (launch hm (hm.trans hd)).2
          (ReachPad (launch_in hm (hm.trans hd)) (PermutationPreparation.sample (hm.trans hd) a.val)) -
        ReachPad (launch_pair hm (hm.trans hd)) (RowHalvingPrint.state (hm.trans hd) hr 1 a)‖ ≤
      4*(M:ℝ)/Real.sqrt d := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Rest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The first physical sampleCell of Algorithm 5.3, driven by the same job key
as all subsequent rounds. All gates, including their dagger, have the TM
printer of Definition 2.1. The output error includes every collision. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.StopLoop
open PermutationPreparation
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open InteractionLayerNext (Printed chain chain_printed)
open RowHalvingPrint (explicitJ state small_clog)
open RowHalvingScale (base)
open PermutationNetwork (job)
open RowRecursionPrice (tolerance)
open RecursiveCompiler (Maps)
open InitLaunch (Domain)
open InitSchedule (size precision fits)
variable {M d L r v A : ℕ} {f g : ℕ → ℕ}

def seed (hm : 2≤M) (hd : 2≤d) : Σ n, Circuit n :=
  chain ⟨PermutationPreparation.room M d d, prepare hm hd d⟩ (launch hm hd)

theorem seed_printed (hf : Fast f) (hg : Fast g)
    (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    Printed (fun j => seed (hn j) (hd j)) := by sorry

theorem seed_run (hm : 2≤M) (hd : M≤d) (hr : r≤d) (x : Domain M r v) :
    Maps (seed hm (hm.trans hd)) (InitWires.src x.val)
      (state (hm.trans hd) hr 1 x) (5*(M:ℝ)/Real.sqrt d) := by sorry

def sampleCell (M d : ℕ) := seed (le_max_left 2 M) (le_max_left 2 d)

theorem sampleCell_eq (hm : 2≤M) (hd : 2≤d) : sampleCell M d = seed hm hd := by sorry

def sampler (z : ℕ) := sampleCell (capacity z) (dimension z)

theorem sampler_printed : Printed sampler := by sorry

theorem sampler_job (L M r v A i : ℕ) :
    sampler (job L M r v A i) = sampleCell M (alphabet L M r A) := by sorry

theorem sampled (hm : 2≤M) (hr : 0<r) (hs : r≤M) (i : ℕ) (hl : 2≤L)
    (A : ℕ) (x : Domain M r v) :
    Maps (sampler (job L M r v A i)) (InitWires.src x.val)
      (state (hm.trans (big L M A hr)) (hs.trans (big L M A hr)) 1 x) (tolerance A L) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Resource bound on the same sampleCell printed and run in the seed. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.StopLoop
open PermutationPreparation
open Model InteractionLayerNext PermutationNetwork
open RowHalvingPrint (initialWidth)
variable {M d L r v A b : ℕ}

theorem seed_budget (hm : 2≤M) (hd : 2≤d) (hb : d+M≤2^b) :
    (seed hm hd).2.length + 6*(seed hm hd).1 ≤ 10^10*volume M b := by sorry

theorem sampler_budget (hm : 2≤M) (hr : 0<r) (L v A i : ℕ) :
    let u := sampler (job L M r v A i)
    u.2.length + 6*u.1 ≤ 10^10*M*(initialWidth L M r A+1)^3 := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end
