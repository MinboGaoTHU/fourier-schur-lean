import Reference.Uniformity.RefinementMap
import Reference.AlphabetCircuits.DensePair

-- Main Horner Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Total physical width and length in the E.3 budget -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM MainShear
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

def programFee (F : Family τ) := 5000000000 * (30 + F.K)

theorem programFee_pos (F : Family τ) : 0 < programFee F := by sorry

theorem cap_estimate (F : Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hw : 0<w) :
    (cap F hn hw:ℝ) ≤ (30+F.K)*(n:ℝ)^τ*((w:ℝ)+(Nat.clog 2 n:ℝ)+1)^6 := by sorry

theorem program_cost (F : Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hp : 0<p)
    (hk : 2≤κ) (hd : d≤p) :
    ((room F hn hp hk d + (program F hn hp hk d).length:ℕ):ℝ) ≤
      ShearEndBudget.bound (programFee F) τ n p κ := by sorry

end FourierSchur.MainHorner

end
end
