import FourierSchur.Uniformity.RefinementMap
import FourierSchur.AlphabetCircuits.DensePair

-- Main Horner Cost
section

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

theorem programFee_pos (F : Family τ) : 0 < programFee F := by
  have := F.pos
  unfold programFee
  positivity

theorem cap_estimate (F : Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hw : 0<w) :
    (cap F hn hw:ℝ) ≤ (30+F.K)*(n:ℝ)^τ*((w:ℝ)+(Nat.clog 2 n:ℝ)+1)^6 := by
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith [Rank.two_le_omega])
  unfold cap
  rw [Nat.cast_add,add_mul,add_mul]
  apply add_le_add _ (F.bound hn hw)
  push_cast
  rw [show 30*((w:ℝ)+1)^2*(n:ℝ)*(n:ℝ) = 30*(n:ℝ)^2*((w:ℝ)+1)^2 by ring]
  apply mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num)) _ (by positivity) (by positivity)
  exact (pow_le_pow_right₀ (show 1 ≤ (w:ℝ)+1 by simp) (by decide : 2≤6)).trans
    (pow_le_pow_left₀ (by positivity) (by simp) _)

theorem program_cost (F : Family τ) (hτ : Rank.omega < τ) (hn : 0<n) (hp : 0<p)
    (hk : 2≤κ) (hd : d≤p) :
    ((room F hn hp hk d + (program F hn hp hk d).length:ℕ):ℝ) ≤
      ShearEndBudget.bound (programFee F) τ n p κ := by
  have h₀ := F.pos
  have ht : 1 ≤ (parameter n p κ:ℝ) := by
    exact_mod_cast (show 1 ≤ parameter n p κ by unfold parameter; omega)
  have h₁ : ((1600+520*depth κ:ℕ):ℝ) ≤ 5000*(parameter n p κ:ℝ) := by
    exact_mod_cast (show 1600+520*depth κ ≤ 5000*parameter n p κ by unfold depth parameter; omega)
  have h₂ : (work p κ d:ℝ)+(Nat.clog 2 n:ℝ)+1 ≤ 10*(parameter n p κ:ℝ)^2 := by
    exact_mod_cast (show work p κ d+Nat.clog 2 n+1 ≤ 10*parameter n p κ^2 by
      have := ShearGatesBudget.work_bound (κ:=κ) (n:=n) hd
      omega)
  apply (Nat.cast_le.mpr (cap_program F hn hp hk d)).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul h₁ (cap_estimate F hτ hn (work_pos p κ d)) (by positivity) (by positivity)).trans

  calc
    _ ≤ 5000*(parameter n p κ:ℝ) * ((30+F.K)*(n:ℝ)^τ*(10*(parameter n p κ:ℝ)^2)^6) := by gcongr
    _ = programFee F * (n:ℝ)^τ * (parameter n p κ:ℝ)^13 := by unfold programFee; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 13≤22))
      (mul_nonneg (programFee_pos F).le (by positivity))

end FourierSchur.MainHorner

end
end
