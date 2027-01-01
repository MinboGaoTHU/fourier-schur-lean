import Reference.TensorPowers.Action
import Reference.TensorPowers.SegmentStage
import Reference.Workspace.Step
import Reference.MatrixMultiplication.Bill

-- Main Horner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform physical implementation of the middle shear of Algorithm 8.1 -/
set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform MainShear
open MainShearEnd (modes widthAll)
open TensorCall (Header state Sample controlled)
open ShearEndJoint (State operator)
open ShearGatesWords (Block)
open ShearGatesBudget (parameter)
open BitCircuit (width)
open TensorPad (T)
open scoped Classical ShearGatesPhysical
variable {a p κ t b L d : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

open MainCount (Driver)
open LinearOccupationSort (bits)

open MainShearEnd (circuit)
open ElementarySize (IsPolynomial)
open ShearEndEncoder (threshold)
variable {A c R : ℝ}

attribute [local irreducible] MainShearEnd.encode MainShearEnd.scratch MainTensor.shearAction framed TensorCall.state
attribute [local irreducible] MainShearEnd.extra MainShearEnd.circuit
theorem shear_ok [NeZero L] (F : Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ)
    (d : ℕ) (hl : L≤a^2) (hA : 0≤A) (hL : 1≤R) (hn : (a:ℝ)≤Real.exp (c*R))
    (he : threshold A c * R ≤ (κ:ℝ)) :
    MainTensor.shearAction L p d ha (shear F D ha hp hk L d) (Real.exp (-A*R)) := by sorry

theorem shear_cost (F : Family τ) (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ a p κ L d (ha : 2≤a) (hp : 0<p) (hk : 2≤κ),
      L≤a^2 → d≤p → bits (modes a) ≤ κ+1 →
      ((shearWidth F D ha hp hk L d + (shear F D ha hp hk L d).length : ℕ):ℝ) ≤
        (a:ℝ)^τ * (P (parameter a p κ):ℝ) := by sorry

theorem shearWidth_fast (F : Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Small u) (hκ : Small e) (hd : Small r)
    (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i) :
    Fast (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by sorry

theorem shear_print (F : Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Small u) (hκ : Small e) (hd : Small r)
    (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i)
    (hv : ∀ i, bits (modes (f i)) ≤ e i+1) :
    Uniform parameters (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by sorry

end FourierSchur.MainHorner

end
end
