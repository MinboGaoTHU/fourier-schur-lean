import Reference.CircuitAssembly.Horner
import Reference.Workspace.Rate

-- Main Horner Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform physical implementation with quadratic workspace of the middle shear of Algorithm 8.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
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

open MainShearEnd.Compact (circuit)
open ElementarySize (IsPolynomial)
open ShearEndEncoder (threshold)
variable {A c R : ℝ}

def shearWidth (F : MainSpace.Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :=
  frameWidth L a p κ (MainShearEnd.scratch D a κ) (MainShearEnd.Compact.extra F (dim_pos ha) hp hk d)

def shear (F : MainSpace.Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :
    Circuit (shearWidth F D ha hp hk L d) :=
  framed ha L (circuit F D (dim_pos ha) hp hk d)

attribute [local irreducible] MainShearEnd.encode MainShearEnd.scratch MainTensor.shearAction framed TensorCall.state MainShearEnd.Compact.extra MainShearEnd.Compact.circuit
theorem shear_ok [NeZero L] (F : MainSpace.Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ)
    (d : ℕ) (hl : L≤a^2) (hA : 0≤A) (hL : 1≤R) (hn : (a:ℝ)≤Real.exp (c*R))
    (he : threshold A c * R ≤ (κ:ℝ)) :
    MainTensor.shearAction L p d ha (shear F D ha hp hk L d) (Real.exp (-A*R)) := by sorry

theorem shear_cost (F : MainSpace.Family τ) (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ a p κ L d (ha : 2≤a) (hp : 0<p) (hk : 2≤κ),
      L≤a^2 → d≤p → bits (modes a) ≤ κ+1 →
      ((shearWidth F D ha hp hk L d + (shear F D ha hp hk L d).length : ℕ):ℝ) ≤
        (a:ℝ)^τ * (P (parameter a p κ):ℝ) := by sorry

theorem shearWidth_fast (F : MainSpace.Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Small u) (hκ : Small e) (hd : Small r)
    (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i) :
    Fast (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by sorry

theorem shear_print (F : MainSpace.Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Small u) (hκ : Small e) (hd : Small r)
    (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i)
    (hv : ∀ i, bits (modes (f i)) ≤ e i+1) :
    Uniform parameters (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear F D (ha i) (h₁ i) (hk i) (l i) (r i)) := by sorry

theorem shear_width_cost (F : MainSpace.Family τ) (D : Driver) :
    ∃ P, IsPolynomial P ∧ ∀ a p κ L d (ha : 2≤a) (hp : 0<p) (hk : 2≤κ),
      L≤a^2 → d≤p → bits (modes a) ≤ κ+1 →
      shearWidth F D ha hp hk L d ≤ a^2 * P (parameter a p κ) := by sorry

end FourierSchur.MainHorner.Compact

end
end
