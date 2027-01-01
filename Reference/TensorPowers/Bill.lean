import Reference.Uniformity.PositiveVariableMiddleFigureOrder

-- Main Tensor Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exactly four calls in the recursive range. At capacity one the branch is independent of the Fourier family. The second estimate includes all auxiliary wires. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open FourierSchur.Uniform (params)
open SchurSlice (W)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H L Q P : ℕ → ℕ}

def multiplicity (l : ℕ) := if l < 2 then 0 else 4

theorem single (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (ha : 2 ≤ a) (q : ℕ) :
    pvBypassSpace B (1,a,q) + (pvBypass U (1,a,q)).length ≤ 16*GateBounds.bits a := by sorry

theorem length_bound (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (p : ℕ)
    (hl : 1≤l) (ha : 2≤a) (hq : 10≤q) (D : Circuit n) (S : Circuit N) :
    (program U l a p q D S).length ≤ multiplicity l * (U (l,a,3*q)).length +
        2*pvBypassCharge l a q + 2*D.length + S.length := by sorry

theorem space_bound (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (p : ℕ)
    (hl : 1≤l) (ha : 2≤a) (hq : 10≤q) (D : Circuit n) (S : Circuit N) :
    wires B l a p q n N + (program U l a p q D S).length ≤
      multiplicity l * (B (l,a,3*q)+(U (l,a,3*q)).length) +
        4*result a p + 2*pvBypassCharge l a q + 2*(n+D.length) + (N+S.length) := by sorry

theorem inverse_length (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (p : ℕ)
    (hl : 1≤l) (ha : 2≤a) (hq : 10≤q) (D : Circuit n) (S : Circuit N) :
    (dagger (program U l a p q D S)).length ≤ multiplicity l * (U (l,a,3*q)).length +
        2*pvBypassCharge l a q + 2*D.length + S.length := by sorry

end FourierSchur.MainTensor

end
end
