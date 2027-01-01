import FourierSchur.PulseCircuits.VacuaPlane

-- Pulse Slot Vacua Joint
section

/-! Joint preparation on one gate list. The second action starts after the reserved time tape and can entangle with the first action only through its input. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim field layout planeWidth index)
open Fan (bytes)
variable {N : ℕ}

open SmallUniform (widen widen_run widen_length)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

def joint (m n : ℕ) (hp : m ≤ N) (hq : m+n+b ≤ N) (U : Circuit m) (V : Circuit b) :=
  widen hp U ++ fill (m+n) hq V

theorem joint_length (hp : m ≤ N) (hq : m+n+b ≤ N) (U : Circuit m) (V : Circuit b) :
    (joint m n hp hq U V).length = U.length + V.length := by
  rw [joint,List.length_append,widen_length,fill_length]

theorem joint_uniform {M T B W : ℕ → ℕ} {U : ∀ i, Circuit (M i)} {V : ∀ i, Circuit (B i)}
    (ha : Fast (fun i => M i+T i)) (hw : Fast W) (hp : ∀ i, M i ≤ W i)
    (hq : ∀ i, M i+T i+B i ≤ W i)
    (hu : Uniform parameters M U) (hv : Uniform parameters B V) :
    let P := fun i => joint (M i) (T i) (hp i) (hq i) (U i) (V i)
    Uniform parameters W P ∧ Uniform parameters W (fun i => dagger (P i)) := by
  have h := TMAdjoint.uniform_append (SmallUniform.widen_uniform hu hw hp) (fill_uniform ha hw hq hv)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

theorem joint_run (hp : m ≤ N) (ht : m+n ≤ N) (hq : m+n+b ≤ N)
    (U : Circuit m) (V : Circuit b) (x y : Space m) (hu : run U x = y) :
    run (joint m n hp hq U V) (ReachPad hp x) =
    run (fill (m+n) hq V) (ReachPad ht (Model.clean m n y)) := by
  rw [joint,run_append,widen_run,hu,← ReachPad_add,ReachPad_comp]

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Joint Bound
section

/-! Preservation of the norm on every branch of the two occupied words. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim field layout planeWidth index)
open Fan (bytes)
variable {N : ℕ}

open SmallUniform (widen widen_run widen_length)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

theorem joint_bound (hp : m ≤ N)
    (hq : m+n+(dim g r*(2*c)+dim g r*a) ≤ N) (hr : m+n+g*bytes r (2*c) ≤ N)
    (U : Circuit m) (C : Circuit (2*c+a)) (x y : Space m)
    (hu : run U x = y) (hc : ‖run C (ket (zeros (2*c+a))) -
      Model.clean (2*c) a (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ‖run (joint m n hp hq U (Print.assemble (dim g r) (2*c) a C)) (ReachPad hp x) -
      ReachPad hr (withSeed (Model.clean m n y) (plane g r (2*c)))‖ ≤
      VacuumGrid.prepError c g r * ‖x‖ := by
  have ht : m+n ≤ N := (Nat.le_add_right _ _).trans hr
  have hn : ‖Model.clean m n y‖ = ‖x‖ := by
    rw [LinearIsometry.norm_map,← hu,LinearIsometryEquiv.norm_map]
  rw [joint_run hp ht hq U _ x y hu,← hn]
  exact install_run (g:=g) (r:=r) (c:=c) (a:=a) hq ht hr C (Model.clean m n y) hc

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end
