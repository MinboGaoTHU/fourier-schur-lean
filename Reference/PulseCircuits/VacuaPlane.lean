import Reference.PulseCircuits.VacuaStability
import Reference.PulseCircuits.VacuaPrint
import Reference.PulseGeneration.RouteSwitchUniform

-- Pulse Slot Vacua Plane
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete physical Gaussian plane with the same printed gate list, with all scratch accounted for. -/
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

def plane (g r κ : ℕ) : Space (g*bytes r κ) :=
  transport (layout g r κ) (VacuumGrid.bank κ g r)

theorem plane_as_sum (g r κ : ℕ) :
    plane g r κ = ∑ z : Axis g r → ZMod (2^κ),
      VacuumGrid.bank κ g r (PulseCompact.gridCode z) • ket (field z) := by sorry

theorem plane_as_cast (g r κ : ℕ) :
    transport (finCongr (planeWidth g r κ))
      (transport (GridPrinter.rename (index g r) κ) (VacuumGrid.bank κ g r)) =
    plane g r κ := by sorry

def install (m g r c a : ℕ)
    (h : m+(dim g r*(2*c)+dim g r*a) ≤ N) (C : Circuit (2*c+a)) :=
  fill m h (Print.assemble (dim g r) (2*c) a C)

theorem install_count (h : m+(dim g r*(2*c)+dim g r*a) ≤ N) (C : Circuit (2*c+a))
    (hp : 0 < c) :
    (install m g r c a h C).length = dim g r * (C.length + 2) := by sorry

theorem install_run (h : m+(dim g r*(2*c)+dim g r*a) ≤ N) (hm : m ≤ N)
    (hn : m+g*bytes r (2*c) ≤ N) (C : Circuit (2*c+a)) (x : Space m)
    (hc : ‖run C (ket (zeros (2*c+a))) - Model.clean (2*c) a (VacuumGrid.oneLine (2*c))‖ ≤
      5 * Grid.spacing (2^(2*c))) :
    ‖run (install m g r c a h C) (ReachPad hm x) -
        ReachPad hn (withSeed x (plane g r (2*c)))‖ ≤ VacuumGrid.prepError c g r * ‖x‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end
