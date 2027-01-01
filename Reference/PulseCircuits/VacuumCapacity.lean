import Reference.PulseCircuits.VacuaSockets
import Reference.PulseGeneration.BookPulseStep
import Reference.CircuitPrimitives.CountPhase
import Reference.AlphabetCircuits.ActiveKeysPulse

-- Pulse Slot Vacua Cap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual two-word Gaussian and correlated design entrance satisfies the same Cap used by the signed pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 255000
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

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

open HaarFinalParam (bits cut)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open ActiveKeys (dimension clockReady)

attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size

theorem cap (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (t : ClockInput A C (Fan.Request.input z))
    (he : Fan.Request.slots z = 2^groupBits z)
    (L : ActiveKeys.Sector z k) (R : ActiveKeys.Sector z l)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ActiveKeys.Cap A C u dual (memory u) z (Print.extra A u T z)
      (entrance A C u dual hu T Z z) t he L R (design u z hL) (key u z hL) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Sparse Cap Seed Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse design uses one letter inside each group and the same seed on both words. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation Control
open NandCompiler (zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open Fan.Request (limit level exponent dim)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open Vacua.Print (walk)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary (suffix_fast)
open scoped Classical
variable {k l z : ℕ} {A C a : ℝ} {dual : Bool} {T : ℕ → ℕ}

attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.input
  Fan.Request.limit Fan.Request.slots Fan.Request.depth

abbrev seedMemory (a : ℝ) (z : ℕ) := Prepare.effort (Fan.Request.exponent z + 0) (walk a z)

theorem seed_bits (z : ℕ) : bits (Fan.Request.level z) countPower (Fan.Request.dim z) = Fan.Request.exponent z+0 := by sorry

theorem seed_dim (z : ℕ) :
    2^Fan.Request.exponent z*2^0 = 2^bits (Fan.Request.level z) countPower (Fan.Request.dim z) := by sorry

def seedDesign (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) : Haar.Design (2^Fan.Request.exponent z*2^0) :=
  library.sampler (seed_dim z) hL a

def seedKey (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Fin (seedDesign a z hL).n → Bits (seedMemory a z) :=
  Prepare.sampledKey (p:=Fan.Request.exponent z) (w:=0) (seed_bits z) (seed_dim z) hL a

theorem seedKey_inj (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Function.Injective (seedKey a z hL) := by sorry

theorem seedDesign_good (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    (seedDesign a z hL).Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-((designCoefficient a:ℝ)*cut (Fan.Request.level z) countPower*Fan.Request.level z))) := by sorry

theorem seedMemory_fast (a : ℝ) : Fast (seedMemory a) := by sorry

theorem seed_positive (ha : 0 ≤ a) (z : ℕ) :
    0 < Prepare.seed (Fan.Request.exponent z + 0) (walk a z) := by sorry

def seedCore (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ) :
    Circuit (sparseData z + sparsePort A C a dual (seedMemory a) z) :=
  Prepare.loader (Fan.Request.limit z) (Fan.Request.exponent z + 0) (walk a z)
    (Port.size A C a dual (Fan.Request.input z)) (seed_positive ha z) dual

def seedCap (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ) :
    Circuit (sparseExtent A C a dual (seedMemory a) T z) :=
  place (flat _ (sparseResidue A a T z)) (seedCore A C a dual ha z)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The forward and inverse seed circuits are binary uniform with the full sparse work header.
Only the width of each coordinate's scratch space is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation Control
open NandCompiler (zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open Fan.Request (limit level exponent dim)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open Vacua.Print (walk)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary (suffix_fast)
open scoped Classical
variable {k l z : ℕ} {A C a : ℝ} {dual : Bool} {T : ℕ → ℕ}

attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.input
  Fan.Request.limit Fan.Request.slots Fan.Request.depth

theorem seedResidue_fast (A a : ℝ) (ht : Fast T) : Fast (sparseResidue A a T) := by sorry

theorem seedExtent_fast (A C a : ℝ) (dual : Bool) (ht : Fast T) :
    Fast (sparseExtent A C a dual (seedMemory a) T) := by sorry

theorem seedCore_uniform (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) :
    Uniform parameters (fun z => sparseData z + sparsePort A C a dual (seedMemory a) z)
      (seedCore A C a dual ha) := by sorry

theorem seedCap_uniform (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (ht : Fast T) :
    Uniform parameters _ (seedCap A C a dual ha T) ∧
    Uniform parameters _ (fun z => dagger (seedCap A C a dual ha T z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
