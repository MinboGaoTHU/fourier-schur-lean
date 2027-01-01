import FourierSchur.PulseCircuits.VacuaSockets
import FourierSchur.PulseGeneration.BookPulseStep
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.AlphabetCircuits.ActiveKeysPulse

-- Pulse Slot Vacua Cap
section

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
      (entrance A C u dual hu T Z z) t he L R (design u z hL) (key u z hL) := by
  intro v
  have hc := hz (depth A u z) (le_trans (by omega : 2 ≤ Fan.Request.level z)
    (Print.precision_level A u z))
  have h := injection (n:=Fan.Request.count A C u dual z) (c:=depth A u z)
    (a:=T (depth A u z)) (m:=Commands.size A C u dual (Fan.Request.input z)) (s₀:=memory u z)
    L R dual (design u z hL) (key u z hL) (clockReady A C u dual (Fan.Request.input z) t) v
    (Request.capacity z) (Request.rounds z) (Rack.workspace A u z) he
    (ActiveKeys.extra A C u dual (memory u) z (Print.extra A u T z)) (room_first A C u dual T z) (room_second A C u dual T z)
    (Print.sampler A C u dual hu z) (Z (depth A u z)) (sample_act A C u dual hu z hL t L R v) hc
  rw [ActiveKeys.fresh,ActiveKeys.bare,ReachPad_comp]
  have ep : (ActiveKeys.blank_room A C u dual (memory u) z).trans
      (ActiveKeys.extra A C u dual (memory u) z (Print.extra A u T z)) =
      room_first A C u dual T z := rfl
  rw [ep]
  unfold entrance Print.gaussian Print.width Print.axes reserved Print.initial
    ActiveKeys.inlet Port.extra
  rw [before_slot] at h
  unfold allowance ActiveKeys.dimension
  unfold Print.extra Print.axes at h ⊢
  unfold ActiveKeys.widthPlus ActiveKeys.extent ActiveKeys.spectator at h ⊢
  unfold Fan.Request.rank Moments.groupSize at h ⊢
  unfold Rack.localBits Fan.Request.count Fan.Request.depth at h ⊢
  with_reducible exact h

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Sparse Cap Seed Design
section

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

theorem seed_bits (z : ℕ) : bits (Fan.Request.level z) countPower (Fan.Request.dim z) = Fan.Request.exponent z+0 := rfl

theorem seed_dim (z : ℕ) :
    2^Fan.Request.exponent z*2^0 = 2^bits (Fan.Request.level z) countPower (Fan.Request.dim z) := by
  rw [← pow_add]
  rfl

def seedDesign (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) : Haar.Design (2^Fan.Request.exponent z*2^0) :=
  library.sampler (seed_dim z) hL a

def seedKey (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Fin (seedDesign a z hL).n → Bits (seedMemory a z) :=
  Prepare.sampledKey (p:=Fan.Request.exponent z) (w:=0) (seed_bits z) (seed_dim z) hL a

theorem seedKey_inj (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Function.Injective (seedKey a z hL) :=
  Prepare.key_injective (p:=Fan.Request.exponent z) (w:=0) (seed_bits z) (seed_dim z) hL a

theorem seedDesign_good (a : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    (seedDesign a z hL).Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-((designCoefficient a:ℝ)*cut (Fan.Request.level z) countPower*Fan.Request.level z))) :=
  library.sampler_good (seed_dim z) hL a

theorem seedMemory_fast (a : ℝ) : Fast (seedMemory a) :=
  Prepare.effort_fast Fan.Request.exponent_small.binary (Vacua.Print.walk_fast a)

theorem seed_positive (ha : 0 ≤ a) (z : ℕ) :
    0 < Prepare.seed (Fan.Request.exponent z + 0) (walk a z) := by
  rw [← seed_bits z]
  exact Vacua.Print.seed_total (L:=Fan.Request.level z) (by unfold Fan.Request.level; exact Nat.succ_pos _) ha (Fan.Request.dim z)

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

theorem seedResidue_fast (A a : ℝ) (ht : Fast T) : Fast (sparseResidue A a T) := by
  have hw := (sparseSeries_uniform A a ht (ActiveKeys.idle
    (fadd (fmul (fast_const 2) (fast_id (α:=ℕ))) ht))).1
  have hd : Fast sparseData :=
    Masked.total_fast Fan.Request.limit_fast Fan.Request.exponent_small.binary (fast_const 0)
  exact suffix_fast (Y:=sparseResidue A a T) hd hw

theorem seedExtent_fast (A C a : ℝ) (dual : Bool) (ht : Fast T) :
    Fast (sparseExtent A C a dual (seedMemory a) T) :=
  fadd (fadd (Masked.total_fast Fan.Request.limit_fast Fan.Request.exponent_small.binary (fast_const 0))
    (fadd (seedMemory_fast a) ((Port.size_fast A C a dual).comp Fan.Request.input_fast)))
    (seedResidue_fast A a ht)

theorem seedCore_uniform (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) :
    Uniform parameters (fun z => sparseData z + sparsePort A C a dual (seedMemory a) z)
      (seedCore A C a dual ha) :=
  Prepare.loader_uniform Fan.Request.limit_fast Fan.Request.exponent_small.binary
    (Vacua.Print.walk_fast a) ((Port.size_fast A C a dual).comp Fan.Request.input_fast)
    (fast_const dual) (fun _ => by unfold Fan.Request.limit; exact Nat.succ_pos _) (seed_positive ha)

theorem seedCap_uniform (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (ht : Fast T) :
    Uniform parameters _ (seedCap A C a dual ha T) ∧
    Uniform parameters _ (fun z => dagger (seedCap A C a dual ha T z)) := by
  have hu := uniform_flat (seedCore_uniform A C a dual ha)
    (sparseResidue A a T) (seedExtent_fast A C a dual ht)
  exact ⟨hu,TMAdjoint.uniform_dagger hu⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
