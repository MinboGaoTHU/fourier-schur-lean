import Reference.PulseCircuits.VacuumCapacity
import Reference.AlphabetCircuits.ActiveKeysJoint
import Reference.PulseCircuits.WireRows
import Reference.AlphabetCircuits.SparseFeesDigitalCost
import Reference.PulseCircuits.WireSparseFan
import Reference.AlphabetCircuits.ActiveKeysAmplitude

-- Pulse Slot Sparse Cap Seed Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock, all flags, and the zero sparse book are spectators to the exact walk.
The probability amplitude and the letter rotation are both inside each summand. -/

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

variable (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
variable (hL : 240 ≤ Fan.Request.level z)
variable (t : Interlock.Packet.ClockInput A C (Fan.Request.input z))
variable (L : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
variable (R : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
variable (x : States k l (2^Fan.Request.exponent z) (2^0))

theorem seedCore_run (y : Bits (Port.size A C a dual (Fan.Request.input z))) :
    run (seedCore A C a dual ha z)
      (Prepare.before L R x (join (zeros (seedMemory a z)) y)) =
      ∑ i, Prepare.before L R (PulseGrid.rotated dual (seedDesign a z hL) x i)
        (join (seedKey a z hL i) y) := by sorry

theorem seedCap_run :
    run (seedCap A C a dual ha T z)
      (sparseInlet A C a dual (seedMemory a) T z (zeros (seedMemory a z)) t
        (Masked.loaded _ _ _ (registerPair L R x))) =
    ∑ i, sparseInlet A C a dual (seedMemory a) T z (seedKey a z hL i) t
      (Masked.loaded _ _ _ (registerPair L R (PulseGrid.rotated dual (seedDesign a z hL) x i))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Close
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact reversal of the seed stage. Closing an arbitrary sparse pulse introduces no
additional norm penalty and needs neither renormalization nor a postselection flag. -/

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

variable (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
variable (hL : 240 ≤ Fan.Request.level z)
variable (t : Interlock.Packet.ClockInput A C (Fan.Request.input z))
variable (L : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
variable (R : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
variable (x : States k l (2^Fan.Request.exponent z) (2^0))

def seedStart :=
  sparseInlet A C a dual (seedMemory a) T z (zeros (seedMemory a z)) t
    (Masked.loaded _ _ _ (registerPair L R x))

def seedBranches :=
  ∑ i, sparseInlet A C a dual (seedMemory a) T z (seedKey a z hL i) t
    (Masked.loaded _ _ _ (registerPair L R (PulseGrid.rotated dual (seedDesign a z hL) x i)))

theorem seedCap_reverse :
    run (dagger (seedCap A C a dual ha T z)) (seedBranches A C a dual T z hL t L R x) =
      seedStart A C a dual T z t L R x := by sorry

theorem seedCap_closed (y : States k l (2^Fan.Request.exponent z) (2^0))
    (U : Circuit (sparseExtent A C a dual (seedMemory a) T z)) :
    let V := Interlock.close (seedCap A C a dual ha T z) U
    let S := seedStart A C a dual T z t L R
    let B := seedBranches A C a dual T z hL t L R
    ‖run V (S x) - S y‖ = ‖run U (B x) - B y‖ ∧
    ‖run (dagger V) (S y) - S x‖ = ‖run (dagger U) (B y) - B x‖ := by sorry

theorem seedCap_closed_uniform {F : ∀ z, Circuit (sparseExtent A C a dual (seedMemory a) T z)}
    (ht : Fast T) (hf : Uniform parameters _ F) :
    let U := fun z => Interlock.close (seedCap A C a dual ha T z) (F z)
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse start map is a linear isometry on the entire sector. -/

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

variable (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
variable (hL : 240 ≤ Fan.Request.level z)
variable (t : Interlock.Packet.ClockInput A C (Fan.Request.input z))
variable (L : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
variable (R : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
variable (x : States k l (2^Fan.Request.exponent z) (2^0))

open ShuffleLift (slot)

def seedView : States k l (2^Fan.Request.exponent z) (2^0) →ₗᵢ[ℂ]
    Space (sparseExtent A C a dual (seedMemory a) T z) :=
  (Model.clean _ (sparseResidue A a T z)).comp
    ((slot (flat (sparseData z) (sparsePort A C a dual (seedMemory a) z))
      (join (zeros (seedMemory a z))
        (join (ActiveKeys.clockReady A C a dual (Fan.Request.input z) t)
          (zeros (Port.extra A C a dual (Fan.Request.input z)))))).comp
      ((Masked.loaded _ _ _).comp (padData L R)))

theorem seedStart_norm : ‖seedStart A C a dual T z t L R x‖ = ‖x‖ := by sorry

theorem seedStart_smul (c : ℂ) (x : States k l (2^Fan.Request.exponent z) (2^0)) :
    seedStart A C a dual T z t L R (c • x) = c • seedStart A C a dual T z t L R x := by sorry

theorem seedStart_dist (y : States k l (2^Fan.Request.exponent z) (2^0)) :
    ‖seedStart A C a dual T z t L R x - seedStart A C a dual T z t L R y‖ = ‖x-y‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Lay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A threshold circuit touches only the front word block, even with nonzero clock wires. -/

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

open PulseGrid (extendCircuit)
open ShuffleLift (slot slot_block)
variable {n r w m : ℕ}

theorem seedPad_explicit (h : n+r=m) (F : Circuit n) :
    extendCircuit (show n≤m by omega) F =
      place ((flat n r).trans (finCongr h)) F := by sorry

theorem seedPad_placement (n r w : ℕ) :
    promote ((flat n (r+w)).trans (finCongr (Nat.add_assoc n r w).symm)) (flat r w)
      = flat (n+r) w := by sorry

theorem seedPad_action (h : n≤m) (U : Circuit n) (x : Space m) (t : Bits w) :
    run (extendCircuit (h.trans (Nat.le_add_right m w)) U) (slot (flat m w) t x) =
    slot (flat m w) t (run (extendCircuit h U) x) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Switch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse compiler issues the same reflection for every seed branch. The proof acts on the
word wires in place and leaves both the retained clock and all unused book lines untouched. -/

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

open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary (zero_slot)
open ShuffleLift (slot)
open PulseGrid (extendCircuit)
variable {j : ℕ} {n m b w : ℕ}

theorem seedPad_keep (h : n≤m) (U : Circuit n) (x : Space m) (t : Bits b) (w : ℕ)
    (he : n ≤ m+b+w) :
    run (extendCircuit he U) (Model.clean _ w (slot (flat m b) t x)) =
      Model.clean _ w (slot (flat m b) t (run (extendCircuit h U) x)) := by sorry

variable (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
variable (hL : 240 ≤ Fan.Request.level z)
variable (t : Interlock.Packet.ClockInput A C (Fan.Request.input z))
variable (L : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
variable (R : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
variable (x : States k l (2^Fan.Request.exponent z) (2^0))

theorem switch_fresh (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (x : States k l (2^Fan.Request.exponent z) (2^0)) :
    let B := seedStart A C a dual T z t L R
    run (SparseFees.switch A C a dual (seedMemory a) T z j f) (B x) =
      if f then B (parity k l (2^Fan.Request.exponent z*2^0) (inside hj) x) else B x := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Fresh
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse label copy on a clean seed register preserves every masked sector and its external time. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

open NandCompiler (join zeros)

open PulseSlot.Variable (Sectors occupied)
open Interlock.Packet (ClockInput)
open HaarLoops (States)
abbrev Branches (z : ℕ) := Sectors (Fan.Request.exponent z) 0 (Fan.Request.limit z)

theorem read_tail (A C a : ℝ) (dual : Bool) (ρ : GridPrinter.Request.Input)
    (t : ClockInput A C ρ) (w : ℕ) :
    Stamp.take ((ActiveKeys.clock_under A C a dual ρ).trans (Nat.le_add_right _ w))
      (join (clockReady A C a dual ρ t) (zeros w)) = t := by sorry

theorem stamps_fresh (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (i : Branches z)
    (v : States (occupied i.1.1).card (occupied i.2.1).card (2^Fan.Request.exponent z) (2^0)) :
    (sparseStamp A C a dual (seedMemory a) T z).Stamped (Stamp.tagWord i t)
      (Query.Wire.seedStart A C a dual T z t (Stamp.entry i) (Stamp.exitWord i) v) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Sparse Cap Seed Reflect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On all occupied sectors the installed threshold switch is its own inverse. Its input
and output have the same sector and clock stamp, including in the presence of padding. -/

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

open ActiveKeys (Stamp)
open PaddedPhysical (SetZero)
variable {j : ℕ}
attribute [local irreducible] Fan.Request.exponent sparseExtent sparsePort sparseData seedStart
  SparseFees.switch SparseFees.sparseStamp

variable (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ) (z : ℕ)
variable (hL : 240 ≤ Fan.Request.level z)
variable (t : Interlock.Packet.ClockInput A C (Fan.Request.input z))
variable (L : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
variable (R : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
variable (x : States k l (2^Fan.Request.exponent z) (2^0))

theorem seedSwitch_squared (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (x : States k l (2^Fan.Request.exponent z) (2^0)) :
    let U := SparseFees.switch A C a dual (seedMemory a) T z j f
    let B := seedStart A C a dual T z t L R
    run U (run U (B x)) = B x := by sorry

theorem seedSwitch_inverse (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (x : States k l (2^Fan.Request.exponent z) (2^0)) :
    let U := SparseFees.switch A C a dual (seedMemory a) T z j f
    let B := seedStart A C a dual T z t L R
    run (dagger U) (B x) = run U (B x) := by sorry

theorem seedSwitch_sector (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (x : States k l (2^Fan.Request.exponent z) (2^0)) (hx : SetZero x) :
    let U := SparseFees.switch A C a dual (seedMemory a) T z j f
    let B := seedStart A C a dual T z t L R
    ∃ y, run U (B x) = B y ∧ run (dagger U) (B x) = B y ∧ ‖y‖ = ‖x‖ ∧ SetZero y := by sorry

theorem seedSwitch_stamped (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (i : SparseFees.Branches z)
    (x : States (occupied i.1.1).card (occupied i.2.1).card (2^Fan.Request.exponent z) (2^0)) :
    let U := SparseFees.switch A C a dual (seedMemory a) T z j f
    let B := seedStart A C a dual T z t (Stamp.entry i) (Stamp.exitWord i)
    let L := SparseFees.sparseStamp A C a dual (seedMemory a) T z
    L.Stamped (Stamp.tagWord i t) (run U (B x)) ∧
      L.Stamped (Stamp.tagWord i t) (run (dagger U) (B x)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Devices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two sparse query devices are printed from the original request, including the signed duration used in each binary query row. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size Masked.total

abbrev sparseLoaders (A : ℝ) (r : ℕ) (a : ℝ) :=
  ∀ dual, Tape.Loader (fanAccuracy A r) (precisionFactor a) a dual

abbrev sparseRowsType (A : ℝ) (r : ℕ) (a : ℝ) (T : ℕ → ℕ) :=
  ∀ dual x, ℕ → Circuit (SparseFees.machineWidth (fanAccuracy A r) (precisionFactor a) a dual T x)

def sparseAlphabet (z : ℕ) := (Fan.Request.input z).2.2.2.2

def sparseFraction (A : ℝ) (r z : ℕ) :=
  timePrecision (Fan.Request.level z) (budget A r) 1

theorem sparseAlphabet_fast : Fast sparseAlphabet := by sorry

theorem sparseFraction_fast (A : ℝ) (r : ℕ) : Fast (sparseFraction A r) := by sorry

theorem sparseFraction_fan (A : ℝ) (r z : ℕ) :
    sparseFraction A r (fan z) = supplyBits A r z := by sorry

theorem sparseFraction_le (ha : 0 ≤ a₁) (A : ℝ) (r z : ℕ) :
    sparseFraction A r (fan z) ≤ sparsePrecision (fanAccuracy A r) (precisionFactor a₁) (fan z) := by sorry

def sparseDevices (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a) (T : ℕ → ℕ)
    (G : ∀ c, Circuit (2*c+T c)) (Q : sparseLoaders A r a) : sparseRowsType A r a T :=
  fun dual => sparsePhysical (fanAccuracy A r) (precisionFactor a) a dual ha T G (Q dual)
    sparseAlphabet (sparseFraction A r)

theorem sparseDevices_uniform (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {Q : sparseLoaders A r a} (ht : Fast T) (hg : Uniform parameters _ G)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) (d : Bool) :
    Uniform parameters _ (indexed (sparseDevices A r a ha T G Q d)) := by sorry

theorem sparseWrite_fan (A : ℝ) (r : ℕ) (a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z i : ℕ) :
    sparseWrite (fanAccuracy A r) (precisionFactor a) a dual T (sparseFraction A r) (fan z) i =
      sparseLoad (fanAccuracy A r) (precisionFactor a) a dual T (fan z) (fanLoad A r a z i) := by sorry

theorem sparseWrite_fan_action (A : ℝ) (r : ℕ) (a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z i : ℕ)
    (v : Space (sparseData (fan z))) :
    let X := fanAccuracy A r
    let C := precisionFactor a
    let t := timeWord (fanBits A r a z) (supplyBits A r z) i
    let U := sparseWrite X C a dual T (sparseFraction A r) (fan z) i
    run U (ReachPad (sparseData_room X C a dual T (fan z)) v) =
      Model.clean _ (SparseFees.labels X C (fan z))
        (sparseInlet X C a dual (seedMemory a) T (fan z) (zeros _) t v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniformity at the actual query interface after the public fan reindexing, with both machine widths and annotation blocks included. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size Masked.total

variable {u : ℝ}
def sparseRow (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : sparseRowsType A r u T) (dual : Bool) (z i : ℕ) :
    Circuit (dataWidth (sites z) (high z) (low z) + sparseWork A r u T dual z) :=
  relocate (sparse_split A r u T dual z).symm (V dual (fan z) i)

theorem sparseRow_length (V : sparseRowsType A r u T) (dual : Bool) (z i : ℕ) :
    (sparseRow A r u T V dual z i).length = (V dual (fan z) i).length := by sorry

theorem sparseRow_uniform {V : sparseRowsType A r u T}
    (hv : Uniform parameters _ (indexed (V dual))) :
    Uniform parameters _ (indexed (sparseRow A r u T V dual)) := by sorry

def sparseCircuit (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : sparseRowsType A r u T) (z : ℕ) :=
  output (U:=sparseWork A r u T) hA r (sparseRow A r u T V) z

def sparseSize (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => sparseWork A r u T i z)

theorem sparseSize_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) : Fast (sparseSize A r u T) := by sorry

theorem sparseCircuit_uniform (hA : 0 ≤ A) {V : sparseRowsType A r u T} (ht : Fast T)
    (hv : ∀ dual, Uniform parameters _ (indexed (V dual))) :
    Uniform parameters (sparseSize A r u T) (sparseCircuit hA r u T V) ∧
      Uniform parameters (sparseSize A r u T) (fun z => dagger (sparseCircuit hA r u T V z)) := by sorry

theorem sparsePrinted (hA : 0 ≤ A) (ha : 0 ≤ u) {Q : sparseLoaders A r u}
    (ht : Fast T) (hg : Uniform parameters _ G)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) :
    let V := sparseCircuit hA r u T (sparseDevices A r u ha T G Q)
    Fast (sparseSize A r u T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact physical error on unannotated word packets equals the protected machine error with the selected signed clock. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size Masked.total

theorem sparseMask_room (z : ℕ) : SparseFees.wordWidth z ≤ sparseData z := by sorry

theorem sparseWord_room (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    SparseFees.wordWidth z ≤ SparseFees.machineWidth A C a dual T z := by sorry

def sparseSurface (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) :
    Space (sparseData z) →ₗᵢ[ℂ] Space (sparseExtent A C a dual (seedMemory a) T z) :=
  (Model.clean _ (sparseResidue A a T z)).comp (slot (flat _ (sparsePort A C a dual (seedMemory a) z))
    (join (zeros (seedMemory a z)) (join (ActiveKeys.clockReady A C a dual (Fan.Request.input z) t)
      (zeros (Port.extra A C a dual (Fan.Request.input z))))))

def sparsePacket (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) :
    Space (SparseFees.wordWidth z) →ₗᵢ[ℂ] Space (SparseFees.machineWidth A C a dual T z) :=
  (Model.clean _ (SparseFees.labels A C z)).comp
    ((sparseSurface A C a dual T z t).comp (ReachPad (sparseMask_room z)))

theorem sparseWrite_packet (A C a : ℝ) (dual : Bool) (T B : ℕ → ℕ) (z i : ℕ)
    (x : Space (SparseFees.wordWidth z)) :
    run (sparseWrite A C a dual T B z i) (ReachPad (sparseWord_room A C a dual T z) x) =
      sparsePacket A C a dual T z (timeWord (sparsePrecision A C z) (B z) i) x := by sorry

theorem sparseUnload_norm (h : m ≤ n) (V U : Circuit n) (x y : Space m)
    (i o : Space n) (hi : run V (ReachPad h x) = i) (ho : run V (ReachPad h y) = o) :
    ‖defect (Interlock.close V U) h x y‖ = ‖run U i - o‖ ∧
    ‖defect (dagger (Interlock.close V U)) h y x‖ = ‖run (dagger U) o - i‖ := by sorry

theorem sparsePhysical_norm (ha : 0 ≤ a₁) (T : ℕ → ℕ)
    (G : ∀ c, Circuit (2*c+T c)) (Q : Tape.Loader A C a₁ dual)
    (J B : ℕ → ℕ) (z i : ℕ) (x y : Space (SparseFees.wordWidth z)) :
    let V := sparsePhysical A C a₁ dual ha T G Q J B z i
    let U := SparseFees.machine A C a₁ dual ha T G Q J z
    let h := sparseWord_room A C a₁ dual T z
    let E := sparsePacket A C a₁ dual T z (timeWord (sparsePrecision A C z) (B z) i)
    ‖defect V h x y‖ = ‖run U (E x) - E y‖ ∧
    ‖defect (dagger V) h y x‖ = ‖run (dagger U) (E y) - E x‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All occupation masks are restored coherently for one actual sparse signed clock. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size

abbrev sparseRaw (z j : ℕ) :=
  Restrict.Raw (Fan.Request.exponent z) 0 (Fan.Request.limit z) j (Fan.Request.dim z)

abbrev sparseFits (z j : ℕ) :=
  Restrict.Fits (Fan.Request.exponent z) 0 (Fan.Request.limit z) j (Fan.Request.dim z)

abbrev sparseDim (z : ℕ) := 2^Fan.Request.exponent z * 2^0

theorem sparseRestore {K D : ℕ} (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Restrict.Fits p w K j D) (v : Restrict.Raw p w K j D) :
    Model.clean (dataWidth K p w) ((K+K)*1) (packet h hw hc v) =
      ∑ i, Masked.loaded K p w (wordPart i (wordsAt (Restrict.embed h hw hc v) i)) := by sorry

theorem sparseRestore_mask {j z : ℕ} (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hc : sparseFits z j) (v : sparseRaw z j) :
    ReachPad (sparseMask_room z) (packet hj hw hc v) =
      ∑ i, Masked.loaded (Fan.Request.limit z) (Fan.Request.exponent z) 0
        (wordPart i (wordsAt (Restrict.embed hj hw hc v) i)) := by sorry

theorem sparsePacket_sum (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (hj : j ≤ sparseDim z)
    (hw : Fan.Request.dim z ≤ sparseDim z) (hc : sparseFits z j) (v : sparseRaw z j) :
    sparsePacket A C a dual T z t (packet hj hw hc v) =
      Model.clean _ (SparseFees.labels A C z)
        (∑ i : SparseFees.Branches z,
          seedStart A C a dual T z t (ActiveKeys.Stamp.entry i) (ActiveKeys.Stamp.exitWord i)
            (wordsAt (Restrict.embed hj hw hc v) i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Bundle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every request is a linear combination indexed by its signed time and by
the occupied letter masks. The physical branch contains the actual zero book. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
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

open ActiveKeys (Stamp Clocks)
open SparseFees (Branches labels sparseStamp)
open OriginalAlphabet.Retained
open scoped InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Fan.Request.exponent sparseExtent sparsePort sparseData
  seedStart sparseStamp
variable {j : ℕ}

abbrev sparseFamily (A C : ℝ) (z j : ℕ) := Clocks A C z → sparseRaw z j
abbrev sparseBranchIndex (A C : ℝ) (z : ℕ) := Clocks A C z × Branches z

def sparseBranch (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (x : sparseFamily A C z j) (i : sparseBranchIndex A C z) :=
  seedStart A C a dual T z i.1 (Stamp.entry i.2) (Stamp.exitWord i.2)
    (pad _ _ (inside hj) hw (x i.1 i.2))

def sparseBundle (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (x : sparseFamily A C z j) : Space (SparseFees.machineWidth A C a dual T z) :=
  Model.clean _ (labels A C z) (∑ i, sparseBranch A C a dual T z hj hw x i)

theorem sparseBranch_stamped (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (x : sparseFamily A C z j) (i : sparseBranchIndex A C z) :
    (sparseStamp A C a dual (seedMemory a) T z).Stamped (Stamp.tagWord i.2 i.1)
      (sparseBranch A C a dual T z hj hw x i) := by sorry

theorem sparseBranch_norm (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (x : sparseFamily A C z j) (i : sparseBranchIndex A C z) :
    ‖sparseBranch A C a dual T z hj hw x i‖ = ‖x i.1 i.2‖ := by sorry

theorem sparseBranch_energy (x : sparseFamily A C z j) :
    ∑ i : sparseBranchIndex A C z, ‖x i.1 i.2‖^2 = ∑ t, ‖x t‖^2 := by sorry

theorem sparseBundle_eq (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z) (hc : sparseFits z j)
    (x : sparseFamily A C z j) :
    sparseBundle A C a dual T z hj hw x =
      ∑ t, sparsePacket A C a dual T z t (packet hj hw hc (x t)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
