import FourierSchur.PulseCircuits.VacuumCapacity
import FourierSchur.AlphabetCircuits.ActiveKeysJoint
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.AlphabetCircuits.SparseFeesDigitalCost
import FourierSchur.PulseCircuits.WireSparseFan
import FourierSchur.AlphabetCircuits.ActiveKeysAmplitude

-- Pulse Slot Sparse Cap Seed Action
section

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
        (join (seedKey a z hL i) y) := by
  have h := Prepare.enter (seed_bits z) (seed_dim z) hL ha dual L R x y
  dsimp only [Prepare.branched,seedDesign,seedKey,seedCore,seedMemory,walk,sparseData,
    sparsePort,Masked.total,dataSize] at h ⊢
  exact h

theorem seedCap_run :
    run (seedCap A C a dual ha T z)
      (sparseInlet A C a dual (seedMemory a) T z (zeros (seedMemory a z)) t
        (Masked.loaded _ _ _ (registerPair L R x))) =
    ∑ i, sparseInlet A C a dual (seedMemory a) T z (seedKey a z hL i) t
      (Masked.loaded _ _ _ (registerPair L R (PulseGrid.rotated dual (seedDesign a z hL) x i))) := by
  unfold sparseInlet seedCap
  erw [GridFlagSigned.clean_place,← map_sum]
  exact congrArg (Model.clean _ (sparseResidue A a T z)) (seedCore_run A C a dual ha z hL L R x
    (join (ActiveKeys.clockReady A C a dual (Fan.Request.input z) t)
      (zeros (Port.extra A C a dual (Fan.Request.input z)))))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Close
section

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
      seedStart A C a dual T z t L R x := by
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq]
  exact (seedCap_run A C a dual ha T z hL t L R x).symm

theorem seedCap_closed (y : States k l (2^Fan.Request.exponent z) (2^0))
    (U : Circuit (sparseExtent A C a dual (seedMemory a) T z)) :
    let V := Interlock.close (seedCap A C a dual ha T z) U
    let S := seedStart A C a dual T z t L R
    let B := seedBranches A C a dual T z hL t L R
    ‖run V (S x) - S y‖ = ‖run U (B x) - B y‖ ∧
    ‖run (dagger V) (S y) - S x‖ = ‖run (dagger U) (B y) - B x‖ := by
  have h := Interlock.closed (seedCap A C a dual ha T z) U
    (seedStart A C a dual T z t L R x) (seedBranches A C a dual T z hL t L R y)
  dsimp only at h
  have he : run (seedCap A C a dual ha T z) (seedStart A C a dual T z t L R x) =
      seedBranches A C a dual T z hL t L R x := seedCap_run A C a dual ha T z hL t L R x
  rw [seedCap_reverse A C a dual ha T z hL t L R y, he] at h
  exact h

theorem seedCap_closed_uniform {F : ∀ z, Circuit (sparseExtent A C a dual (seedMemory a) T z)}
    (ht : Fast T) (hf : Uniform parameters _ F) :
    let U := fun z => Interlock.close (seedCap A C a dual ha T z) (F z)
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by
  obtain ⟨h₁,h₂⟩ := seedCap_uniform A C a dual ha ht
  have h := TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ hf) h₂
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Norm
section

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

theorem seedStart_norm : ‖seedStart A C a dual T z t L R x‖ = ‖x‖ :=
  (seedView A C a dual T z t L R).norm_map x

theorem seedStart_smul (c : ℂ) (x : States k l (2^Fan.Request.exponent z) (2^0)) :
    seedStart A C a dual T z t L R (c • x) = c • seedStart A C a dual T z t L R x :=
  map_smul (seedView A C a dual T z t L R) c x

theorem seedStart_dist (y : States k l (2^Fan.Request.exponent z) (2^0)) :
    ‖seedStart A C a dual T z t L R x - seedStart A C a dual T z t L R y‖ = ‖x-y‖ := by
  let V := seedView A C a dual T z t L R
  change ‖V x - V y‖ = _
  rw [← map_sub, V.norm_map]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Lay
section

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
      place ((flat n r).trans (finCongr h)) F := by
  have hr : r=m-n := by omega
  subst r
  rfl

theorem seedPad_placement (n r w : ℕ) :
    promote ((flat n (r+w)).trans (finCongr (Nat.add_assoc n r w).symm)) (flat r w)
      = flat (n+r) w := by
  apply Equiv.ext
  rintro (i|i)
  · obtain ⟨j,rfl⟩ := (flat n r).surjective i
    cases j <;> apply Fin.ext <;> simp [promote,flat]
  · apply Fin.ext
    simp [promote,flat,Nat.add_assoc]

theorem seedPad_action (h : n≤m) (U : Circuit n) (x : Space m) (t : Bits w) :
    run (extendCircuit (h.trans (Nat.le_add_right m w)) U) (slot (flat m w) t x) =
    slot (flat m w) t (run (extendCircuit h U) x) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  let e := (flat n (r+w)).trans (finCongr (Nat.add_assoc n r w).symm)
  rw [seedPad_explicit (Nat.add_assoc n r w).symm,
    seedPad_explicit (show n+r=n+r from rfl),← seedPad_placement n r w]
  apply (split (promote e (flat r w))).injective
  apply PiLp.ext
  intro i
  apply (split (flat n r)).injective
  apply PiLp.ext
  intro j
  rw [split_promote,place_run,← split_promote,slot_block,slot_block]
  by_cases hi : i = t
  · rw [if_pos hi,if_pos hi]
    exact (place_run (flat n r) U x j).symm
  · rw [if_neg hi,if_neg hi,map_zero]
    simp

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Switch
section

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
      Model.clean _ w (slot (flat m b) t (run (extendCircuit h U) x)) := by
  rw [← zero_slot,← zero_slot]
  exact (seedPad_action (h.trans (Nat.le_add_right _ _)) U _ _).trans
    (congrArg (slot (flat (m+b) w) (zeros w)) (seedPad_action h U x t))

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
      if f then B (parity k l (2^Fan.Request.exponent z*2^0) (inside hj) x) else B x := by
  intro B
  cases f
  · rw [SparseFees.switch,if_neg (by decide : false ≠ true),if_neg (by decide : false ≠ true),
      ActiveKeys.idle_state]
  rw [SparseFees.switch,if_pos rfl,if_pos rfl]
  have hs := ActiveKeys.masked_action hj L R x
  dsimp only at hs
  unfold B seedStart sparseInlet
  let h : SparseFees.wordWidth z ≤ sparseData z :=
    Nat.le_add_right _ ((Fan.Request.limit z + Fan.Request.limit z)*1)
  erw [seedPad_keep h,hs]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Fresh
section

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
      (join (clockReady A C a dual ρ t) (zeros w)) = t := by
  funext i
  exact (NandCompiler.join_left (clockReady A C a dual ρ t) (zeros w)
    (Fin.castLE (ActiveKeys.clock_under A C a dual ρ) i)).trans
      (congrFun (ActiveKeys.read_clock A C a dual ρ t) i)

theorem stamps_fresh (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (i : Branches z)
    (v : States (occupied i.1.1).card (occupied i.2.1).card (2^Fan.Request.exponent z) (2^0)) :
    (sparseStamp A C a dual (seedMemory a) T z).Stamped (Stamp.tagWord i t)
      (Query.Wire.seedStart A C a dual T z t (Stamp.entry i) (Stamp.exitWord i) v) := by
  let ρ := Fan.Request.input z
  let M := seedMemory a
  let d := Port.extra A C a dual ρ
  let h := Nat.le_add_right (sparseData z+sparsePort A C a dual M z) (sparseResidue A a T z)
  have hh := Stamp.capture_frame (K:=Fan.Request.limit z)
    (p:=Fan.Request.exponent z) (w:=0) (c:=Retained.Timed.clock A C ρ)
    (by unfold Fan.Request.limit;exact Nat.add_pos_left (Nat.succ_pos _) _) (Nat.succ_pos _)
    (Port.size A C a dual ρ) ((ActiveKeys.clock_under A C a dual ρ).trans (Nat.le_add_right _ d))
    (M z) h (zeros (M z)) (join (clockReady A C a dual ρ t) (zeros d)) i v
  erw [read_tail A C a dual ρ t d] at hh
  unfold sparseStamp Query.Wire.seedStart sparseInlet
  dsimp only [ρ,h,d,M] at hh
  erw [ReachPad_add (sparseResidue A a T z)] at hh
  dsimp only [sparseExtent,sparseData,sparsePort,Masked.total,dataSize,PulseSlot.Variable.Physical.digits,firstTick,labels,wordWidth] at hh ⊢
  exact hh

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Sparse Cap Seed Reflect
section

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
    run U (run U (B x)) = B x := by
  intro U B
  have hs : ∀ y, run U (B y) =
      if f then B (parity k l (2^Fan.Request.exponent z*2^0) (inside hj) y) else B y :=
    switch_fresh A C a dual T z t L R hj f
  rw [hs]
  split
  · rw [hs,if_pos (by assumption),parity_squared]
  · rw [hs,if_neg (by assumption)]

theorem seedSwitch_inverse (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (x : States k l (2^Fan.Request.exponent z) (2^0)) :
    let U := SparseFees.switch A C a dual (seedMemory a) T z j f
    let B := seedStart A C a dual T z t L R
    run (dagger U) (B x) = run U (B x) := by
  intro U B
  rw [run_dagger, LinearIsometryEquiv.symm_apply_eq]
  exact (seedSwitch_squared A C a dual T z t L R hj f x).symm

theorem seedSwitch_sector (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (x : States k l (2^Fan.Request.exponent z) (2^0)) (hx : SetZero x) :
    let U := SparseFees.switch A C a dual (seedMemory a) T z j f
    let B := seedStart A C a dual T z t L R
    ∃ y, run U (B x) = B y ∧ run (dagger U) (B x) = B y ∧ ‖y‖ = ‖x‖ ∧ SetZero y := by
  intro U B
  have hv : run (dagger U) (B x) = run U (B x) := seedSwitch_inverse A C a dual T z t L R hj f x
  have hs : run U (B x) =
      (if f then B (parity k l (2^Fan.Request.exponent z*2^0) (inside hj) x) else B x) :=
    switch_fresh A C a dual T z t L R hj f x
  rw [hv,hs]
  split
  · exact ⟨_,rfl,rfl,ContinuousLinearMap.norm_map_of_mem_unitary
      (parity_unitary _ _ _ (inside hj)) _,parity_zero hj x hx⟩
  · exact ⟨_,rfl,rfl,rfl,hx⟩

theorem seedSwitch_stamped (hj : j ≤ 2^Fan.Request.exponent z*2^0) (f : Bool)
    (i : SparseFees.Branches z)
    (x : States (occupied i.1.1).card (occupied i.2.1).card (2^Fan.Request.exponent z) (2^0)) :
    let U := SparseFees.switch A C a dual (seedMemory a) T z j f
    let B := seedStart A C a dual T z t (Stamp.entry i) (Stamp.exitWord i)
    let L := SparseFees.sparseStamp A C a dual (seedMemory a) T z
    L.Stamped (Stamp.tagWord i t) (run U (B x)) ∧
      L.Stamped (Stamp.tagWord i t) (run (dagger U) (B x)) := by
  intro U B L
  have hv : run (dagger U) (B x) = run U (B x) :=
    seedSwitch_inverse A C a dual T z t (Stamp.entry i) (Stamp.exitWord i) hj f x
  have hs : run U (B x) =
      (if f then B (parity _ _ (2^Fan.Request.exponent z*2^0) (inside hj) x) else B x) :=
    switch_fresh A C a dual T z t (Stamp.entry i) (Stamp.exitWord i) hj f x
  rw [hv,hs]
  split <;> exact ⟨SparseFees.stamps_fresh A C a dual T z t i _,
    SparseFees.stamps_fresh A C a dual T z t i _⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Devices
section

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

theorem sparseAlphabet_fast : Fast sparseAlphabet := Fan.Request.input_fast.snd.snd.snd.snd

theorem sparseFraction_fast (A : ℝ) (r : ℕ) : Fast (sparseFraction A r) := by
  unfold sparseFraction timePrecision QueryPrecision.bits
  exact fmul (fast_const _) Fan.Request.level_fast

theorem sparseFraction_fan (A : ℝ) (r z : ℕ) :
    sparseFraction A r (fan z) = supplyBits A r z := by
  rw [sparseFraction,fan_level]
  rfl

theorem sparseFraction_le (ha : 0 ≤ a₁) (A : ℝ) (r z : ℕ) :
    sparseFraction A r (fan z) ≤ sparsePrecision (fanAccuracy A r) (precisionFactor a₁) (fan z) :=
  (sparseFraction_fan A r z).trans_le (fanBits_room ha A r z)

def sparseDevices (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a) (T : ℕ → ℕ)
    (G : ∀ c, Circuit (2*c+T c)) (Q : sparseLoaders A r a) : sparseRowsType A r a T :=
  fun dual => sparsePhysical (fanAccuracy A r) (precisionFactor a) a dual ha T G (Q dual)
    sparseAlphabet (sparseFraction A r)

theorem sparseDevices_uniform (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {Q : sparseLoaders A r a} (ht : Fast T) (hg : Uniform parameters _ G)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) (d : Bool) :
    Uniform parameters _ (indexed (sparseDevices A r a ha T G Q d)) :=
  (sparsePhysical_uniform (Q:=Q d) ha ht hg (hq d) sparseAlphabet_fast
    (sparseFraction_fast A r)).2.1

theorem sparseWrite_fan (A : ℝ) (r : ℕ) (a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z i : ℕ) :
    sparseWrite (fanAccuracy A r) (precisionFactor a) a dual T (sparseFraction A r) (fan z) i =
      sparseLoad (fanAccuracy A r) (precisionFactor a) a dual T (fan z) (fanLoad A r a z i) := by
  rw [sparseWrite,sparseFraction_fan]
  rfl

theorem sparseWrite_fan_action (A : ℝ) (r : ℕ) (a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z i : ℕ)
    (v : Space (sparseData (fan z))) :
    let X := fanAccuracy A r
    let C := precisionFactor a
    let t := timeWord (fanBits A r a z) (supplyBits A r z) i
    let U := sparseWrite X C a dual T (sparseFraction A r) (fan z) i
    run U (ReachPad (sparseData_room X C a dual T (fan z)) v) =
      Model.clean _ (SparseFees.labels X C (fan z))
        (sparseInlet X C a dual (seedMemory a) T (fan z) (zeros _) t v) := by
  dsimp only
  rw [sparseWrite_fan]
  exact sparseLoad_action (A:=fanAccuracy A r) (C:=precisionFactor a) a dual T (fan z)
    (fanLoad_run A r a z i) v

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Circuit
section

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
    (sparseRow A r u T V dual z i).length = (V dual (fan z) i).length :=
  relocated_length _ _

theorem sparseRow_uniform {V : sparseRowsType A r u T}
    (hv : Uniform parameters _ (indexed (V dual))) :
    Uniform parameters _ (indexed (sparseRow A r u T V dual)) :=
  relocated_indexed (I:=sparseFanWidth A r u T dual)
    (J:=fun z => dataWidth (sites z) (high z) (low z)+sparseWork A r u T dual z)
    (F:=fun z => V dual (fan z)) (fun z => (sparse_split A r u T dual z).symm)
    (indexed_reindex hv fan_fast)

def sparseCircuit (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : sparseRowsType A r u T) (z : ℕ) :=
  output (U:=sparseWork A r u T) hA r (sparseRow A r u T V) z

def sparseSize (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => sparseWork A r u T i z)

theorem sparseSize_fast (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) : Fast (sparseSize A r u T) :=
  size_fast (U:=sparseWork A r u T) (precision_fast A r) sites_fast high_fast low_fast
    (sparseWork_fast A r u ht)

theorem sparseCircuit_uniform (hA : 0 ≤ A) {V : sparseRowsType A r u T} (ht : Fast T)
    (hv : ∀ dual, Uniform parameters _ (indexed (V dual))) :
    Uniform parameters (sparseSize A r u T) (sparseCircuit hA r u T V) ∧
      Uniform parameters (sparseSize A r u T) (fun z => dagger (sparseCircuit hA r u T V z)) :=
  output_uniform (U:=sparseWork A r u T) hA r (sparseRow A r u T V)
    (sparseWork_fast A r u ht) (fun dual => sparseRow_uniform (V:=V) (dual:=dual) (hv dual))

theorem sparsePrinted (hA : 0 ≤ A) (ha : 0 ≤ u) {Q : sparseLoaders A r u}
    (ht : Fast T) (hg : Uniform parameters _ G)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) :
    let V := sparseCircuit hA r u T (sparseDevices A r u ha T G Q)
    Fast (sparseSize A r u T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) :=
  ⟨sparseSize_fast A r u ht,sparseCircuit_uniform (V:=sparseDevices A r u ha T G Q)
    hA ht (sparseDevices_uniform A r u ha ht hg hq)⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Packet
section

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

theorem sparseMask_room (z : ℕ) : SparseFees.wordWidth z ≤ sparseData z := by
  unfold sparseData Masked.total
  exact Nat.le_add_right _ _

theorem sparseWord_room (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    SparseFees.wordWidth z ≤ SparseFees.machineWidth A C a dual T z :=
  (sparseMask_room z).trans (sparseData_room A C a dual T z)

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
      sparsePacket A C a dual T z (timeWord (sparsePrecision A C z) (B z) i) x := by
  have h := sparseLoad_action (A:=A) (C:=C) a dual T z
    (load_run (sparsePrecision A C z) (B z) i) (ReachPad (sparseMask_room z) x)
  rw [ReachPad_comp] at h
  exact h

theorem sparseUnload_norm (h : m ≤ n) (V U : Circuit n) (x y : Space m)
    (i o : Space n) (hi : run V (ReachPad h x) = i) (ho : run V (ReachPad h y) = o) :
    ‖defect (Interlock.close V U) h x y‖ = ‖run U i - o‖ ∧
    ‖defect (dagger (Interlock.close V U)) h y x‖ = ‖run (dagger U) o - i‖ := by
  have g := Interlock.closed V U (ReachPad h x) o
  dsimp only at g
  have he : run (dagger V) o = ReachPad h y := by
    rw [← ho,run_dagger,LinearIsometryEquiv.symm_apply_apply]
  rw [he,hi] at g
  exact g

theorem sparsePhysical_norm (ha : 0 ≤ a₁) (T : ℕ → ℕ)
    (G : ∀ c, Circuit (2*c+T c)) (Q : Tape.Loader A C a₁ dual)
    (J B : ℕ → ℕ) (z i : ℕ) (x y : Space (SparseFees.wordWidth z)) :
    let V := sparsePhysical A C a₁ dual ha T G Q J B z i
    let U := SparseFees.machine A C a₁ dual ha T G Q J z
    let h := sparseWord_room A C a₁ dual T z
    let E := sparsePacket A C a₁ dual T z (timeWord (sparsePrecision A C z) (B z) i)
    ‖defect V h x y‖ = ‖run U (E x) - E y‖ ∧
    ‖defect (dagger V) h y x‖ = ‖run (dagger U) (E y) - E x‖ := by
  dsimp only [sparsePhysical]
  exact sparseUnload_norm _ _ _ x y _
    _ (sparseWrite_packet A C a₁ dual T B z i x) (sparseWrite_packet A C a₁ dual T B z i y)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Restore
section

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
      ∑ i, Masked.loaded K p w (wordPart i (wordsAt (Restrict.embed h hw hc v) i)) := by
  change Masked.loaded K p w (collect (wordsAt (Restrict.embed h hw hc v))) = _
  rw [collect,map_sum]

theorem sparseRestore_mask {j z : ℕ} (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hc : sparseFits z j) (v : sparseRaw z j) :
    ReachPad (sparseMask_room z) (packet hj hw hc v) =
      ∑ i, Masked.loaded (Fan.Request.limit z) (Fan.Request.exponent z) 0
        (wordPart i (wordsAt (Restrict.embed hj hw hc v) i)) := by
  unfold sparseData Masked.total SparseFees.wordWidth
  erw [ReachPad_add]
  exact sparseRestore hj hw hc v

theorem sparsePacket_sum (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (hj : j ≤ sparseDim z)
    (hw : Fan.Request.dim z ≤ sparseDim z) (hc : sparseFits z j) (v : sparseRaw z j) :
    sparsePacket A C a dual T z t (packet hj hw hc v) =
      Model.clean _ (SparseFees.labels A C z)
        (∑ i : SparseFees.Branches z,
          seedStart A C a dual T z t (ActiveKeys.Stamp.entry i) (ActiveKeys.Stamp.exitWord i)
            (wordsAt (Restrict.embed hj hw hc v) i)) := by
  change Model.clean _ (SparseFees.labels A C z) (sparseSurface A C a dual T z t
    (ReachPad (sparseMask_room z) (packet hj hw hc v))) = _
  erw [sparseRestore_mask hj hw hc v,map_sum]
  rfl

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Bundle
section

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
      (sparseBranch A C a dual T z hj hw x i) :=
  SparseFees.stamps_fresh A C a dual T z i.1 i.2 _

theorem sparseBranch_norm (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (x : sparseFamily A C z j) (i : sparseBranchIndex A C z) :
    ‖sparseBranch A C a dual T z hj hw x i‖ = ‖x i.1 i.2‖ :=
  (seedStart_norm A C a dual T z i.1 (Stamp.entry i.2) (Stamp.exitWord i.2)
    (pad _ _ (inside hj) hw (x i.1 i.2))).trans (pad_norm (inside hj) hw (x i.1 i.2))

theorem sparseBranch_energy (x : sparseFamily A C z j) :
    ∑ i : sparseBranchIndex A C z, ‖x i.1 i.2‖^2 = ∑ t, ‖x t‖^2 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => (PiLp.norm_sq_eq_of_L2 _ (x t)).symm

theorem sparseBundle_eq (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z) (hc : sparseFits z j)
    (x : sparseFamily A C z j) :
    sparseBundle A C a dual T z hj hw x =
      ∑ t, sparsePacket A C a dual T z t (packet hj hw hc (x t)) := by
  rw [sparseBundle,Fintype.sum_prod_type,map_sum]
  exact Finset.sum_congr rfl fun t _ =>
    (sparsePacket_sum A C a dual T t hj hw hc (x t)).symm

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
