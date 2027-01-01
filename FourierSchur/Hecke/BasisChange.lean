import FourierSchur.PulseCircuits.WireSides
import FourierSchur.PulseCircuits.BankJoinCert
import FourierSchur.AlphabetCircuits.SparseFeesPrinted
import FourierSchur.PulseCircuits.SparseCapSeedAction
import FourierSchur.PulseCircuits.SparseCapSeedJoin
import FourierSchur.AlphabetCircuits.ActiveKeysJoint
import FourierSchur.PulseCircuits.PortIntro
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.Gaussian.RowCircuit
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.PulseGeneration.MatrixCell
import FourierSchur.AlphabetCircuits.FanRequest
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM

-- Pulse Slot Wire Sparse Terminal
section

/-! The sparse driver with both annotation registers at a binary request. Both branches receive independent device and price data and yield a common reversible error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open Restrict (Fits Raw act)
open Retained (weight)
open Rack (groupBits localBits)
attribute [local irreducible] Rack.groupBits Rack.localBits Fan.Request.exponent
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

attribute [local irreducible] dataWidth spanSize live Query.combine encoded
attribute [local irreducible] sparseWork fanAccuracy height sites high low
theorem sparseTerminal (hA : 0 ≤ A)
    {V : sparseRowsType A r u T} (hL : allSizes (budget A r) 1 ≤ height z)
    (hc : Restrict.Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (hv : ∀ i, valid (u:=sparseWork A r u T i z) (b:=supplyBits A r z)
      (device i) (dep i) (calls i) (cost i) (cutoff_fits z) (ambient_fits z) hc i
      (Real.exp (-(fanAccuracy A r)*height z)) (fun j => sparseRow A r u T V i z j.val)) :
    let F := sparseCircuit hA r u T V z
    sides device dep (sideCalls (precision A r z) calls)
      (sideFee (precision A r z) (fanData z) cost) F ∧
    arrived F (precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(budget A r)*height z)) := by
  dsimp only
  unfold sparseCircuit output driver combined sizeAt fanData
  have hp : precision A r z < timePrecision (height z) (budget A r) 1 := precision_lt hA r z
  have he : tol (precision A r z) (Real.exp (-(fanAccuracy A r)*height z)) ≤
      Real.exp (-(budget A r)*height z) := by
    unfold fanAccuracy
    exact tolerated hp hL
  exact split_routed (U:=fun i => sparseWork A r u T i z)
    (V:=fun i j => sparseRow A r u T V i z j.val)
    (h:=cutoff_fits z) (hw:=ambient_fits z) (hc:=hc)
    (device:=device) (dep:=dep) (calls:=calls) (cost:=cost)
    (precision_lt hA r z).le (sites_pos z) (Real.exp_pos _).le he hv

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Plane
section

/-! The signed row acts on the joint sum of all sparse sectors. The same identity holds for its exact adjoint. -/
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

def sparsePlane (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (hj : j ≤ sparseDim z)
    (hw : Fan.Request.dim z ≤ sparseDim z) (hc : sparseFits z j) (v : sparseRaw z j) :=
  Model.clean _ (SparseFees.labels A C z)
    (∑ i : SparseFees.Branches z,
      seedStart A C a dual T z t (ActiveKeys.Stamp.entry i) (ActiveKeys.Stamp.exitWord i)
        (wordsAt (Restrict.embed hj hw hc v) i))

theorem sparseWrite_raw (A C a : ℝ) (dual : Bool) (T B : ℕ → ℕ) (z i : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hc : sparseFits z j) (x : sparseRaw z j) :
    run (sparseWrite A C a dual T B z i)
      (ReachPad (sparsePacket_room A C a dual T z) (packet hj hw hc x)) =
    sparsePlane A C a dual T z (timeWord (sparsePrecision A C z) (B z) i) hj hw hc x := by
  have h := sparseWrite_packet A C a dual T B z i (packet hj hw hc x)
  have e := sparsePacket_sum A C a dual T (timeWord (sparsePrecision A C z) (B z) i) hj hw hc x
  dsimp only [SparseFees.wordWidth, dataWidth,sparsePlane] at h e ⊢
  exact h.trans e

theorem sparsePhysical_packet_norm (ha : 0 ≤ a₁) (T : ℕ → ℕ)
    (G : ∀ c, Circuit (2*c+T c)) (Q : Tape.Loader A C a₁ dual) (J B : ℕ → ℕ) (z i : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hc : sparseFits z j) (x y : sparseRaw z j) :
    let t := timeWord (sparsePrecision A C z) (B z) i
    let V := sparsePhysical A C a₁ dual ha T G Q J B z i
    let U := SparseFees.machine A C a₁ dual ha T G Q J z
    let h := sparsePacket_room A C a₁ dual T z
    let E := packet hj hw hc
    let P := sparsePlane A C a₁ dual T z t hj hw hc
    ‖defect V h (E x) (E y)‖ = ‖run U (P x) - P y‖ ∧
    ‖defect (dagger V) h (E y) (E x)‖ = ‖run (dagger U) (P y) - P x‖ := by
  dsimp only [sparsePhysical]
  exact sparseUnload_norm _ _ _ _ _ _ _
    (sparseWrite_raw A C a₁ dual T B z i hj hw hc x)
    (sparseWrite_raw A C a₁ dual T B z i hj hw hc y)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Live
section

/-! Generate the actual sparse list on the native request order. The same transcript certifies its exact adjoint. -/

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

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

open Query.Wire (high low size route_le bits_fit cutoff_fits)

theorem sparse_live (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    Query.Wire.size (Query.Wire.precision A r z) (sites z) (Nat.clog 2 (cutoff z)) ≤
      sparseSize A r u T z :=
  route_le (p:=high z) (w:=low z) (Nat.add_sub_of_le (bits_fit (cutoff_fits z))).symm
    (Query.fits_size (Query.Wire.precision A r z) (Physical.dataWidth (sites z) (high z) (low z))
      (fun i => sparseWork A r u T i z))

def orderedCircuit (hA : 0 ≤ A) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c)) (Q : Loaders A r a) (z : ℕ) :=
  nativeOrder (j:=cutoff z) (sparse_live A r a T z)
    (sparseCircuit hA r a T (sparseDevices A r a ha T Z Q) z)

theorem ordered_uniform (hA : 0 ≤ A) (ha₀ : 0 ≤ a₀) (ht : Fast T)
    (hg : Uniform parameters _ Z)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q₀ d)) :
    let V := orderedCircuit hA r a₀ ha₀ T Z Q₀
    Fast (sparseSize A r a₀ T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) := by
  obtain ⟨hw,hf,_⟩ := sparsePrinted hA ha₀ ht hg hq
  exact ⟨hw,generated_order (I:=Query.Wire.precision A r) (J:=sites) (T:=cutoff)
    (S:=sparseSize A r a₀ T) (F:=sparseCircuit hA r a₀ T (sparseDevices A r a₀ ha₀ T Z Q₀))
    (Query.Wire.precision_fast A r) hw (sparse_live A r a₀ T) hf⟩

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Point
section

/-! Specialize the coherently controlled sparse bundle to a single signed physical clock word, preserving its complete occupation sum. -/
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

open ActiveKeys (Clocks)
open Restrict (act)
attribute [local irreducible] sparsePacket sparseInlet sparseData seedStart sparseExtent
  sparsePort Interlock.close sparseWrite SparseFees.machine

def sparsePoint (t : Clocks A C z) (v : sparseRaw z j) : sparseFamily A C z j :=
  fun y => if y = t then v else 0

theorem sparsePoint_norm (t : Clocks A C z) (v : sparseRaw z j) :
    Real.sqrt (∑ y, ‖sparsePoint (A:=A) (C:=C) (z:=z) t v y‖^2) = ‖v‖ := by
  rw [Finset.sum_eq_single t]
  · simp only [sparsePoint,if_true,Real.sqrt_sq (norm_nonneg _)]
  · intro y _ h
    simp [sparsePoint,h]
  · simp

theorem sparsePoint_supported (t : Clocks A C z) (v : sparseRaw z j)
    (h : |Signed.duration (sparsePrecision A C z) t| ≤ 1) :
    ∀ y, sparsePoint (A:=A) (C:=C) (z:=z) t v y ≠ 0 →
      |Signed.duration (sparsePrecision A C z) y| ≤ 1 := by
  intro y hy
  by_cases he : y = t
  · exact he.symm ▸ h
  · exact (hy (if_neg he)).elim

theorem sparsePoint_evolve (dual : Bool) (t : Clocks A C z) (v : sparseRaw z j) :
    (fun y => act dual (Signed.duration (sparsePrecision A C z) y)
      (sparsePoint (A:=A) (C:=C) (z:=z) t v y)) =
      sparsePoint (A:=A) (C:=C) (z:=z) t (act dual (Signed.duration (sparsePrecision A C z) t) v) := by
  funext y
  simp only [sparsePoint]
  split
  · next he => subst y; rfl
  · exact Restrict.act_null _ _

theorem sparseBundle_point (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ)
    (t : Clocks A C z) (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hc : sparseFits z j) (v : sparseRaw z j) :
    sparseBundle A C a dual T z hj hw (sparsePoint (A:=A) (C:=C) (z:=z) t v) =
      sparsePlane A C a dual T z t hj hw hc v := by
  rw [sparseBundle_eq A C a dual T z hj hw hc,Finset.sum_eq_single t]
  · simp only [sparsePoint,if_true]
    exact sparsePacket_sum A C a dual T t hj hw hc v
  · intro y _ h
    simp only [sparsePoint,if_neg h,map_zero]
    exact map_zero _
  · simp

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Sparse Joint
section

/-! Coherent signed-clock control on all sparse sectors, including the label copy and its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open ActiveKeys (Stamp)

open PulseSlot.Variable.Restrict (act)

def evolveAll (A C : ℝ) (dual : Bool) (z : ℕ) (x : sparseFamily A C z j) : sparseFamily A C z j :=
  fun t => act dual (PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t) (x t)

theorem guarded_bound
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : sparseFamily A C z j)
    (hj : j ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := sparseBundle A C a dual T z (hj.trans hw) hw
    let y := evolveAll A C dual z x
    let V := seedCap A C a dual ha₀ T z
    let G := SparseFees.guarded A C a dual (seedMemory a) T Q z j V Z
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  intro B y V G ε
  unfold B G SparseFees.guarded ε
  with_reducible refine (sparseBranch_join A C a dual T z (hj.trans hw) hw x y
    (SparseFees.digital A C a dual (seedMemory a) T Q z j V Z) _ (Real.exp_pos _).le ?_)
  rintro ⟨t,i⟩
  have ht' : x t i ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1 := by
    intro hh
    apply ht t
    intro hz
    exact hh (by rw [hz]; rfl)
  have hh := digital_bound (z:=z) (θ:=θ) hQ hr hs t ha hA H hD hd hk
    (Stamp.entry i) (Stamp.exitWord i) hZ ha₀ (x t i) hj hw hb hp ht'
  dsimp only [sparseBranch,y,evolveAll,V,Restrict.act]
  dsimp only [encoded] at hh
  with_reducible exact hh.1

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Terminal
section

/-! Sum the public clock and both directions of the exact device circuit at the required external tolerance. -/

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

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

open Query.Wire (high low size route_le bits_fit cutoff_fits)

open Query.Wire (sparseRaw sparseFits_of_limit sparseDim_room sparsePacket_room sparseFan_fit
   sparseRow_valid sparseTerminal sparseFan_sparse sparseFraction sparseAlphabet)
open PulseCompact (defect)

theorem terminal (hA : 0 ≤ A) (V : sparseRowsType A r a₀ T)
    (hl : floorLevel A r a₀ ≤ height z)
    (hs : sites z < 2 ^ Physical.field z.unpair.1)
    (hp : ∀ d i, PulseSlot.Visit.budget (fanBox A r a₀ z) 0 (V d (fan z) i)
      (Digit.calls A r a₀ z d) (sites z * (E₀ d).eval (height z)))
    (hv : ∀ d (i : Fin (sparseFraction A r (fan z)+2)) (v : sparseRaw (fan z) (sparseAlphabet (fan z))),
      let hd := sparseFan_sparse hs
      let hj : sparseAlphabet (fan z) ≤ Fan.Request.dim (fan z) := Digit.alphabet_le z
      let E := Physical.packet (hj.trans (sparseDim_room hd)) (sparseDim_room hd)
        (sparseFits_of_limit hd (sparseAlphabet (fan z)))
      let h := sparsePacket_room (fanAccuracy A r) (precisionFactor a₀) a₀ d T (fan z)
      ‖defect (V d (fan z) i.val) h (E v)
        (E (Restrict.act d (Retained.weight (sparseFraction A r (fan z)) i) v))‖ ≤
          ‖v‖ * Real.exp (-(fanAccuracy A r)*height z)) :
    let F := sparseCircuit hA r a₀ T V z
    sides (fun _ => fanBox A r a₀ z) (fun _ => 0)
      (inUse A r a₀ z) (spent A r z E₀) F ∧
    arrived F (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z)) := by
  unfold inUse spent
  have hj : sparseAlphabet (fan z) = cutoff z := by
    unfold sparseAlphabet
    exact Query.Wire.fan_cutoff z
  have hj' : sparseAlphabet (fan z) ≤ Fan.Request.dim (fan z) := by
    rw [hj,fan_dim]
    exact min_le_left _ _
  exact sparseTerminal (V:=V) (device:=fun _ => fanBox A r a₀ z) (dep:=fun _ => 0)
    (calls:=Digit.calls A r a₀ z) (cost:=fun d => sites z*(E₀ d).eval (height z)) hA
    (max_le_iff.mp (max_le_iff.mp hl).1).1 (sparseFan_fit hs)
    (fun d => sparseRow_valid (D:=fanBox A r a₀ z) (d:=0) (q:=Digit.calls A r a₀ z d)
      (cost:=sites z*(E₀ d).eval (height z)) V z d hs hj (Query.Wire.sparseFraction_fan A r z)
      hj' (sparseFan_fit hs) (fun i => hp d i.val) (hv d))

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Translate
section

/-! Transport the controlled-machine estimates to precisely the row and sign requested by the binary query. -/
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

open ActiveKeys (Clocks)
open Restrict (act)
attribute [local irreducible] sparsePacket sparseInlet sparseData seedStart sparseExtent
  sparsePort Interlock.close sparseWrite SparseFees.machine sparsePlane sparseBundle

theorem sparseTranslate (ha : 0 ≤ a₁) (T : ℕ → ℕ)
    (G : ∀ c, Circuit (2*c+T c)) (Q : Tape.Loader A C a₁ dual)
    (J B : ℕ → ℕ) (z : ℕ)
    (hj : J z ≤ Fan.Request.dim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hc : sparseFits z (J z)) (hb : B z ≤ sparsePrecision A C z)
    (i : Fin (B z+2)) (v : sparseRaw z (J z)) (δ : ℝ)
    (hg : ∀ x : sparseFamily A C z (J z),
      (∀ t, x t ≠ 0 → |Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) →
      let L := sparseBundle A C a₁ dual T z (hj.trans hw) hw
      let y := fun t => act dual (Signed.duration (Timed.precision A C (Fan.Request.input z)) t) (x t)
      let U := SparseFees.machine A C a₁ dual ha T G Q J z
      let ε := Real.sqrt (∑ t, ‖x t‖^2)*δ
      ‖run U (L x) - L y‖ ≤ ε ∧ ‖run (dagger U) (L y) - L x‖ ≤ ε) :
    let V := sparsePhysical A C a₁ dual ha T G Q J B z i.val
    let E := packet (hj.trans hw) hw hc
    let h := sparsePacket_room A C a₁ dual T z
    let y := act dual (Retained.weight (B z) i) v
    ‖defect V h (E v) (E y)‖ ≤ ‖v‖*δ ∧
      ‖defect (dagger V) h (E y) (E v)‖ ≤ ‖v‖*δ := by

  let t : Clocks A C z := timeWord (sparsePrecision A C z) (B z) i.val
  have he : Signed.duration (sparsePrecision A C z) t = Retained.weight (B z) i := duration_weight hb i
  have ht : |Signed.duration (sparsePrecision A C z) t| ≤ 1 := by
    rw [he]
    exact Retained.weight_bound (B z) i
  have hh := hg (sparsePoint (A:=A) (C:=C) (z:=z) t v)
    (sparsePoint_supported (A:=A) (C:=C) (z:=z) t v ht)
  dsimp only at hh ⊢
  erw [sparsePoint_evolve (A:=A) (C:=C) (z:=z) dual t v,
    sparsePoint_norm (A:=A) (C:=C) (z:=z) t v,he] at hh
  erw [sparseBundle_point A C a₁ dual T t (hj.trans hw) hw hc v,
    sparseBundle_point A C a₁ dual T t (hj.trans hw) hw hc (act dual (Retained.weight (B z) i) v)] at hh
  have hu := sparsePhysical_packet_norm ha T G Q J B z i.val (hj.trans hw) hw hc
    v (act dual (Retained.weight (B z) i) v)
  dsimp only at hu
  exact ⟨hu.1.trans_le hh.1,hu.2.trans_le hh.2⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Sparse Machine
section

/-! The sparse clocked machine uses its actual loader, preparation and computation registers. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Book
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Retained PulseAddress.Bank
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open Query.Wire
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open Interlock.Packet (ClockInput Times)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
open Fan.Request (level limit exponent depth slots)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open PulseGrid (traceTimes CircuitBound)
open PulseCompact.Program.Expanded (Represents)
open HaarFinalParam (bits power cut)
open HaarLoops (States)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.limit Fan.Request.dim
variable {A C a : ℝ} {dual : Bool} {z k l : ℕ} {T M : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (quality clockDepth)
open PulseCompact (clockWord)
open HaarDynamics (chosen_nonzero)
open PaddedPhysical (smallPower repetitions)
variable {I : Type*}
open ClockLift.Request (target)
open SparseFees (equipped)
open Basis.SparseBoundary (signal)
open PulseSlot.Variable (registerPair Frame)
attribute [local irreducible] Fan.Request.slots Fan.Request.depth
  ClockLift.Request.capacity ClockLift.Request.rounds

variable {Q : Tape.Loader A C a dual}
open ActiveKeys (selected)

variable {j : ℕ}

attribute [local irreducible] Query.Wire.seedStart seedBranches seedCap sparseClocked sparseExtent
  sparseInlet sparseState seedDesign equipped Fan.Request.exponent Masked.loaded
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Vacua (precisionFactor)
theorem machine_bound (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hsparse : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (hj : J z ≤ Fan.Request.dim z)
    (x : sparseFamily A (precisionFactor a) z (J z))
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := sparseBundle A (precisionFactor a) a dual T z (hj.trans (sparseDim_room hsparse)) (sparseDim_room hsparse)
    let y := evolveAll A (precisionFactor a) dual z x
    let G := SparseFees.machine A (precisionFactor a) a dual ha₀ T Z Q J z
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  obtain ⟨θ,hq,hr,hs⟩ := Vacua.provides (z:=z) (Q:=Q) hQ
  obtain ⟨H,hb,hp⟩ := Vacua.ready A a _ hL
  unfold SparseFees.machine SparseFees.circuit
  have hh := guarded_bound (Q:=Q) (z:=z) (θ:=θ)
    hq hr hs ha hA H hd hd₁ hsparse hz ha₀ x hj (sparseDim_room hsparse) hb hp ht
  unfold SparseFees.guarded at hh
  with_reducible exact hh

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Layout
section

/-! The two printed native-order traversals have the same complete invoice even before any accuracy guarantee is used. -/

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

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

open Query.Wire (high low size route_le bits_fit cutoff_fits)

open Query.Wire (sparseRaw sparseFits_of_limit sparseDim_room sparsePacket_room sparseFan_fit
   sparseRow_valid sparseTerminal sparseFan_sparse sparseFraction sparseAlphabet)
open PulseCompact (defect)

open NandCompiler (ket zeros)
open ActiveKeys (machine_ready)

theorem ordered_paid (hA : 0 ≤ A) (r : ℕ) (ha₀ : 0 ≤ a₀)
    (ha : (power countPower:ℝ) ≤ a₀) (ht : Fast T)
    (hg : Uniform parameters _ Z) (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ (Q : Loaders A r a₀) (X E S : Polynomial ℕ),
      let V := orderedCircuit hA r a₀ ha₀ T Z Q
      (∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) ∧
      Fast (sparseSize A r a₀ T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a₀ ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a₀ * height z) → (sites z:ℝ) ≤ Real.exp (a₀ * height z) →
      sites z < 2 ^ Physical.field z.unpair.1 →
      (∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a₀) a₀ d
        (Fan.Request.input (fan z)) (Q d (Fan.Request.input (fan z)))) ∧
      let L := height z
      let K := sites z
      let b := sizeCall z
      let lib := PulseSlot.Visit.parts (fanBox A r a₀ z) b 0
      let l := List.replicate (uses A r a₀ z) b
      sparseSize A r a₀ T z ≤ K*X.eval L ∧
      ambient z * b ≤ max (ambient z) K * groupScale.eval L ∧
      squares l ≤ K*S.eval L ∧
      (∃ g ≤ K * E.eval L, Billed lib (V z) g l ∧ Billed lib (dagger (V z)) g l) ∧
      Priced lib ((fanPrice A r a₀).eval L) ∧
      sparseSize A r a₀ T z + (V z).length + (dagger (V z)).length ≤
        K * (X+2*(E+S*fanPrice A r a₀)).eval L := by
  obtain ⟨Q,X,E,S,hq,_,_,_,h⟩ := printed hA r ha₀ ha ht hg hZ
  obtain ⟨hw,hf,hi⟩ := ordered_uniform hA ha₀ ht hg hq
  refine ⟨Q,X,E,S,hq,hw,hf,hi,?_⟩
  intro z hl hd hD hK hs
  obtain ⟨hr,hx,hb,hh,⟨g,hg,hf₀,hi₀⟩,hp,hc⟩ := h z hl hd hD hK hs
  unfold orderedCircuit nativeOrder
  refine ⟨hr,hx,hb,hh,⟨g,hg,Query.Wire.relabel_trace (parts_close _ _ _) hf₀ _,?_⟩,hp,?_⟩
  · erw [Query.Wire.route_reverse]
    exact Query.Wire.relabel_trace (parts_close _ _ _) hi₀ _
  erw [dagger_cost,relabel_length]
  rw [dagger_cost] at hc
  exact hc

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Sparse Cap Seed Weight
section

/-! The sparse digit and its inverse approximate the signed requested weight
on every packet, with the vacuum, clock and loader workspaces restored. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet
open DigitalPulse.Edge.Directory.Connect.Clock.Wave (calibrated)
open Vacua (precisionFactor)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
open scoped Classical Real
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit
  Fan.Request.dim Fan.Request.exponent Fan.Request.slots Fan.Request.depth sparseBundle
  SparseFees.machine sparsePhysical
variable {A a : ℝ} {r z : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {Q : sparseLoaders A r a}

theorem sparsePhysical_weigh_both (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower : ℝ) ≤ a)
    (hl : Digit.floorLevel A r a ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (a * height z))
    (hs : sites z < 2 ^ Physical.field z.unpair.1)
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (d : Bool) (hq : Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    (i : Fin (sparseFraction A r (fan z)+2)) (v : sparseRaw (fan z) (sparseAlphabet (fan z))) :
    let h₀ := sparseFan_sparse hs
    let hj : sparseAlphabet (fan z) ≤ Fan.Request.dim (fan z) := Digit.alphabet_le z
    let E := Physical.packet (hj.trans (sparseDim_room h₀)) (sparseDim_room h₀)
      (sparseFits_of_limit h₀ (sparseAlphabet (fan z)))
    let h := sparsePacket_room (fanAccuracy A r) (precisionFactor a) a d T (fan z)
    let V := sparseDevices A r a ha₀ T Z Q d (fan z) i.val
    let y := Restrict.act d (Retained.weight (sparseFraction A r (fan z)) i) v
    ‖defect V h (E v) (E y)‖ ≤ ‖v‖ * Real.exp (-(fanAccuracy A r)*height z) ∧
    ‖defect (dagger V) h (E y) (E v)‖ ≤ ‖v‖ * Real.exp (-(fanAccuracy A r)*height z) := by
  have hk := sparseFan_sparse hs
  have hj : sparseAlphabet (fan z) ≤ Fan.Request.dim (fan z) := Digit.alphabet_le z
  have hh := Digit.Book.machine_bound (Z:=Z) (fanAccuracy A r) a d ha₀ (Q d)
    sparseAlphabet (fan z) hq hz (fanAccuracy_pos hA r) ha
    (ActiveKeys.machine_ready (Digit.threshold_fan hl)).1
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_dim]; exact hd) hk hj
  unfold Digit.Book.evolveAll at hh
  have e := sparseTranslate ha₀ T Z (Q d) sparseAlphabet (sparseFraction A r) (fan z)
    hj (sparseDim_room hk) (sparseFits_of_limit hk _) (sparseFraction_le ha₀ A r z)
    i v (Real.exp (-(fanAccuracy A r)*Fan.Request.level (fan z))) hh
  rw [fan_level] at e
  dsimp only [sparseDevices]
  with_reducible exact e

theorem sparsePhysical_weigh (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower : ℝ) ≤ a)
    (hl : Digit.floorLevel A r a ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (a * height z))
    (hs : sites z < 2 ^ Physical.field z.unpair.1)
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (d : Bool) (hq : Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    (i : Fin (sparseFraction A r (fan z)+2)) (v : sparseRaw (fan z) (sparseAlphabet (fan z))) :
    let h₀ := sparseFan_sparse hs
    let hj : sparseAlphabet (fan z) ≤ Fan.Request.dim (fan z) := Digit.alphabet_le z
    let E := Physical.packet (hj.trans (sparseDim_room h₀)) (sparseDim_room h₀)
      (sparseFits_of_limit h₀ (sparseAlphabet (fan z)))
    let h := sparsePacket_room (fanAccuracy A r) (precisionFactor a) a d T (fan z)
    let V := sparseDevices A r a ha₀ T Z Q d (fan z) i.val
    let y := Restrict.act d (Retained.weight (sparseFraction A r (fan z)) i) v
    ‖defect V h (E v) (E y)‖ ≤ ‖v‖ * Real.exp (-(fanAccuracy A r)*height z) :=
  (sparsePhysical_weigh_both (Z:=Z) (Q:=Q) hA ha₀ ha hl hd hD hs hz d hq i v).1

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Original Alphabet Sparse Fees Ordered
section

/-! The directly generated two-way list implements the native digital step on every sparse key with the external tolerance and the exact guarded box transcript. -/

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

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

open Query.Wire (high low size route_le bits_fit cutoff_fits)

open Query.Wire (sparseRaw sparseFits_of_limit sparseDim_room sparsePacket_room sparseFan_fit
   sparseRow_valid sparseTerminal sparseFan_sparse sparseFraction sparseAlphabet)
open PulseCompact (defect)

open NandCompiler (ket zeros)
open ActiveKeys (machine_ready)

theorem ordered (hA : 0 ≤ A) (r : ℕ) (ha₀ : 0 ≤ a₀)
    (ha : (power countPower:ℝ) ≤ a₀) (ht : Fast T)
    (hg : Uniform parameters _ Z) (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c)) :
    ∃ (Q : Loaders A r a₀) (X E S : Polynomial ℕ),
      let V := orderedCircuit hA r a₀ ha₀ T Z Q
      Fast (sparseSize A r a₀ T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a₀ ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a₀ * height z) → (sites z:ℝ) ≤ Real.exp (a₀ * height z) →
      sites z < 2 ^ Physical.field z.unpair.1 →
      let L := height z
      let K := sites z
      let b := sizeCall z
      let lib := PulseSlot.Visit.parts (fanBox A r a₀ z) b 0
      let l := List.replicate (uses A r a₀ z) b
      sparseSize A r a₀ T z ≤ K*X.eval L ∧
      ambient z * b ≤ max (ambient z) K * groupScale.eval L ∧
      squares l ≤ K*S.eval L ∧
      (∃ g ≤ K * E.eval L, Billed lib (V z) g l ∧ Billed lib (dagger (V z)) g l) ∧
      nativeWorks (V z) (Query.Wire.precision A r z) K (cutoff z) (ambient z)
        (Real.exp (-(Query.Wire.budget A r)*L)) := by
  obtain ⟨Q,X,E,S,_,hw,hf,hi,h⟩ := ordered_paid hA r ha₀ ha ht hg hZ
  obtain ⟨_,R,hv⟩ := at_keys hA r ha₀ ha hZ
  refine ⟨Q,X,E,S,hw,hf,hi,?_⟩
  intro z hl hd hD hK hs
  obtain ⟨hr,hx,hb,hh,hc,_⟩ := h z hl hd hD hK hs
  have hp := (hv z hl hd hD hK hs).2 Q
  have he := terminal (E₀:=R) hA (sparseDevices A r a₀ ha₀ T Z Q) hl hs
    (fun d => hp d (hr d))
    (fun d => Query.Wire.sparsePhysical_weigh (Q:=Q) hA ha₀ ha hl hd hD hs hz d (hr d))
  exact ⟨hx,hb,hh,hc,he.2.native_works⟩

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Native
section

/-! The complete sparse slot theorem uses one uniformly generated circuit family, with both orientations charged against the shared library at every public request. -/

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

open Query.Wire (fan fanAccuracy height sites cutoff ambient fan_dim fan_level fan_limit fan_exponent
   fanData_bounds fanAccuracy_pos sides arrived)
open PulseSlot.Variable
open Digit (floorLevel threshold_fan sizeCall uses inUse spent Loaders alphabet fraction)
open Vacua (precisionFactor)
variable {r : ℕ}
attribute [local irreducible] Query.Wire.fanAccuracy height sites Physical.field HaarFinalParam.bits

open QueryPhysical (Library Compiles digitalStep)
open Query.Wire (parts_close closesUnderWires)
open QueryPulseThreshold (callBits)
open Digit (request)
variable {D₀ L₀ K M₁ : ℕ}
open Query.Wire (sparseFanWidth sparseSize sparseWork sparseDevices sparseCircuit sparsePrinted
  sparse_split sparseFan_labels fanBits_strict fanData)
attribute [local irreducible] sparseWork Physical.dataWidth Query.Wire.precision
  Query.Wire.high Query.Wire.low

open Query.Wire (sparseRowsType sparseRow sides_route split_combine precision_lt sites_pos
  nativeOrder nativeWorks generated_order parts_close)
open Digit (recorded)
variable {Q₀ : Loaders A r a₀} {E₀ : Bool → Polynomial ℕ}

open Query.Wire (high low size route_le bits_fit cutoff_fits)

open Query.Wire (sparseRaw sparseFits_of_limit sparseDim_room sparsePacket_room sparseFan_fit
   sparseRow_valid sparseTerminal sparseFan_sparse sparseFraction sparseAlphabet)
open PulseCompact (defect)

open NandCompiler (ket zeros)
open ActiveKeys (machine_ready)

theorem native_slots (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a₀)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (sparseSize A r a₀ T z), ∃ G R : Polynomial ℕ,
      Fast (sparseSize A r a₀ T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ M₀ D L : ℕ, floorLevel A r a₀ ≤ L → 1 ≤ D →
        (D:ℝ) ≤ Real.exp (a₀*L) → (M₀:ℝ) ≤ Real.exp (a₀*L) →
        let lib := menu A r a₀ M₀ D L
        let b := callBits L (A+4+6) 1 r
        let ε := Real.exp (-(Query.Wire.budget A r)*L)
        (∀ u : ℕ, M₀ ≤ D*u → Priced lib (u^3*R.eval L)) ∧
        ∀ K j : ℕ, 0 < K → K ≤ M₀ → j ≤ D → K < 2^HaarFinalParam.bits L countPower D →
        let z := request L K D j
        let G₀ := G.eval L
        Digit.recorded lib (V z) b K j D G₀ ε (List.replicate (uses A r a₀ z) (sizeCall z)) ∧
        Compiles lib (digitalStep b K j D) (K*G₀) (max 1 ((K:ℝ)/D)*G₀) ε ∧
        ∀ u : ℕ, 1 ≤ u → M₀ ≤ D*u →
          sparseSize A r a₀ T z + (V z).length + (dagger (V z)).length ≤
            K * (u^3 * (G+2*(G+G*R)).eval L) := by
  have ha₀ : 0 ≤ a₀ := le_trans (Nat.cast_nonneg _) ha
  obtain ⟨Q,X,F,S,hw,hf,hi,h⟩ := ordered hA r ha₀ ha ht hu hb hz
  let V := orderedCircuit hA r a₀ ha₀ T Z Q
  let R := fanPrice A r a₀
  have hR := price_menu_scaled hA r ha
  refine ⟨V,X+F+S+groupScale,R,hw,hf,hi,?_⟩
  intro M₀ D L hl hd hD hM lib b ε
  refine ⟨hR M₀ D L,?_⟩
  intro K j hk hm hj hs z G₀
  have h₁ : 1 ≤ L := (by decide : 1 ≤ 240).trans
    (machine_ready (max_le_iff.mp hl).2).2.1
  have ht₀ := encode h₁ hd hk hm hj hD hM hs hl
  obtain ⟨hl',hd',hD',hK',hk'⟩ := inputs ht₀
  obtain ⟨hx,_,hs₀,⟨g,hg,hu₀,hi₀⟩,he⟩ := h z hl' hd' hD' hK' hk'
  have hw₀ := record_step X F S ht₀ hx hg hs₀ hu₀ hi₀ he
  have ek : sites z = K := (Query.Wire.unpack_key h₁ hk hj).2.2.1
  have ej : cutoff z = j := (Query.Wire.unpack_key h₁ hk hj).2.2.2
  change Digit.recorded lib (V z) b (sites z) (cutoff z) D G₀ ε
    (List.replicate (uses A r a₀ z) (sizeCall z)) at hw₀
  rw [ek,ej] at hw₀
  exact ⟨hw₀,hw₀.compiles (menu_closed A r a₀ M₀ D L),
    fun u hu hm' => Digit.recorded.total (G:=X+F+S+groupScale) (R:=R)
      (L:=L) hw₀ hu (hR M₀ D L u hm')⟩

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Bank Join Sparse
section

/-! The sparse side implements the strict inequality in the binary branch. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (machineSize closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSize floorLevel HaarFinalParam.bits

theorem sparse_issued (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    Issued A r a (Query.Wire.sparseSize A r a T) (SparseFees.menu A r a)
      (fun L D K => K < band L D) := by
  obtain ⟨F,G,R,hw,hf,_,hc⟩ := SparseFees.native_slots hA r ha ht hu hb hz
  refine ⟨F,G,R,hw,hf,?_⟩
  rintro M D L ⟨hL,hd,hD,hM⟩
  obtain ⟨hp,h⟩ := hc M D L hL hd hD hM
  exact ⟨hp, fun K j hk hm hj hs => (h K j hk hm hj hs).1⟩

def pool (A : ℝ) (r : ℕ) (a : ℝ) (M D L : ℕ) : Library :=
  combined (SparseFees.menu A r a M D L) (menu A r a M D L)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Supply
section

/-! A single physical family for all slots. Only the one-coordinate vacuum
preparation is an input. It is shared between the two native implementations. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (machineSize closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSize floorLevel HaarFinalParam.bits
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {u d : ℕ}

theorem supply (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V G R, Published A r a V G R (pool A r a) :=
  publish (X:=SparseFees.fanPrice A r a) (SparseFees.menu_closed A r a)
    (Digit.menu_closed A r a) (SparseFees.price_menu hA r ha)
    (sparse_issued hA r ha ht hu hb hz) (dense_issued hA r ha ht hu hb hz)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Port Exact Clock
section

/-! Interpret a rounded real clock on the very same physical input wires.
No relabelling circuit is used. Each reference amplitude can carry a different
real time even when the finite clocks agree. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

theorem state_difference (v w : Sections b K j) :
    ‖nativeState v - nativeState w‖ = ‖QueryPhysical.state v - QueryPhysical.state w‖ := by
  rw [← (transport (dictionary b K j)).norm_map, map_sub,dictionary_state,dictionary_state]

theorem real_time (hw : nativeWorks F b K j D δ) (hD : 0 < D)
    (h : nativeWidth b K j ≤ n)
    (t : Controls b K → ℝ) (v : Sections b K j) (hv : Supported D v)
    (ht : ∀ c, v c ≠ 0 → |t c| ≤ 1 ∧ quant b (t c) = c.1) :
    let x := nativeState v
    let y := nativeState (pulse D t v)
    ‖defect F h x y‖ ≤ ‖x‖ * (δ + roundoff b K j D) := by
  intro x y
  let z := nativeState (pulse D digital v)
  have hc : ‖defect F h x z‖ ≤ δ*‖x‖ :=
    (hw.choose_spec x z (nativeStep_iff.mpr ⟨v,hv,rfl,rfl⟩)).1
  rw [mul_comm,add_mul]
  unfold defect
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad h z) _).trans (add_le_add hc ?_)
  rw [← map_sub, LinearIsometry.norm_map]
  unfold x y z
  rw [state_difference,native_norm]
  exact rounding hD t v ht

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Port Exact Action
section

/-! Keep arbitrary ancillary amplitudes and all output work bits in the error. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

def RealAction (F : Circuit n) (b K j D : ℕ) (δ : ℝ) : Prop :=
  ∃ h : nativeWidth b K j ≤ n,
    ∀ (I : Type*) (v : I → Sections b K j) (t : I → Controls b K → ℝ),
      (∀ i, Supported D (v i)) →
      (∀ i c, v i c ≠ 0 → |t i c| ≤ 1 ∧ quant b (t i c) = c.1) →
      HasSum (fun i => ‖nativeState (v i)‖^2) 1 →
      let x := fun i => nativeState (v i)
      let y := fun i => nativeState (pulse D (t i) (v i))
      let e := fun i => ‖defect F h (x i) (y i)‖^2
      let d := fun i => ‖defect (dagger F) h (y i) (x i)‖^2
      (Summable e ∧ Real.sqrt (∑' i, e i) ≤ δ) ∧
        (Summable d ∧ Real.sqrt (∑' i, d i) ≤ δ)

theorem real_reference {ε : ℝ} (hw : nativeWorks F b K j D δ)
    (hD : 0 < D) (he : 0 ≤ ε) (hb : δ + roundoff b K j D ≤ ε) :
    RealAction F b K j D ε := by
  refine ⟨hw.choose,?_⟩
  intro I v t hv ht hn x y e d
  unfold e d defect
  refine ActiveKeys.by_reference F (fun i => ReachPad hw.choose (x i))
    (fun i => ReachPad hw.choose (y i)) (fun i => ‖x i‖) ε he hn ?_
  intro i
  rw [Interlock.opposite]
  apply and_self_iff.mpr
  exact (real_time hw hD hw.choose (t i) (v i) (hv i) (ht i)).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Port Exact Supply
section

/-! Instantiate both native devices with the uniform signed Gaussian preparation.
The single coordinate circuit is the one whose work and forward error are charged. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open HaarFinalParam (power)
open PaddedPhysical (countPower)

theorem gaussian_supply (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ V G R, Published A r a V G R (pool A r a) := by
  obtain ⟨T,P,Z,ht,hu,_,hz⟩ := DiscreteGaussianSpec.gaussian
  exact supply (P:=P) hA r ha ht hu (fun c h => (hz c h).1) (fun c h => (hz c h).2)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Mirror Action
section

/-! Reversal exchanges the source and target, and conjugation mirrors both.
For these orientations the full error vectors have the same norm,
including every auxiliary wire and entangled reference. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWidth nativeState)
open OriginalAlphabet
open PulseCompact (defect)
open ElementaryFixed (quant)
open QuerySegmentsConjugate (bar run_bar bar_sub bar_norm)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*} {lib : Library}

def flipState (c i : Bool) (x y : Space m) : Space m :=
  let v := if i then y else x
  if c then bar v else v

theorem flip_norm (F : Circuit n) (c i : Bool) (h : m ≤ n) (x y : Space m) :
    ‖defect (facing c i F) h (flipState c i x y) (flipState c i y x)‖ =
      ‖defect F h x y‖ := by
  have hc : ‖defect (F.map QuerySegmentsConjugate.gate) h (bar x) (bar y)‖ =
      ‖defect F h x y‖ := by
    rw [defect,InteractionLayerPrice.pad_bar,InteractionLayerPrice.pad_bar,run_bar,← bar_sub,bar_norm]
    rfl
  cases i
  · cases c
    · rfl
    · exact hc
  · change ‖run (dagger (oriented c F)) (ReachPad h (flipState c true x y)) -
      ReachPad h (flipState c true y x)‖ = _
    rw [Interlock.opposite]
    cases c
    · rfl
    · exact hc

def DirectedAction (c i : Bool) (F : Circuit n) (b K j D : ℕ) (δ : ℝ) : Prop :=
  ∃ h : nativeWidth b K j ≤ n,
    ∀ (I : Type*) (v : I → Sections b K j) (t : I → Controls b K → ℝ),
      (∀ i, Supported D (v i)) →
      (∀ i c, v i c ≠ 0 → |t i c| ≤ 1 ∧ quant b (t i c) = c.1) →
      HasSum (fun i => ‖nativeState (v i)‖^2) 1 →
      let x := fun i => nativeState (v i)
      let y := fun i => nativeState (pulse D (t i) (v i))
      let e := fun z => ‖defect F h (flipState c i (x z) (y z)) (flipState c i (y z) (x z))‖^2
      Summable e ∧ Real.sqrt (∑' z, e z) ≤ δ

universe u

theorem RealAction.facing (hr : RealAction.{u} F b K j D δ) (c i : Bool) :
    DirectedAction.{u} c i (Unified.facing c i F) b K j D δ := by
  refine ⟨hr.choose,?_⟩
  intro I v t hv ht hn x y e
  unfold e
  simp only [flip_norm]
  exact (hr.choose_spec I v t hv ht hn).1

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Port Exact Precision
section

/-! Pay both finite-clock rounding and physical defects from the same exponential budget. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open QueryPulseThreshold (threshold precision callExponent)

theorem precise (hL : QueryPulseThreshold.threshold (A+4+6) 1 r ≤ L)
    (hK : (K:ℝ) ≤ Real.exp (1*L)) (hj : (j:ℝ) ≤ Real.exp (1*L))
    (hk : 0 < K) (hd : 0 < D) :
    precisionAt A r L + roundoff (bitsAt A r L) K j D ≤ Real.exp (-A*L) := by
  have he : precisionAt A r L ≤ Real.exp (-callExponent (A+4+6) 1 r * L) :=
    Digit.charge A r L
  have hp := QueryPulseThreshold.precision hL hK hj hd he
  have hc : (1:ℝ) ≤ capBill K := by
    have h : 0 < QueryPhysical.capBill K := by unfold QueryPhysical.capBill; positivity
    exact_mod_cast (show 1 ≤ QueryPhysical.capBill K from h)
  apply le_trans _ (hp.trans (Real.exp_le_exp.mpr _))
  · unfold QueryPhysical.accuracy
    exact le_mul_of_one_le_left (by unfold precisionAt roundoff; positivity) hc
  · refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (Nat.cast_nonneg _)
    exact le_trans (by linarith : A ≤ A+4+6+1) (le_add_of_nonneg_right (Nat.cast_nonneg _))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Port Exact Calls
section

/-! Both inventories charge controlled calls to the actual tensor-power table,
including its inverse and the sparse version with inactive rows. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open HaarFinalParam (power)
open PaddedPhysical (countPower)

open Query.Wire (fan fanAccuracy fan_level height)
open OriginalAlphabet.ClockLift (Device.gates)

theorem certified_call (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : pool A r a M D L n b F) :
    ∃ z, Fan.Request.level (fan z) = L ∧ b = ClockLift.Request.capacity (fan z) ∧
      (∃ hl : 240 ≤ Fan.Request.level (fan z),
        ClockLift.Request.accurate (fanAccuracy A r) a (fan z) hl
          (ClockLift.Device.gates (fanAccuracy A r) a (fan z))) ∧
      (Visit.parts (Digit.target A r a z) (sizeCall z) 0 n b F ∨
       Visit.parts (SparseFees.fanBox A r a z) (sizeCall z) 0 n b F) := by
  have cert (z : ℕ) (hl : floorLevel A r a ≤ height z) :=
    ClockLift.Device.solved ha (Query.Wire.fanAccuracy_pos hA r) (fan z)
      (ActiveKeys.machine_ready (threshold_fan hl)).2.1
  rcases hc with ⟨z,hz,hf⟩ | ⟨z,hz,hf⟩
  · exact ⟨z,(fan_level _).trans hz.1,hf.1,⟨_,cert z (SparseFees.inputs hz).1⟩,.inr hf⟩
  · exact ⟨z,(fan_level _).trans hz.1,hf.1,⟨_,cert z (Digit.inputs hz).1⟩,.inl hf⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Actual
section

/-! Combine the Gaussian circuit, the two slot implementations and the
upper-layer bill. The only pending circuit layout in `ReadyBank` is
`InteractionLayerPrice.Active` for nonzero pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (machineSize closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSize floorLevel HaarFinalParam.bits
open QuerySegmentsSession (ReadyBank ready_bank)

def growthRate : ℝ := power countPower

theorem growth_one : 1 ≤ growthRate := by
  have h : 1 ≤ power countPower := by unfold power; omega
  unfold growthRate
  exact_mod_cast h

theorem ready_supply (hA : 0 ≤ A) (r : ℕ) :
    ∃ V G R, Published A r growthRate V G R (pool A r growthRate) ∧
      ReadyBank A r growthRate V G R (pool A r growthRate) := by
  obtain ⟨V,G,R,hs⟩ := gaussian_supply hA r (a:=growthRate) le_rfl
  exact ⟨V,G,R,hs,ready_bank hA growth_one hs⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Port Exact Installed
section

/-! The real slot fields used by the parallel length-layer development. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.LayerEquipment
open Model Model.Generation EffectiveLibraryBits
open QueryPhysical QueryPulseThreshold OriginalAlphabet
open NandCompiler (join ket)

open scoped Classical
attribute [local instance] QueryPhysical.finiteBits

def Printed (U : ℕ → Σ n, Circuit n) : Prop :=
  Fast (fun z => (U z).1) ∧
  Uniform SmallEraseTM.parameters _ (fun z => (U z).2) ∧
  Uniform SmallEraseTM.parameters _ (fun z => dagger (U z).2)

/-- 主机按时间、符号、左右掩码、左右词的顺序给出单槽。 -/
def Slot (v : Σ n, Circuit n) (lib : Library) (q K j D G : ℕ) (δ : ℝ) : Prop :=
  let n := (2*q+4+(1+(K+K)*1))+(K+K)*Nat.clog 2 j
  let state₀ : Sections q K j → Space n := fun x =>
    ∑ z : Controls q K × Tableaux.Word (K+K) j,
      let c := z.1
      let masks := (GridTensorCore.read (Hot.rows (K+K) 1)).symm
        (fun i => BitCircuit.code (join c.2.2.1 c.2.2.2 i))
      let letters := (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm
        (fun i => BitCircuit.code (z.2 i))
      x c z.2 • ket (join (join (BitCircuit.code c.1) (join (BitCircuit.code c.2.1) masks)) letters)
  v.1 ≤ K*G ∧
  (∃ g ≤ K*G, ∃ l : List ℕ, Billed lib v.2 g l ∧ Billed lib (dagger v.2) g l ∧
    squares l ≤ K*G ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G) ∧
  ∃ h : n ≤ v.1, ∀ x : Sections q K j, Supported D x →
    let a := state₀ x
    let b := state₀ (pulse D digital x)
    ‖run v.2 (ReachPad h a) - ReachPad h b‖ ≤ δ*‖a‖ ∧
    ‖run (dagger v.2) (ReachPad h b) - ReachPad h a‖ ≤ δ*‖b‖

/-- 只固定相对精度指数 1 和时间幂 10。R 可随设备负载增大。 -/
def Installed (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D G R : ℕ) (δ : ℝ) : Prop :=
  let q := callBits N ((1:ℝ)+4+6) 1 10
  QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ N ∧
  δ ≤ Real.exp (-callExponent ((1:ℝ)+4+6) 1 10 * N) ∧
  (∀ d, 0 < d → d ≤ D → QuerySegmentsBank.Bank lib q M d D G R δ) ∧
  ∀ K j, 0 < K → K ≤ M → 0 < j → j ≤ D →
    Slot (V (Nat.pair (GridPrinter.Request.key (0,0,K,D,N-1)) j)) lib q K j D G δ

open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeStep_iff)

theorem slot_of_record {lib : Library} {n b K j D G : ℕ} {F : Circuit n} {δ : ℝ} {l : List ℕ}
    (hr : recorded lib F b K j D G δ l) :
    Slot ⟨n,F⟩ lib b K j D G δ := by
  obtain ⟨⟨h,he⟩,hw,⟨g,hg,hf,hi⟩,hs,hm⟩ := hr
  refine ⟨hw,⟨g,hg,l,hf,hi,hs,hm⟩,h,?_⟩
  intro x hx
  exact he (nativeState x) (nativeState (pulse D digital x))
    (nativeStep_iff.mpr ⟨x,hx,rfl,rfl⟩)

theorem installed {a : ℝ} {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ}
    {N M D u : ℕ}
    (hp : Published 1 10 a V G R (pool 1 10 a))
    (hl : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ N)
    (hr : Range 1 10 a N M D) (hM : 0 < M) (hu : 1 ≤ u) (hm : M ≤ D*u) :
    Installed V (pool 1 10 a M D N) N M D (G.eval N) (u^3 * R.eval N) (precisionAt 1 10 N) := by
  obtain ⟨he,hb,hc⟩ := hp.banks hr hM hu hm
  refine ⟨hl,he,hb,?_⟩
  intro K j hk hm' _ hj
  exact slot_of_record (hc K j hk hm' hj).1

end FourierSchur.LayerEquipment

end
end

-- Pulse Slot Wire Final Call
section

/-! Every charge is an actual controlled matrix-register tensor power, or its
adjoint, up to a wire embedding. The word has capacity b², the input
Hamiltonian is retained, and the device error includes its blank bank. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model OriginalAlphabet QueryPhysical
open DigitalPulse.Edge
open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open Query.Wire (fan fanAccuracy)
variable {n b m d M D L r : ℕ} {F : Circuit n} {T : Circuit m} {A a ε δ : ℝ}

/-- One physical call under a retained control, in either direction.
`Valid` tests all normalized joint amplitudes on the Hermitian promise
via `Guard.Solves` and `TensorCall.exactInput`, `TensorCall.exactOutput`. -/
def TensorOccurrence (b d : ℕ) (F : Circuit n) (δ : ℝ) : Prop :=
  ∃ hb : 2 ≤ b, ∃ w : ℕ, ∃ U : Circuit w, ∃ W : Circuit (w+1),
    Valid hb d U δ ∧ PulseSparsePlace.Controls U W ∧ W.length ≤ 22*U.length ∧
      (Visit.Block W F 0 ∨ Visit.Block (dagger W) F 0)

theorem occurrence_of_trigger {hb : 2 ≤ b} (ht : Valid hb d T ε) (he : 2*ε ≤ δ)
    (hc : Visit.parts (Echo.Local.trigger T) b 0 n b F) :
    TensorOccurrence b d F δ := by
  obtain ⟨h,hr⟩ := ht
  refine ⟨hb,m+m,Echo.twin T,Echo.Local.trigger T,?_,Echo.Local.controls T,?_,hc.2⟩
  · refine ⟨h.trans (Nat.le_add_right m m),fun x => ?_⟩
    exact (Echo.physical_solves (h:=h) (C:=T) hr x).trans he
  · exact (Echo.Local.trigger_cost T).trans (Nat.mul_le_mul_right _ (by decide : 15 ≤ 22))

theorem occurrence_bound (hL : 240 ≤ L) (q : ℝ) :
    8 * Real.exp (-(q+1)*L) ≤ Real.exp (-q*L) := by
  have h : 8 ≤ Real.exp (L:ℝ) := by
    have hh : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith [Real.add_one_le_exp (L:ℝ)]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add]
    congr 1
    ring)

def tensorRate (A : ℝ) (r : ℕ) (a : ℝ) :=
  ClockLift.Request.rate (fanAccuracy A r) a + callFactor a + 2

def tensorDepth (A : ℝ) (r : ℕ) (a : ℝ) (L : ℕ) :=
  DigitalPulse.Arithmetic.digits (ClockLift.Request.rate (fanAccuracy A r) a) (callFactor a) L

theorem tensor_occurrence (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : pool A r a M D L n b F) :
    TensorOccurrence b (tensorDepth A r a L) F (Real.exp (-tensorRate A r a * L)) := by
  obtain ⟨z,hz,hb,⟨hl,hs⟩,hv⟩ := certified_call hA ha hc
  subst b
  let B := fanAccuracy A r
  let y := fan z
  have hL : 240 ≤ L := hl.trans_eq hz
  let err := ClockLift.Request.allowance B a y
  have hε : 8*err ≤ Real.exp (-tensorRate A r a*L) := by
    have he : err = Real.exp (-(tensorRate A r a+1)*L) := by
      unfold err ClockLift.Request.allowance tensorRate
      rw [show Fan.Request.level y = L from hz]
      unfold B
      congr 1
      ring
    rw [he]
    exact occurrence_bound hL _
  have hpos : 0 < err := Real.exp_pos _
  have ht : Valid (ClockLift.Device.cap y) (Fan.Request.depth B a y)
      (ClockLift.Device.gates B a y) err := by
    obtain ⟨hw,C,hC,he⟩ := hs
    rw [← show _ = ClockLift.Device.gates B a y from he]
    exact Dispatch.Coordinate.Inline.encode _ hC
  have hd : tensorDepth A r a L = Fan.Request.depth B a y := by
    rw [← ClockLift.Request.digit_count,show Fan.Request.level y = L from hz]
    rfl
  rw [hd]
  rcases hv with hf|hf
  · exact occurrence_of_trigger ht (by linarith) hf
  · have ht' := Directory.Connect.Clock.Idle.valid (ClockLift.Device.cap y)
      (Deploy.room (ClockLift.Device.cap y) (Fan.Request.depth B a y))
      (ClockLift.Device.gates B a y) ht
    exact occurrence_of_trigger ht' (by linarith) hf

theorem tensor_calls (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r : ℕ) :
    ∃ (A' : ℝ) (s : ℕ), 0 < A' ∧ ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ,
      Deploy.fractionAt d + 3 ≤ s*L ∧ ∀ M D n b (F : Circuit n), pool A r a M D L n b F →
        TensorOccurrence b d F (Real.exp (-A'*L)) := by
  let q := ClockLift.Request.rate (fanAccuracy A r) a
  let c := callFactor a
  let κ := (q+2+4*c+2)/Real.log 2 + 4
  have hq : 0 < q := ClockLift.Request.rate_pos ha (Query.Wire.fanAccuracy_pos hA r)
  have hc : 2 ≤ c := callFactor_two ha
  refine ⟨tensorRate A r a,7*⌈κ⌉₊,?_,?_⟩
  · change 0 < q + c + 2
    linarith
  intro L hL
  refine ⟨tensorDepth A r a L,?_,fun _ _ _ _ _ h => tensor_occurrence hA ha h⟩
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd : ((tensorDepth A r a L + 3:ℕ):ℝ) ≤ κ*L :=
    DigitalPulse.precision_upper (show 0 < q+2 by linarith) (show 0 < c by linarith) hL'
  have hs : tensorDepth A r a L + 3 ≤ ⌈κ⌉₊ * L := by
    exact_mod_cast hd.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil κ) (Nat.cast_nonneg _))
  rw [Nat.mul_assoc]
  unfold Deploy.fractionAt DigitalPulse.Arithmetic.work ticks
  omega

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Directions
section

/-! The same slot family can be issued in any of the four orientations
required by the phase program. The printed circuit and its bill still
have the original widths, precision and call list. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWidth nativeState)
open OriginalAlphabet
open PulseCompact (defect)
open ElementaryFixed (quant)
open QuerySegmentsConjugate (bar run_bar bar_sub bar_norm)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*} {lib : Library}
open EffectiveLibraryBits
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {t : ℕ}
variable {pool₀ : ℕ → ℕ → ℕ → Library}

theorem Published.directed (hp : Published A r a V G R pool₀)
    {H S D₀ J : ℕ → ℕ} {c i : ℕ → Bool}
    (hh : Fast H) (hs : Fast S) (hd : Fast D₀) (hj : Fast J) (hc : Fast c) (hi : Fast i) :
    Generated (fun z =>
      let v := V (request (H z) (S z) (D₀ z) (J z))
      ⟨v.1,facing (c z) (i z) v.2⟩) :=
  (hp.for_requests hh hs hd hj).facing hc hi

universe u

theorem Wide.orient (h : Wide V pool₀ A r a G R L t) (hd : 0 < D)
    (hD : (D:ℝ) ≤ Real.exp L) (hM : (M:ℝ) ≤ Real.exp L)
    (hk : 0 < K) (hm : K ≤ M) (hj : j ≤ D) (c i : Bool) :
    let z := request L K D j
    let U := facing c i (V z).2
    let qs := callsAt A r a z
    let lib := Extended (pool₀ M D L)
    let B := K * G.eval L
    (V z).1 ≤ B ∧ U.length = (V z).2.length ∧
    (∃ g ≤ B, Billed lib U g qs ∧ Billed lib (dagger U) g qs) ∧
    squares qs ≤ B ∧ (∀ b ∈ qs, (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G.eval L) ∧
    DirectedAction.{u} c i U (bitsAt A r L) K j D (Real.exp (-A*L)) := by
  have hp := h.2.2.2.2 M D hd hD hM
  have hr := hp.records K j hk hm hj
  unfold Receipt recorded at hr
  obtain ⟨he,hw,⟨g,hg,hf,_⟩,hs,hb⟩ := hr
  have hf' := facing_calls hf c i
  have hi := hf'.dagger
  simp only [callsAt,List.reverse_replicate] at hi
  have hK : (K:ℝ) ≤ Real.exp (1*L) := by
    rw [one_mul]
    exact (Nat.cast_le.mpr hm).trans hM
  have hj' : (j:ℝ) ≤ Real.exp (1*L) := by
    rw [one_mul]
    exact (Nat.cast_le.mpr hj).trans hD
  have hv := real_reference.{u} he hd (Real.exp_pos _).le (precise h.1 hK hj' hk hd)
  exact ⟨hw,facing_length c i _,⟨g,hg,hf',hi⟩,hs,hb,hv.facing c i⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Physical Supply
section

/-! A single printed installation for all the capacities used by the Hecke
layers. Both the wire-level interface and the physical call certificates
refer to the same program. Only the expanded device rate carries the ratio. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6400
noncomputable section

namespace FourierSchur.LayerEquipment
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open EffectiveLibraryBits
open scoped Real

theorem installation :
    ∃ (V : ℕ → Σ n, Circuit n) (G R : Polynomial ℕ) (A' : ℝ) (s N₀ e : ℕ),
      Printed V ∧ 0 < A' ∧ 2 ≤ e ∧
      (∀ H X Y J : ℕ → ℕ, Fast H → Fast X → Fast Y → Fast J →
        Printed (fun i => V (request (H i) (X i) (Y i) (J i)))) ∧
      ∀ N ≥ N₀, G.eval N ≤ N^e ∧ R.eval N ≤ N^e ∧
      ∃ d, Deploy.fractionAt d + 3 ≤ s*N ∧
      ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        let lib := pool 1 10 growthRate M D N
        let rate := ratio M D ^ 3 * R.eval N
        Installed V lib N M D (G.eval N) rate (precisionAt 1 10 N) ∧
        (∀ n b (F : Circuit n), lib n b F → TensorOccurrence b d F (Real.exp (-A'*N))) ∧
        (∀ K j : ℕ, 0 < K → K ≤ M → 0 < j → j ≤ D →
          let U := V (request N K D j)
          Receipt lib U 1 10 growthRate N K j D G ∧
          U.1 + U.2.length + (dagger U.2).length ≤
            K * (ratio M D ^ 3 * (G+2*(G+G*R)).eval N)) := by
  obtain ⟨V,G,R,hp,_⟩ := ready_supply (A:=1) zero_le_one 10
  obtain ⟨l,t,hw⟩ := hp.wide growth_one
  obtain ⟨A',s,ha,ht⟩ := tensor_calls (A:=1) (a:=growthRate) zero_le_one le_rfl 10
  refine ⟨V,G,R,A',s,max l 1,t,hp.generated,ha,(hw l le_rfl).2.1,?_,?_⟩
  · intro H X Y J hH hX hY hJ
    exact hp.for_requests hH hX hY hJ
  intro N hN
  obtain ⟨hl,h1⟩ := max_le_iff.mp hN
  obtain ⟨hT,_,hg,hr,hc⟩ := hw N hl
  obtain ⟨d,hs,hd⟩ := ht N h1
  refine ⟨hg,hr,d,hs,?_⟩
  intro M D hM hD hm hD' lib rate
  have cert := hc M D hD hD' hm
  have pos := ratio_pos M D
  have room := ratio_room M hD
  refine ⟨?_,hd M D,?_⟩
  · refine ⟨hT,charge 1 10 N,fun _ hb hb' => cert.bank hM pos room hb hb',?_⟩
    intro K j hk hk' _ hj
    exact slot_of_record (cert.records K j hk hk' hj)
  intro K j hk hk' _ hj U
  exact ⟨cert.records K j hk hk' hj,cert.total pos room hk hk' hj⟩

end FourierSchur.LayerEquipment

end
end

-- Pulse Slot Bank Join Placed
section

/-! Physical placement after the choice of orientation. The caller only
supplies the address of an active wire as a function of its binary index.
The unselected wires may be arbitrarily entangled with the input. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWidth nativeState)
open OriginalAlphabet
open PulseCompact (defect)
open ElementaryFixed (quant)
open QuerySegmentsConjugate (bar run_bar bar_sub bar_norm)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*} {lib : Library}
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (binary_k uniform_place)
open Control (place place_run place_length)

theorem Generated.place {V : ℕ → Σ n, Circuit n} {W T : ℕ → ℕ}
    (hv : Generated V) (hw : Fast W) (e : ∀ z, Layout (W z) (V z).1 (T z))
    (f : ℕ → ℕ → ℕ) (hf : Fast (fun z : ℕ × ℕ => f z.1 z.2))
    (he : ∀ z j, (e z (.inl j)).val = f z j.val) :
    Generated (fun z => ⟨W z,Control.place (e z) (V z).2⟩) := by
  have hk := binary_k (fun z => (V z).2)
  have h := uniform_place hv.2.1 e id f hf he
    ((TMPlaceCore.fast_unsigned.comp hw).apply (u:=Prod.fst) hk) hk
  exact ⟨hw,h,TMAdjoint.uniform_dagger h⟩

theorem facing_placement {q : ℕ} (e : Layout m n q) (c i : Bool)
    {g z : ℕ} (h : Billed lib F g (callsAt A r a z)) :
    let U := place e (facing c i F)
    U.length = F.length ∧ Billed (Extended lib) U g (callsAt A r a z) ∧
      Billed (Extended lib) (dagger U) g (callsAt A r a z) := by
  have hf := (facing_calls h c i).place e
  exact ⟨(place_length _ _).trans (facing_length c i F),hf,
    by simpa only [callsAt,List.reverse_replicate] using hf.dagger⟩

theorem DirectedAction.lift {q : ℕ} (e : Layout m n q) {c i : Bool}
    (h : DirectedAction.{0} c i F b K j D δ)
    (v : Bits q → Sections b K j) (t : Bits q → Controls b K → ℝ)
    (hv : ∀ u, Supported D (v u))
    (ht : ∀ u s, v u s ≠ 0 → |t u s| ≤ 1 ∧ quant b (t u s) = s.1)
    (hn : HasSum (fun u => ‖nativeState (v u)‖^2) 1)
    (φ ψ : Space m)
    (hφ : ∀ u, split e φ u = ReachPad h.choose (flipState c i
      (nativeState (v u)) (nativeState (pulse D (t u) (v u)))))
    (hψ : ∀ u, split e ψ u = ReachPad h.choose (flipState c i
      (nativeState (pulse D (t u) (v u))) (nativeState (v u)))) :
    ‖run (place e F) φ - ψ‖ ≤ δ ∧ ‖run (dagger (place e F)) ψ - φ‖ ≤ δ := by
  rw [Interlock.opposite]
  apply and_self_iff.mpr
  have hs := (h.choose_spec (Bits q) v t hv ht hn).2
  rw [tsum_fintype] at hs
  rw [← (split e).norm_map,map_sub,← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply,place_run,hφ,hψ]
  exact hs

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Control Rest
section

/-! The entire printed circuit fixes the all-zero state up to the
single-slot error. In particular it may be used on an auxiliary copy. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}
open Query.Wire (nativeWorks)

def Rest (F : Circuit n) (δ : ℝ) :=
  ‖run F (ket (zeros n)) - ket (zeros n)‖ ≤ δ

theorem rest_named (e : Equiv.Perm (Fin n)) (h : Rest (relabel e F) δ) : Rest F δ := by
  have hz : transport e (ket (zeros n)) = ket (zeros n) := transport_ket _ _
  unfold Rest at h
  rw [← hz,run_relabel,← map_sub,LinearIsometryEquiv.norm_map] at h
  exact h

theorem clear (n m : ℕ) : Model.clean n m (ket (zeros n)) = ket (zeros (n+m)) := by
  rw [← ReachPad_add,ReachPad_ket]
  congr 1
  funext i
  simp [zeros]

theorem rest_logical (hD : 0 < D) (hj : 0 < j) (h : Query.Wire.implements F b K j D δ) :
    Rest F (δ+roundoff b K j D) := by
  obtain ⟨hp,he⟩ := h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hp
  have hz := InteractionLayerLayout.idle_ideal b K D hj 1
  simp only [one_smul] at hz
  have h' := ideal_time (m:=m) hD (show Query.Wire.implements F b K j D δ from ⟨hp,he⟩)
    _ _ hz
  have hn : ‖ket (zeros (wiresCount b K j))‖ = 1 := by simp [ket]
  rw [clear,hn,mul_one] at h'
  exact h'

theorem rest_native (hD : 0 < D) (hj : 0 < j) (h : nativeWorks F b K j D δ) :
    Rest F (δ+roundoff b K j D) :=
  rest_named _ (rest_logical hD hj h.as_logical)

theorem Rest.inverse (h : Rest F δ) : Rest (dagger F) δ := by
  unfold Rest
  rw [Interlock.opposite]
  exact h

theorem Rest.facing (h : Rest F δ) (c i : Bool) : Rest (Unified.facing c i F) δ := by
  have hc : Rest (oriented c F) δ := by
    cases c
    · exact h
    · unfold Rest
      rw [oriented,if_pos rfl,← bar_basis (zeros n),QuerySegmentsConjugate.run_bar,
        ← QuerySegmentsConjugate.bar_sub,QuerySegmentsConjugate.bar_norm]
      exact h
  cases i
  · exact hc
  · exact hc.inverse

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Arm
section

/-! A coherent control on a whole slot instead of controlling individual
gates. Padding by one wire makes the exchange layout total on all binary
requests, including those decoded to an empty device. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}
open GridPrinter (fadd)
open GridFlagAux (turn)

abbrev width (n : ℕ) := (n+1)+(n+1)+1

def grow (F : Circuit n) := place (flat n 1) F

def arm (F : Circuit n) : Circuit (width n) :=
  Echo.device (Nat.succ_pos n) (grow F)

theorem arm_length (F : Circuit n) : (arm F).length = 2*F.length + 14*(n+1) := by
  rw [arm,Echo.device_length,grow,place_length]

theorem arm_uniform {W : ℕ → ℕ} {U : ∀ z, Circuit (W z)}
    (hw : Fast W) (h : Uniform parameters W U) :
    Uniform parameters (fun z => width (W z)) (fun z => arm (U z)) := by
  have hp := fadd hw (fast_const 1)
  exact Echo.uniform_device hp (fun _ => Nat.succ_pos _)
    (SmallEraseTM.uniform_flat h (fun _ => 1) hp)

theorem arm_generated {V : ℕ → Σ n, Circuit n} (h : Generated V) :
    Generated (fun z => ⟨width (V z).1,arm (V z).2⟩) := by
  have hw := fadd h.1 (fast_const 1)
  have hu := arm_uniform h.1 h.2.1
  exact ⟨fadd (fadd hw hw) (fast_const 1),hu,TMAdjoint.uniform_dagger hu⟩

theorem device_bill (hn : 0 < n) {q : List ℕ} (h : Billed (Extended lib) F g q) :
    Billed (Extended lib) (Echo.device hn F) (2*g + 14*n) (q.reverse ++ q) := by
  let e := turn (flat n n)
  let f := flat (n+n) 1
  have hi := (h.dagger.place e).place f
  have hf := (h.place e).place f
  have hs := Billed.gates (lib:=Extended lib) (Echo.exchange hn)
  have hu := ((hi.seq hs).seq hf).seq hs
  rw [Echo.exchange_length,List.append_nil,List.append_nil] at hu
  exact (show g + 7*n + g + 7*n = 2*g + 14*n by omega) ▸ hu

theorem arm_bill {q : List ℕ} (h : Billed (Extended lib) F g q) :
    Billed (Extended lib) (arm F) (2*g + 14*(n+1)) (q.reverse ++ q) :=
  device_bill (Nat.succ_pos n) (h.place (flat n 1))

theorem arm_bill_inverse {q : List ℕ} (h : Billed (Extended lib) F g q) :
    Billed (Extended lib) (dagger (arm F)) (2*g + 14*(n+1)) (q.reverse ++ q) := by
  simpa only [List.reverse_append,List.reverse_reverse] using (arm_bill h).dagger

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Active
section

/-! The spare accounts for one extra copy of the vacuum error.
On the inactive branch the sequence is exactly the identity on the
whole Hilbert space, including the data, spare, and their correlations. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}

def double (x : Space n) : Space ((n+1)+(n+1)) :=
  Model.clean _ (n+1) (Model.clean n 1 x)

theorem flat_clean (F : Circuit n) (m : ℕ) (x : Space n) :
    run (place (flat n m) F) (Model.clean n m x) = Model.clean n m (run F x) :=
  CountLayout.active (flat n m) F x

theorem Rest.grow (h : Rest F δ) : Rest (Switch.grow F) δ := by
  unfold Rest Switch.grow
  rw [← clear n 1,flat_clean,← map_sub,LinearIsometry.norm_map]
  exact h

theorem twin_error (h : Rest F δ) {x y : Space n} (hx : ‖run F x - y‖ ≤ ε) :
    ‖run (Echo.twin (grow F)) (double x) - double y‖ ≤ ‖x‖ * δ + ε := by
  let C := grow F
  let W := place (flat (n+1) (n+1)) C
  rw [Echo.twin,run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run W (double x)) _).trans ?_
  change ‖run W _ - run W _‖ + ‖run W _ - double y‖ ≤ _
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  refine add_le_add ?_ ?_
  · unfold double
    rw [Echo.spare_error,LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_left h.grow.inverse (norm_nonneg _)
  · unfold W C grow double
    rw [flat_clean,flat_clean,← map_sub,LinearIsometry.norm_map,
      ← map_sub,LinearIsometry.norm_map]
    exact hx

def branch (φ : Space (width n)) (v : Bits 1) :=
  split (flat ((n+1)+(n+1)) 1) φ v

theorem off (F : Circuit n) (φ : Space (width n)) (v : Bits 1) (hv : v 0 = false) :
    branch (run (arm F) φ) v = branch φ v := by
  unfold branch arm
  rw [Echo.controls,hv,if_neg Bool.false_ne_true]

theorem on (F : Circuit n) (φ : Space (width n)) :
    branch (run (arm F) φ) (fun _ => true) =
      run (Echo.twin (grow F)) (branch φ (fun _ => true)) := by
  unfold branch arm
  rw [Echo.controls,if_pos rfl]

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Error
section

/-! A single norm bound for arbitrary superpositions of the inactive
and active inputs, also for the inverse on their ideal outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}

theorem residual (F : Circuit n) {φ ψ : Space (width n)}
    (h₀ : ∀ v : Bits 1, v 0 = false → branch φ v = branch ψ v) :
    ‖run (arm F) φ - ψ‖ =
      ‖run (Echo.twin (grow F)) (branch φ (fun _ => true)) -
        branch ψ (fun _ => true)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (split (flat ((n+1)+(n+1)) 1)).norm_map (run (arm F) φ - ψ),map_sub,
    PiLp.norm_sq_eq_of_L2,Finset.sum_eq_single (fun _ => true)]
  · rw [PiLp.sub_apply,← on F φ]
    rfl
  · intro v _ hv
    have hv' : v 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      apply hv
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    rw [PiLp.sub_apply]
    change ‖branch (run (arm F) φ) v - branch ψ v‖^2 = 0
    rw [off _ _ _ hv',h₀ v hv',sub_self,norm_zero]
    norm_num
  · simp

theorem controlled (hv : Rest F δ) {x y : Space n}
    (h : ‖run F x - y‖ ≤ ε) {φ ψ : Space (width n)}
    (h₀ : ∀ v : Bits 1, v 0 = false → branch φ v = branch ψ v)
    (hx : branch φ (fun _ => true) = double x)
    (hy : branch ψ (fun _ => true) = double y) :
    ‖run (arm F) φ - ψ‖ ≤ ‖x‖*δ+ε ∧ ‖run (dagger (arm F)) ψ - φ‖ ≤ ‖x‖*δ+ε := by
  rw [Interlock.opposite,and_self_iff,residual F h₀,hx,hy]
  exact twin_error hv h

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Step
section

/-! Real-time evolution on the selected component. The inactive component
can be an arbitrary state. The error scales with the norm of the full input. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}
open Query.Wire (nativeWidth nativeState nativeWorks native_norm)
open PulseCompact (defect)
open QuerySegmentsConjugate (bar_norm)
open ElementaryFixed (quant)
attribute [local instance 9000] HaarLoops.space_complete

theorem branch_bound (φ : Space (width n)) (v : Bits 1) :
    ‖branch φ v‖ ≤ ‖φ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  conv_rhs => rw [← (split (flat ((n+1)+(n+1)) 1)).norm_map φ,PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (f:=fun u => ‖branch φ u‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ v)

theorem flip_length (c i : Bool) (v : Sections b K j) (t : Controls b K → ℝ) :
    ‖flipState c i (nativeState v) (nativeState (pulse D t v))‖ = ‖nativeState v‖ := by
  have h : ‖nativeState (pulse D t v)‖ = ‖nativeState v‖ := by
    rw [native_norm,native_norm,state_pulse]
  cases c <;> cases i <;> simp only [flipState,if_true,Bool.false_eq_true,if_false,bar_norm,h]

def Pair (c i : Bool) (b K j D : ℕ) (h : nativeWidth b K j ≤ n)
    (φ ψ : Space (width n)) : Prop :=
  (∀ v : Bits 1, v 0 = false → branch φ v = branch ψ v) ∧
  ∃ (v : Sections b K j) (t : Controls b K → ℝ),
    Supported D v ∧ (∀ s, v s ≠ 0 → |t s| ≤ 1 ∧ quant b (t s) = s.1) ∧
    let x := nativeState v
    let y := nativeState (pulse D t v)
    branch φ (fun _ => true) = double (ReachPad h (flipState c i x y)) ∧
    branch ψ (fun _ => true) = double (ReachPad h (flipState c i y x))

theorem one_step (hw : nativeWorks F b K j D δ) (hD : 0 < D) (hj : 0 < j)
    (c i : Bool) (h : nativeWidth b K j ≤ n) (φ ψ : Space (width n))
    (hp : Pair c i b K j D h φ ψ) (he : δ + roundoff b K j D ≤ ε) (he₀ : 0 ≤ ε) :
    ‖run (arm (facing c i F)) φ - ψ‖ ≤ ‖φ‖*(2*ε) ∧
    ‖run (dagger (arm (facing c i F))) ψ - φ‖ ≤ ‖φ‖*(2*ε) := by
  obtain ⟨h₀,v,t,hv,ht,hφ,hψ⟩ := hp
  have he₁ := real_time hw hD h t v hv ht
  dsimp only at he₁
  rw [← flip_norm F c i] at he₁
  have hu := controlled ((rest_native hD hj hw).facing c i) he₁ h₀ hφ hψ
  have hb := branch_bound φ (fun _ => true)
  rw [hφ,double,LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map,
    flip_length] at hb
  rw [LinearIsometry.norm_map,flip_length] at hu
  have hsum := (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hb he₀)
  rw [two_mul,mul_add]
  exact ⟨hu.1.trans (add_le_add hsum hsum),hu.2.trans (add_le_add hsum hsum)⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Cert
section

/-! Both directions of one explicitly printed controlled slot. The call
list in the adjoint is the same palindrome. The estimates are independent
of the size of the reference Hilbert space. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}
open Query.Wire (nativeWidth nativeState nativeWorks native_norm)
open PulseCompact (defect)
open QuerySegmentsConjugate (bar_norm)
open ElementaryFixed (quant)
attribute [local instance 9000] HaarLoops.space_complete
universe u

def Correct (F : Circuit (width n)) (c i : Bool) (b K j D : ℕ) (ε : ℝ) : Prop :=
  ∃ h : nativeWidth b K j ≤ n,
    ∀ (I : Type u) (φ ψ : I → Space (width n)),
      (∀ z, Pair c i b K j D h (φ z) (ψ z)) → HasSum (fun z => ‖φ z‖^2) 1 →
      let e := fun z => ‖run F (φ z) - ψ z‖^2
      let d := fun z => ‖run (dagger F) (ψ z) - φ z‖^2
      (Summable e ∧ Real.sqrt (∑' z, e z) ≤ ε) ∧
      (Summable d ∧ Real.sqrt (∑' z, d z) ≤ ε)

theorem reference (hw : nativeWorks F b K j D δ) (hD : 0 < D) (hj : 0 < j) (c i : Bool)
    (he : δ + roundoff b K j D ≤ ε) (he₀ : 0 ≤ ε) :
    Correct.{u} (arm (facing c i F)) c i b K j D (2*ε) := by
  refine ⟨hw.choose,?_⟩
  intro I φ ψ hp hn
  exact ActiveKeys.by_reference _ φ ψ (fun z => ‖φ z‖) (2*ε) (by positivity) hn
    (fun z => one_step hw hD hj c i hw.choose _ _ (hp z) he he₀)

def Controlled (lib : Library) (F : Circuit (width n)) (c i : Bool)
    (b K j D H : ℕ) (ε : ℝ) (qs : List ℕ) : Prop :=
  width n ≤ 3+2*(K*H) ∧
  (∃ g ≤ 14+16*(K*H), Billed (Extended lib) F g qs ∧ Billed (Extended lib) (dagger F) g qs) ∧
  squares qs ≤ 2*(K*H) ∧ (∀ s ∈ qs, (s:ℝ) ≤ max 1 ((K:ℝ)/D)*H) ∧
  Correct.{u} F c i b K j D (2*ε)

theorem issue {qs : List ℕ} {H : ℕ} (h : recorded lib F b K j D H δ qs)
    (hD : 0 < D) (hj : 0 < j) (c i : Bool)
    (he : δ + roundoff b K j D ≤ ε) (he₀ : 0 ≤ ε) :
    let l := if i then qs.reverse else qs
    Controlled.{u} lib (arm (facing c i F)) c i b K j D H ε (l.reverse ++ l) := by
  intro l
  obtain ⟨hw,hn,⟨g,hg,hf,_⟩,hs,hb⟩ := h
  have hf' : Billed (Extended lib) (facing c i F) g l := facing_bill hf c i
  refine ⟨by unfold width; omega,⟨_,by omega,arm_bill hf',arm_bill_inverse hf'⟩,?_,?_,
    reference hw hD hj c i he he₀⟩
  · rw [squares_append]
    have h₀ (l : List ℕ) : squares l.reverse = squares l := by simp [squares]
    have h₁ : squares l = squares qs := by unfold l; split; exact h₀ _; rfl
    rw [h₀,h₁,two_mul]
    exact Nat.add_le_add hs hs
  · intro s h
    exact hb s (by cases i <;> simpa [l] using h)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Supply
section

/-! A uniform quantum control for every orientation of the actual native
bank. Control uses two ordinary tensor transcripts and fourteen extra
primitive gates per wire in the padded bank. No new library is required. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}
open Query.Wire (nativeWidth nativeState nativeWorks native_norm)
open PulseCompact (defect)
open QuerySegmentsConjugate (bar_norm)
open ElementaryFixed (quant)
attribute [local instance 9000] HaarLoops.space_complete
universe u

def choice (V : ℕ → Σ n, Circuit n) (c i : Bool) (z : ℕ) : Σ n, Circuit n :=
  ⟨width (V z).1,arm (facing c i (V z).2)⟩

def journal (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  callsAt A r a z ++ callsAt A r a z

theorem supply (hA : 0 ≤ A) (r : ℕ) :
    ∃ V G R, Published A r growthRate V G R (pool A r growthRate) ∧
    (∀ {H S D₀ J : ℕ → ℕ} {c i : ℕ → Bool},
      Fast H → Fast S → Fast D₀ → Fast J → Fast c → Fast i →
      Generated (fun z => choice V (c z) (i z) (request (H z) (S z) (D₀ z) (J z)))) ∧
    ∃ l₀ t : ℕ, ∀ L ≥ l₀, G.eval L ≤ L^t ∧ R.eval L ≤ L^t ∧
    ∀ M D : ℕ, (D:ℝ) ≤ Real.exp L → (M:ℝ) ≤ Real.exp L →
    ∀ K j : ℕ, 0 < K → K ≤ M → 0 < j → j ≤ D → ∀ c i : Bool,
      let z := request L K D j
      let U := arm (facing c i (V z).2)
      let lib := pool A r growthRate M D L
      U.length = 2*(V z).2.length + 14*((V z).1+1) ∧
      Controlled.{u} lib U c i (bitsAt A r L) K j D (G.eval L) (Real.exp (-A*L))
        (journal A r growthRate z) := by
  obtain ⟨V,G,R,hp,_⟩ := ready_supply hA r
  obtain ⟨l₀,t,hr⟩ := hp.wide growth_one
  refine ⟨V,G,R,hp,?_,l₀,t,?_⟩
  · intro H S D₀ J c i hH hS hD hJ hc hi
    exact arm_generated (hp.directed hH hS hD hJ hc hi)
  intro L hl
  obtain ⟨hT,_,hG,hR,hc⟩ := hr L hl
  refine ⟨hG,hR,?_⟩
  intro M D hD hM K j hk hm hj hjd c i z U lib
  have hd := hj.trans_le hjd
  have he := precise (A:=A) (r:=r) hT
    (by rw [one_mul]; exact (Nat.cast_le.mpr hm).trans hM)
    (by rw [one_mul]; exact (Nat.cast_le.mpr hjd).trans hD) hk hd
  refine ⟨by rw [show U = arm _ from rfl,arm_length,facing_length],?_⟩
  have hrec := (hc M D hd hD hM).records K j hk hm hjd
  unfold Receipt at hrec
  have h := issue.{u} hrec hd hj c i he (Real.exp_pos _).le
  simpa only [journal,callsAt,List.reverse_replicate,ite_self] using h

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Installed
section

/-! The binary slot interface is enough to control a request at its
published precision. Record the two slot occurrences on top of the
more detailed tensor call ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}
open Query.Wire (nativeWidth nativeState nativeWorks native_norm)
open PulseCompact (defect)
open QuerySegmentsConjugate (bar_norm)
open ElementaryFixed (quant)
attribute [local instance 9000] HaarLoops.space_complete
open Query.Wire (nativeStep_iff)
open LayerEquipment (Slot Printed Installed)
variable {G R d : ℕ} {V : ℕ → Σ n, Circuit n}
universe u

theorem read {v : Σ n, Circuit n} (h : Slot v lib b K j D G δ) :
    ∃ l, recorded lib v.2 b K j D G δ l := by
  obtain ⟨hw,⟨g,hg,l,hf,hi,hs,hb⟩,hp,he⟩ := h
  refine ⟨l,⟨hp,?_⟩,hw,⟨g,hg,hf,hi⟩,hs,hb⟩
  intro x y hxy
  obtain ⟨v,hv,rfl,rfl⟩ := nativeStep_iff.mp hxy
  exact he v hv

def slots (V : ℕ → Σ n, Circuit n) (L M d D : ℕ) : Library :=
  fun n K c => ∃ j, 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ d ∧
    (⟨n,c⟩ : Σ m, Circuit m) = V (request L K D j)

theorem two_slots (V : ℕ → Σ n, Circuit n) (L D : ℕ) (c i : Bool)
    (hk : 0 < K) (hm : K ≤ M) (hj : 0 < j) (hd : j ≤ d) :
    let z := request L K D j
    let U := facing c i (V z).2
    Billed (Extended (slots V L M d D)) (arm U) (14*((V z).1+1)) [K,K] := by
  intro z U
  have hf : Billed (slots V L M d D) (V z).2 0 [K] :=
    .call ⟨j,hk,hm,hj,hd,rfl⟩
  have h := arm_bill (facing_bill hf c i)
  simp only [List.reverse_singleton,ite_self,mul_zero,zero_add] at h
  exact h

theorem printed {H S D₀ J : ℕ → ℕ} {c i : ℕ → Bool}
    (hv : Printed V) (hh : Fast H) (hs : Fast S) (hd : Fast D₀)
    (hj : Fast J) (hc : Fast c) (hi : Fast i) :
    Printed (fun z => choice V (c z) (i z) (request (H z) (S z) (D₀ z) (J z))) :=
  arm_generated ((pull (V:=V) hv hh hs hd hj).facing hc hi)

theorem control_installed (h : Installed V lib L M D G R δ)
    (c i : Bool) (hk : 0 < K) (hm : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hdD : d ≤ D) :
    let z := request L K D j
    let U := facing c i (V z).2
    let b := bitsAt 1 10 L
    Billed (Extended (slots V L M d D)) (arm U) (14*((V z).1+1)) [K,K] ∧
    ∃ q : List ℕ,
      Controlled.{u} lib (arm U) c i b K j D G (δ + roundoff b K j D) q := by
  have hd' := hd.trans hdD
  have hD := hj.trans_le hd'
  obtain ⟨_,_,hb,hf⟩ := h
  have hδ := (hb d (hj.trans_le hd) hdD).tolerance
  obtain ⟨l,hl⟩ := read (hf K j hk hm hj hd')
  let q := if i then l.reverse else l
  refine ⟨two_slots V L D c i hk hm hj hd,q.reverse ++ q,?_⟩
  exact issue.{u} hl hD hj c i le_rfl (by unfold roundoff; positivity)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Control Trace
section

/-! Both levels of accounting for a single controlled query. The
outer transcript records two occurrences of the original slot, and
the inner transcript retains both complete tensor bills. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch
open Model Model.Generation QueryPhysical OriginalAlphabet
open PulseRoutePlace (relabel run_relabel transport transport_ket)
open Control (flat place place_length)
open NandCompiler (ket zeros)
open DigitalPulse.Edge
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {n m b K j D L r t g M : ℕ} {F : Circuit n} {lib : Library}
variable {ε δ A a : ℝ}
open Query.Wire (nativeWidth nativeState nativeWorks native_norm)
open PulseCompact (defect)
open QuerySegmentsConjugate (bar_norm)
open ElementaryFixed (quant)
attribute [local instance 9000] HaarLoops.space_complete
open LayerEquipment (Slot Printed Installed)
variable {G R d : ℕ} {V : ℕ → Σ n, Circuit n}
universe u

theorem trace (h : Installed V lib L M D G R δ) (c i : Bool)
    (hk : 0 < K) (hm : K ≤ M) (hj : 0 < j) (hd : j ≤ d) (hdD : d ≤ D) :
    let U := choice V c i (request L K D j)
    let B := K*(16*G+14)
    let H := max 1 ((M:ℝ)/D)*G
    let b := bitsAt 1 10 L
    U.1 ≤ B ∧
    (∃ g ≤ B, ∃ ks : List ℕ, ks.sum ≤ B ∧
      Billed (Extended (slots V L M d D)) U.2 g ks) ∧
    (∃ l : List ℕ, (∃ g ≤ B, Billed (Extended lib) U.2 g l ∧
      Billed (Extended lib) (dagger U.2) g l.reverse) ∧
      squares l ≤ B ∧ ∀ s ∈ l, (s:ℝ) ≤ H) ∧
    Correct.{u} (n:=(V (request L K D j)).1) U.2 c i b K j D (2*(δ+roundoff b K j D)) := by
  obtain ⟨ha,q,hw,⟨g,hg,hf,hi⟩,hs,hb,he⟩ :=
    control_installed.{u} h c i hk hm hj hd hdD
  have hn : (V (request L K D j)).1 ≤ K*G := (h.2.2.2 K j hk hm hj (hd.trans hdD)).1
  intro U B H b
  have hB : B = 16*(K*G)+14*K := by unfold B;ring
  have hw' : U.1 ≤ 3 + 2*(K*G) := hw
  refine ⟨by omega,⟨_,?_,[K,K],?_,ha⟩,⟨q,⟨g,by omega,hf,hf.dagger⟩,by omega,?_⟩,he⟩
  · omega
  · simp only [List.sum_cons,List.sum_nil]
    omega
  · intro s h
    exact (hb s h).trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))) (by positivity))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified.Switch

end
end

-- Pulse Slot Bank Physical Switch
section

/-! The controlled slot keeps the accuracy needed to pay for the
complete pulse count. The factor two from the two traversals is
already covered by the capacity factor, even for a one-letter slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.LayerEquipment
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open PulseSlot.Variable.Physical.Digit.Unified.Switch
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open EffectiveLibraryBits
open scoped Real
universe u
variable {K j D N : ℕ}

def layerError (N : ℕ) :=
  Real.exp (-(((1:ℝ)+4+6)+1+
    QuerySegments.lengthExponent 2 9 10 ((1+4+6)+1) (5*(1+1)+1))*N)

theorem controlled_accuracy (hk : 0 < K) (hd : 0 < D)
    (hN : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ N)
    (hK : (K:ℝ) ≤ Real.exp N) (hj : (j:ℝ) ≤ Real.exp N) :
    2*(precisionAt 1 10 N + roundoff (bitsAt 1 10 N) K j D) ≤ layerError N := by
  have hc : 2 ≤ (capBill K:ℝ) := by
    have h0 : 0 < (Nat.clog 2 K + 1)*(4*K) := by positivity
    unfold capBill
    exact_mod_cast (show 2 ≤ 2*((Nat.clog 2 K+1)*(4*K)) by omega)
  have hp := QueryPulseThreshold.precision hN (by simpa using hK : (K:ℝ) ≤ Real.exp (1*N))
    (by simpa using hj : (j:ℝ) ≤ Real.exp (1*N)) hd (charge 1 10 N)
  exact (mul_le_mul_of_nonneg_right hc (by unfold precisionAt roundoff; positivity)).trans hp

def Switched (V : ℕ → Σ n, Circuit n) (lib : Library) (N M D G : ℕ) : Prop :=
  ∀ K j r : ℕ, 0 < K → K ≤ M → 0 < j → j ≤ r → r ≤ D → ∀ c i : Bool,
          let z := request N K D j
          let U := choice V c i z
          let B := K * (16*G+14)
          U.1 ≤ B ∧
          Billed (Extended (slots V N M r D)) U.2 (14*((V z).1+1)) [K,K] ∧
          (∃ l : List ℕ, (∃ g ≤ B, Billed (Extended lib) U.2 g l ∧
            Billed (Extended lib) (dagger U.2) g l.reverse) ∧ squares l ≤ B ∧
            ∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/D)*G) ∧
          Correct.{u} (n:=(V z).1) U.2 c i (bitsAt 1 10 N) K j D (layerError N)

theorem lift_error {n b k j d : ℕ} {c i : Bool} {F : Circuit (Switch.width n)} {δ ε : ℝ}
    (hc : Correct.{u} (n:=n) F c i b k j d δ) (hb : δ ≤ ε) :
    Correct.{u} (n:=n) F c i b k j d ε := by
  obtain ⟨h,ha⟩ := hc
  refine ⟨h,?_⟩
  intro I x y hy hx
  obtain ⟨⟨hf,hf'⟩,hi,hi'⟩ := ha I x y hy hx
  exact ⟨⟨hf,hf'.trans hb⟩,hi,hi'.trans hb⟩

theorem installed_switch {V : ℕ → Σ n, Circuit n} {lib : Library} {M G R : ℕ}
    (hw : Installed V lib N M D G R (precisionAt 1 10 N)) (hD : 1 ≤ D)
    (hm : (M:ℝ) ≤ Real.exp N) (hD' : (D:ℝ) ≤ Real.exp N) :
    Switched.{u} V lib N M D G := by
  intro K j r hk hk' hj hj' hr' c i z U B
  obtain ⟨hu,_,hl,hc⟩ := Switch.trace.{u} hw c i hk hk' hj hj' hr'
  refine ⟨hu,two_slots V N D c i hk hk' hj hj',hl,?_⟩
  exact lift_error hc (controlled_accuracy hk hD hw.1 ((Nat.cast_le.mpr hk').trans hm)
    ((Nat.cast_le.mpr (hj'.trans hr')).trans hD'))

theorem switched :
    ∃ (V : ℕ → Σ n, Circuit n) (G R : Polynomial ℕ) (A' : ℝ) (s N₀ e : ℕ),
      Printed V ∧ 0 < A' ∧ 2 ≤ e ∧
      (∀ (H X Y J : ℕ → ℕ) (c i : ℕ → Bool), Fast H → Fast X → Fast Y → Fast J →
        Fast c → Fast i →
        Printed (fun z => choice V (c z) (i z) (request (H z) (X z) (Y z) (J z)))) ∧
      ∀ N ≥ N₀, G.eval N ≤ N^e ∧ R.eval N ≤ N^e ∧
      ∃ d, Deploy.fractionAt d + 3 ≤ s*N ∧
      ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        let lib := pool 1 10 growthRate M D N
        let rate := ratio M D ^ 3 * R.eval N
        Installed V lib N M D (G.eval N) rate (precisionAt 1 10 N) ∧
        (∀ n b (F : Circuit n), lib n b F → TensorOccurrence b d F (Real.exp (-A'*N))) ∧
        Switched.{u} V lib N M D (G.eval N) := by
  obtain ⟨V,G,R,A',s,N₀,e,hv,ha,he,_,hs⟩ := installation
  refine ⟨V,G,R,A',s,N₀,e,hv,ha,he,?_,?_⟩
  · intro H X Y J c i hH hX hY hJ hc hi
    exact Switch.printed hv hH hX hY hJ hc hi
  intro N hN
  obtain ⟨hg,hr,d,hd,h⟩ := hs N hN
  refine ⟨hg,hr,d,hd,?_⟩
  intro M D hM hD hm hD' lib rate
  obtain ⟨hw,ht,_⟩ := h M D hM hD hm hD'
  exact ⟨hw,ht,installed_switch hw hD hm hD'⟩

end FourierSchur.LayerEquipment

end
end

-- Main Layer Trace
section

/-! Every billed sublist consists of actual tensor occurrences, in both orders. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainLayer
open Model QueryPhysical LayerEquipment
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank
open PhaseLogCalls QueryPulseThreshold QueryPulse
open InteractionLayerPrice (Paid peak Active)
open QuerySegmentsBudget (programCap)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
variable {J : Type} [Fintype J] {n k d w N M D L r t g b s u : ℕ} {δ ε : ℝ} {lib : Library}

def source (lib : Library) (d : ℕ) (ε : ℝ) : Library :=
  fun n b U => lib n b U ∧ TensorOccurrence b d U ε

theorem tensor_extend (h : ∀ n b (F : Circuit n), lib n b F → TensorOccurrence b d F ε)
    {U : Circuit n} (hu : Extended lib n b U) :
    Extended (source lib d ε) n b U := by
  induction hu with
  | seed hf => exact .seed ⟨hf,h _ _ _ hf⟩
  | inverse _ ih => exact .inverse ih
  | conjugate _ ih => exact .conjugate ih
  | layout e _ ih => exact .layout e ih

theorem tensor_billed (h : ∀ n b (F : Circuit n), lib n b F → TensorOccurrence b d F ε)
    {U : Circuit n} {l : List ℕ} (hu : Billed (Extended lib) U g l) :
    Billed (Extended (source lib d ε)) U g l := by
  induction hu with
  | gates c => exact .gates c
  | call hc => exact .call (tensor_extend h hc)
  | seq _ _ ih ik => exact .seq ih ik

theorem tensor_rank {U : Circuit n} (hu : Extended (source lib d ε) n b U) : 2 ≤ b := by
  induction hu with
  | seed hf => exact hf.2.choose
  | inverse _ ih => exact ih
  | conjugate _ ih => exact ih
  | layout _ _ ih => exact ih

theorem tensor_members {U : Circuit n} {l : List ℕ}
    (hu : Billed (Extended (source lib d ε)) U g l) : ∀ b ∈ l, 2 ≤ b := by
  induction hu with
  | gates _ => simp
  | call hc => simpa using tensor_rank hc
  | seq _ _ ih ik =>
    intro b hb
    exact (List.mem_append.mp hb).elim (ih b) (ik b)

theorem tensor_count {l : List ℕ} (h : ∀ b ∈ l, 2 ≤ b) :
    2*l.length ≤ l.sum ∧ 2*l.sum ≤ squares l := by
  induction l with
  | nil => simp [squares]
  | cons x l ih =>
    have hx := h x (.head _)
    have hi := ih fun b hb => h b (.tail _ hb)
    have hx' : 2*x ≤ x^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx
    simp only [List.length_cons,List.sum_cons]
    rw [show squares (x::l) = x^2+squares l by simp [squares]]
    omega

structure Ledger (lib : Library) (u B R : ℕ) (H ε : ℝ) (U : Circuit n)
    (g : ℕ) (l : List ℕ) : Prop where
  gates : g ≤ B
  forward : Billed (Extended lib) U g l
  backward : Billed (Extended lib) (dagger U) g l.reverse
  devices : Billed (Extended (source lib u ε)) U g l
  reverseDevices : Billed (Extended (source lib u ε)) (dagger U) g l.reverse
  square : squares l ≤ B
  reverseSquare : squares l.reverse ≤ B
  count : 4*l.length ≤ B
  ranks : 2*l.sum ≤ B
  peak : ∀ b ∈ l, 2 ≤ b ∧ (b:ℝ) ≤ H
  reversePeak : ∀ b ∈ l.reverse, 2 ≤ b ∧ (b:ℝ) ≤ H
  exactRate : U.length ≤ g + squares l*R
  direct : U.length ≤ B*(1+R)
  inverse : (dagger U).length ≤ B*(1+R)

theorem record (h : ∀ n b (F : Circuit n), lib n b F → TensorOccurrence b d F ε)
    {U : Circuit n} {l : List ℕ} {R B : ℕ} {H : ℝ}
    (hp : QueryPhysical.Priced lib R) (hb : Billed (Extended lib) U g l)
    (hg : g ≤ B) (hs : squares l ≤ B) (hm : ∀ b ∈ l, (b:ℝ) ≤ H) :
    Ledger lib d B R H ε U g l := by
  have ht := tensor_billed h hb
  have hr := priced (extended_priced hp) hb
  have he := tensor_members ht
  have hc := tensor_count he
  have hL : U.length ≤ B*(1+R) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact hr.trans (Nat.add_le_add hg (Nat.mul_le_mul_right _ hs))
  have hd : ∀ b ∈ l, 2 ≤ b ∧ (b:ℝ) ≤ H := fun b hx => ⟨he b hx,hm b hx⟩
  exact ⟨hg,hb,hb.dagger,ht,ht.dagger,hs,by simpa [squares] using hs,by omega,
    by omega,hd,by simpa only [List.mem_reverse] using hd,hr,hL,by rwa [dagger_cost]⟩

end FourierSchur.MainLayer

end
end

-- Main Layer Action
section

/-! One circuit on the full promised subspace, including unnormalized amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainLayer
open Model QueryPhysical LayerEquipment
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank
open PhaseLogCalls QueryPulseThreshold QueryPulse
open InteractionLayerPrice (Paid peak Active)
open QuerySegmentsBudget (programCap)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
variable {J : Type} [Fintype J] {n k d w N M D L r t g b s u : ℕ} {δ ε : ℝ} {lib : Library}

abbrev Carrier (J : Type) [Fintype J] (n k d : ℕ) :=
  PiLp 2 (fun _ : J => QuerySegmentsTargets.Reg k d) →ₗᵢ[ℂ] Model.Space n
def supported (w : ℕ) (x : Coeff J k d) :=
  ∀ j a, w < Tableaux.width a.1.val → x j a = 0
abbrev Ball (J : Type) [Fintype J] (k d w : ℕ) :=
  {x : Coeff J k d // energy x ≤ 1 ∧ supported w x}
def state (P : Carrier J n k d) (h : J → ℝ) (x : Coeff J k d) :=
  pack P (data h x)

variable (P : Carrier J n k d) (h : J → ℝ)

theorem state_norm (x : Coeff J k d) :
    ‖state P 0 x‖ = ‖state P h x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (data_norm 0 P x).trans (data_norm h P x).symm

theorem state_scale (x : Coeff J k d) (a : ℂ) :
    state P h (a • x) = a • state P h x := by
  rw [state,state,pack,pack,← map_smul]
  apply congrArg P
  apply PiLp.ext
  intro j
  change data h (a • x) j = a • data h x j
  apply PiLp.ext
  intro y
  simp only [PiLp.smul_apply, data_apply, Pi.smul_apply, Matrix.mulVec_smul]

def Acts {W : ℕ} (hn : n ≤ W) (U : Circuit W) (w : ℕ) (δ : ℝ) : Prop :=
  ∀ x : Coeff J k d, supported w x →
    let a := state P 0 x
    let b := state P h x
    ‖a‖ = ‖b‖ ∧
    ‖run U (ReachPad hn a) - ReachPad hn b‖ ≤ δ*‖a‖ ∧
    ‖run (dagger U) (ReachPad hn b) - ReachPad hn a‖ ≤ δ*‖b‖

theorem homogeneous {hn : n ≤ N} {U : Circuit N}
    (he : ∀ x : Ball J k d w,
      ‖run U (ReachPad hn (state P 0 x.val)) - ReachPad hn (state P h x.val)‖ ≤ δ) :
    Acts P h hn U w δ := by
  intro x hx a b
  have hn' : ‖a‖ = ‖b‖ := state_norm P h x
  suffices hf : ‖run U (ReachPad hn a) - ReachPad hn b‖ ≤ δ*‖a‖ by
    refine ⟨hn',hf,?_⟩
    rw [run_dagger,← LinearIsometryEquiv.norm_map (run U),map_sub,
      LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,← hn']
    exact hf
  by_cases h0 : ‖a‖ = 0
  · have ha := norm_eq_zero.mp h0
    have hb := norm_eq_zero.mp (hn'.symm.trans h0)
    simp [ha,hb]
  let c : ℂ := (‖a‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖a‖⁻¹ := by simp [c]
  have ht : energy (c • x) ≤ 1 := by
    rw [← data_norm (0 : J → ℝ) P,← state,state_scale,norm_smul,hc]
    change (‖a‖⁻¹*‖a‖)^2 ≤ 1
    rw [inv_mul_cancel₀ h0,one_pow]
  have hv : supported w (c • x) := by
    intro j i hi
    simp [hx j i hi]
  have h' := he ⟨c • x,ht,hv⟩
  change ‖run U (ReachPad hn (state P 0 (c • x))) - ReachPad hn (state P h (c • x))‖ ≤ δ at h'
  rw [state_scale,state_scale,map_smul,map_smul,map_smul,← smul_sub,norm_smul,hc] at h'
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mp h'

end FourierSchur.MainLayer

end
end

-- Main Layer Fixed
section

/-! A fixed-length phase script with the physical bill of the same circuit.
The only routing input is Active for nonzero pulses at the issued positions. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainLayer
open Model QueryPhysical LayerEquipment
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank
open PhaseLogCalls QueryPulseThreshold QueryPulse
open InteractionLayerPrice (Paid peak Active)
open QuerySegmentsBudget (programCap)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
variable {J : Type} [Fintype J] {n k d w N M D L r t g b s u : ℕ} {δ ε : ℝ} {lib : Library}

open QuerySegmentsSession (Layers WellFormed)
variable {G R : ℕ}

def Fixed (lib : Library) (u B R : ℕ) (H ε δ : ℝ) (P : Carrier J n k d)
    (w : ℕ) (h : J → ℝ) : Prop :=
  ∃ W, ∃ hn : n ≤ W, W ≤ n+B ∧ ∃ U : Circuit W, ∃ g l,
    Ledger lib u B R H ε U g l ∧ Acts P h hn U w δ

theorem from_paid (h : J → ℝ) (P : Carrier J n k d) {H : ℝ} {B : ℕ}
    (hp : QueryPhysical.Priced lib R)
    (hc : ∀ n b (F : Circuit n), lib n b F → TensorOccurrence b u F ε)
    (hb : Paid lib (fun x : Ball J k d w => state P 0 x.val)
      (fun x => state P h x.val) B B H δ) :
    Fixed lib u B R H ε δ P w h := by
  obtain ⟨W,hn,_,hW,_,U,g,hg,l,hs,hm,hb,he⟩ := hb
  exact ⟨W,hn,hW,U,g,l,record hc hp hb hg hs hm,homogeneous P h he⟩

def Script (l : List Query) (L r : ℕ) (A : ℝ) :=
  ∀ {M D : ℕ} {J : Type} [Fintype J] [Nonempty J] {k d w n : ℕ} [Nonempty (Fin d)]
    (P : Carrier J n k d), RealEncoding P →
  0 < k → k ≤ M → (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
  ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
  0 < d → d ≤ D →
  ∃ ys : Query → Layers J k d w L r (A+4),
    (∀ q ∈ l, WellFormed P (Ball J k d w) D L r (A+4) (ys q)) ∧
    ∀ {lib : Library} {u G R t z : ℕ} {δ ε : ℝ},
      Bank lib (bitsAt A r L) M d D G R δ →
      δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) →
      (∀ n b (F : Circuit n), lib n b F → TensorOccurrence b u F ε) →
      4 < t → z < t → G ≤ L^t →
      (∀ q ∈ l, ∀ y ∈ ys q, Active P (Ball J k d w) (bitsAt A r L) M D (M*L^z) y) →
      Fixed lib u (programCap M L r t A) R (peak M D G) ε (Real.exp (-A*L)) P w h

theorem script {A : ℝ} (hA : 0 ≤ A) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
      ∃ l : List Query, l.length ≤ L^3 ∧ Inside (-1) l ∧ Script l L r A := by
  obtain ⟨B,hB,he⟩ := QuerySegmentsSession.paid_basis hA r
  refine ⟨B,hB,?_⟩
  intro L hL hb
  obtain ⟨l,hl,hi,hf⟩ := he L hL hb
  refine ⟨l,hl,hi,?_⟩
  intro M D J _ _ k d w n _ P hP hk hkM hM hMD hw hD h hh hd hdD
  obtain ⟨ys,hy,ha⟩ := hf (X:=Ball J k d w) P hP hk hkM hM hMD hw hD h hh hd hdD
  refine ⟨ys,hy,?_⟩
  intro lib u G R t z δ ε hbank hδ hc ht hz hG hactive
  exact from_paid h P hbank.prices hc (ha hbank hδ (by omega : 2 ≤ t) hG
    (fun q hq => InteractionLayerPrice.session hL hM ht hz (hactive q hq))
    Subtype.val (fun x => x.property.1) (fun x => x.property.2))

end FourierSchur.MainLayer

end
end

-- Main Layer Installed
section

/-! Specialization to a single installed, printed family. The dense device rate
retains its capacity dependence everywhere, including the fixed-length bill. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainLayer
open Model QueryPhysical LayerEquipment
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer QuerySegmentsRows
open QuerySegmentsFlags QuerySegmentsTargets QuerySegmentsBank
open PhaseLogCalls QueryPulseThreshold QueryPulse
open InteractionLayerPrice (Paid peak Active)
open QuerySegmentsBudget (programCap)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
variable {J : Type} [Fintype J] {n k d w N M D L r t g b s u : ℕ} {δ ε : ℝ} {lib : Library}

open QuerySegmentsSession (Layers WellFormed)
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open PulseSlot.Variable.Physical.Digit.Unified.Switch
open EffectiveLibraryBits
open scoped Real
universe v

def Program (l : List Query) (lib : Library) (u L M D G R e : ℕ) (ε : ℝ) :=
  ∀ {J : Type} [Fintype J] [Nonempty J] {k d w n : ℕ} [Nonempty (Fin d)]
    (P : Carrier J n k d), RealEncoding P →
  0 < k → k ≤ M → M ≤ D^2 → w ≤ D →
  ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^10) →
  0 < d → d ≤ D →
  ∃ ys : Query → Layers J k d w L 10 ((1:ℝ)+4),
    (∀ q ∈ l, WellFormed P (Ball J k d w) D L 10 ((1:ℝ)+4) (ys q)) ∧
    ∀ z : ℕ,
      (∀ q ∈ l, ∀ y ∈ ys q, Active P (Ball J k d w) (bitsAt 1 10 L) M D (M*L^z) y) →
      Fixed lib u (programCap M L 10 (e+z+5) 1) R (peak M D G) ε (Real.exp (-(L:ℝ))) P w h

theorem apply_script {l : List Query} {V : ℕ → Σ n, Circuit n} {e G R : ℕ}
    (h : Script l L 10 1) (hM : (M:ℝ) ≤ Real.exp L) (hD : (D:ℝ) ≤ Real.exp L)
    (hi : Installed V lib L M D G R δ) (hg : G ≤ L^e)
    (hc : ∀ n b (F : Circuit n), lib n b F → TensorOccurrence b u F ε) :
    Program l lib u L M D G R e ε := by
  intro J _ _ k d w n _ P hP hk hkM hMD hw a ha hd hdD
  obtain ⟨ys,hy,hs⟩ := h P hP hk hkM hM hMD hw hD a ha hd hdD
  refine ⟨ys,hy,?_⟩
  intro z hz
  have hL : 1 ≤ L := (by decide : 1 ≤ 4).trans (QueryPulseThreshold.base hi.1).1
  have hG := hg.trans (Nat.pow_le_pow_right hL (show e ≤ e+z+5 by omega))
  simpa only [neg_mul,one_mul] using hs (hi.2.2.1 d hd hdD) hi.2.1 hc
    (by omega : 4 < e+z+5) (by omega : z < e+z+5) hG hz

theorem provision :
    ∃ (V : ℕ → Σ n, Circuit n) (G R : Polynomial ℕ) (A : ℝ) (s N₀ e : ℕ),
      Printed V ∧ 0 < A ∧ 2 ≤ e ∧
      (∀ H X Y J : ℕ → ℕ, Fast H → Fast X → Fast Y → Fast J →
        Printed (fun i => V (request (H i) (X i) (Y i) (J i)))) ∧
      (∀ (H X Y J : ℕ → ℕ) (c i : ℕ → Bool), Fast H → Fast X → Fast Y → Fast J →
        Fast c → Fast i →
        Printed (fun z => choice V (c z) (i z) (request (H z) (X z) (Y z) (J z)))) ∧
      ∀ N ≥ N₀, G.eval N ≤ N^e ∧ R.eval N ≤ N^e ∧
      ∃ (u : ℕ) (l : List Query), Deploy.fractionAt u + 3 ≤ s*N ∧
      l.length ≤ N^3 ∧ Inside (-1) l ∧
      ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        let lib := pool 1 10 growthRate M D N
        let rate := ratio M D ^ 3 * R.eval N
        Installed V lib N M D (G.eval N) rate (precisionAt 1 10 N) ∧
        Switched.{v} V lib N M D (G.eval N) ∧
        (∀ n b (F : Circuit n), lib n b F → TensorOccurrence b u F (Real.exp (-A*N))) ∧
        Program l lib u N M D (G.eval N) rate e (Real.exp (-A*N)) := by
  obtain ⟨V,G,R,A,s,N₀,e,hv,ha,he,hp,hs⟩ := installation
  obtain ⟨B,_,hb⟩ := script (A:=1) zero_le_one 10
  let T := threshold ((1:ℝ)+4+6) 1 10
  refine ⟨V,G,R,A,s,max N₀ (max T ⌈B⌉₊),e,hv,ha,he,hp,?_,?_⟩
  · intro H X Y J c i hH hX hY hJ hc hi
    exact Switch.printed hv hH hX hY hJ hc hi
  intro N hN
  obtain ⟨hn,ht⟩ := max_le_iff.mp hN
  obtain ⟨hT,hB⟩ := max_le_iff.mp ht
  obtain ⟨l,hl,hI,hf⟩ := hb N hT ((Nat.le_ceil _).trans (Nat.cast_le.mpr hB))
  obtain ⟨hg,hr,u,hu,h⟩ := hs N hn
  refine ⟨hg,hr,u,l,hu,hl,hI,?_⟩
  intro M D hM hD hm hd lib rate
  obtain ⟨hi,hc,_⟩ := h M D hM hD hm hd
  exact ⟨hi,installed_switch hi hD hm hd,hc,apply_script hf hm hd hi hg hc⟩

end FourierSchur.MainLayer

end
end

-- Main Physical Lemma61
section

/-! Lemma 6.1. The hardware family is produced here, before the exponent
and the accuracy goal are specialized. No device hypothesis is left in
the public statement. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model InteractionLayerNext
open CircuitPrinter (Family)

theorem fixed_slots :
    ∃ (V : Family) (t K : ℕ), Printed V ∧ hardware V t K := by
  obtain ⟨V,G,R,_,_,K,t,hv,_,_,_,_,hp⟩ := MainLayer.provision.{0}
  refine ⟨V,t,K,hv,?_⟩
  intro N hN M D hm hd hM hD
  obtain ⟨hg,hr,_,_,_,_,_,hw⟩ := hp N hN
  exact ⟨_,G.eval N,R.eval N,_,hg,hr,(hw M D hm hd hM hD).1⟩

theorem lemma_6_1 :
    ∃ V : Family, ∀ (A C p : ℝ), 0 < A → ∀ u : ℕ,
      ∃ (U : Family) (t e L₀ : ℕ), basis_change U V A C p u t e L₀ := by
  obtain ⟨V,t,K,hv,hi⟩ := fixed_slots
  exact ⟨V,fun A C p _ u => clocked_machine hv hi A C p u⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Recorded
section

/-! Same slots, same bit printer, both directions, and the complete
expanded resource transcript, including the empty input. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open CircuitPrinter (Family)

theorem lemma_6_1_recorded :
    ∃ V : Family, ∀ (A C p : ℝ), 0 < A → ∀ u : ℕ,
      ∃ (U : Family) (t e L₀ : ℕ),
        basis_change U V A C p u t e L₀ ∧
        recorded U V A C p u t e (max L₀ (max 4 (stretchFactor A C p))) := by
  obtain ⟨V,hV⟩ := lemma_6_1
  refine ⟨V,?_⟩
  intro A C p hA u
  obtain ⟨U,t,e,L₀,h⟩ := hV A C p hA u
  exact ⟨U,t,e,L₀,h,record_change h⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Shared Device
section

/-! One physical slot family for retained digital parameters and for
the rational addresses used by the Fourier recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open InteractionLayerNext
open CircuitPrinter (Family)
open RetainedRegisters (magnitude)

theorem shared_device :
    ∃ (V T : Family) (t K e : ℕ), Printed V ∧ 40 ≤ t ∧
      hardware V t K ∧ row_program V T t K e ∧
      ∀ (A C p : ℝ), 0 < A → ∀ u : ℕ,
        ∃ (U : Family) (t' b L₀ : ℕ),
          basis_change U V A C p u t' b L₀ ∧
          recorded U V A C p u t' b (max L₀ (max 4 (stretchFactor A C p))) ∧
          ∀ (a m D L : ℕ) (h : ℝ), -h = (m:ℝ)/2^a → -1 ≤ h → h ≤ 0 →
            (D:ℝ)*|h| ≤ (L:ℝ)^p →
            ∃ j : Words (a+1) D L p, -magnitude (bits (a+1) D L p) j = h := by
  obtain ⟨V,s,I,hv,hi⟩ := fixed_slots
  let t := max s 40
  have ht : 40 ≤ t := le_max_right ..
  obtain ⟨T,J,e,hp,ho,hd,hl,hr,hsize⟩ := row_printer hv ht
  let K := max (max I 1) J
  have hw : hardware V t K :=
    fun N hn => widen hi 40 N ((le_max_left ..).trans hn)
  refine ⟨V,T,t,K,e,hv,ht,hw,⟨hp,?_,hd,?_,?_,hsize⟩,?_⟩
  · exact fun N hn => ho N ((le_max_right ..).trans hn)
  · exact fun N hn => hl N ((le_max_right ..).trans hn)
  · exact fun N hn => hr N ((le_max_right ..).trans hn)
  intro A C p _ u
  obtain ⟨U,t',b,L₀,ha⟩ := clocked_machine hv hw A C p u
  exact ⟨U,t',b,L₀,ha,record_change ha,
    fun _ _ _ _ _ he hlo hhi hs => retained_dyadic he hlo hhi hs⟩

end FourierSchur.MainPhysical.Digital

end
end
