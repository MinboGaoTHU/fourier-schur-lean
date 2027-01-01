import Reference.TensorPowers.Diagonal
import Reference.CircuitAssembly.Dense06
import Reference.CircuitAssembly.Dense11
import Reference.Gaussian.RowCircuit
import Reference.Workspace.Rate
import Reference.Hecke.BasisChange
import Reference.Recursion.Direct

-- Main Install Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separate the unmarked cost, the controlled multiplicity and the precise
list of Fourier children. Only the lengths of the child lists are added.
The estimate for physical width appears separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainInstall.Execution
open Model EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open Fan.Request (level depth slots limit)
open ClockLift.Request (capacity rounds)
open Device (cap)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open SmallUniform (psRoot psRootExtra)
open MainTensor (physical countDriver keys target)
open PulseSlot.Variable.Physical.Vacua.Print (gateFee registerRule volumeRule unit_budgetWith)
open ElementarySize (IsPolynomial)
variable {τ A a : ℝ} (hτ : Rank.omega < τ) {S : ℕ → ℕ} {z : ℕ}

def outside (S : ℕ → ℕ) (z d : ℕ) :=
  (Tensor.raw (physical hτ) countDriver MainTensor.omitted S z d).length

def children (S : ℕ → ℕ) (z d : ℕ) :=
  ((keys (capacity z) (S z) d).map (fun x => (psRoot x).length)).sum

theorem raw_length (S : ℕ → ℕ) (z d : ℕ) :
    (Tensor.raw (physical hτ) countDriver psRoot S z d).length =
      outside hτ S z d + children S z d := by sorry

theorem exact_length (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    (program hτ S A a z).length = 2*(d+1) + (outside hτ S z d + children S z d) := by sorry

theorem local_price :
    ∃ G, IsPolynomial G ∧ ∀ (S : ℕ → ℕ) (z d : ℕ),
      (outside hτ S z d:ℝ) ≤
        ((((capacity z)^2/max 1 (S z):ℕ):ℝ)+2) *
          ((capacity z:ℝ)^(min τ 3) * (G (Tensor.radius z d):ℝ)) := by sorry

theorem width_exact (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    Tensor.width (physical hτ) countDriver psRootExtra S 0 A a z =
      Tensor.rawWidth (physical hτ) countDriver psRootExtra S z (depth A a z) + 1 := by sorry

theorem width_bound :
    ∃ G, IsPolynomial G ∧ ∀ (S : ℕ → ℕ) (A a : ℝ) (z : ℕ),
      let R := Tensor.radius z (depth A a z)
      (Tensor.width (physical hτ) countDriver psRootExtra S 0 A a z:ℝ) ≤
        8 * (((capacity z)^2 * MainTensor.rootSpaceFee R:ℕ):ℝ) +
          (capacity z:ℝ)^(min τ 3) * (G R:ℝ) + 1 := by sorry

theorem range_price {n b : ℕ} (U : ℕ → Circuit n) (r : ℕ) (h : ∀ i, (U i).length ≤ b) :
    ((List.range r).flatMap U).length ≤ r*b := by sorry

def wiring (A a : ℝ) (z : ℕ) :=
  limit z * (volumeRule * gateFee (registerRule A a)).eval (level z)

def passes (A a : ℝ) (z : ℕ) :=
  Series.repeats A a (Fan.Request.input z) * PulseAddress.total (level z)

theorem unit_charge [E : Source] (C : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ level z) (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*level z))
    (hK : (limit z:ℝ) ≤ Real.exp (a*level z)) :
    let T := Device.gatesWith (src:=E) A a z
    (Segment.one A C a dual M z i T).length ≤
      wiring A a z + slots z*ClockLift.Request.rounds z*(trigger T).length := by sorry

theorem signed_price (hS : Fast S) (C : ℝ) (dual : Bool) (M : ℕ → ℕ) (h o : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ level z) (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*level z))
    (hK : (limit z:ℝ) ≤ Real.exp (a*level z)) :
    let d := depth A a z
    let T := program hτ S A a z
    let U := signed hτ S A C a dual M z h o
    ∃ u ≤ passes A a z * wiring A a z,
      U.length = u + Segment.calls A a z * (trigger T).length ∧
      (dagger U).length = u + Segment.calls A a z * (dagger (trigger T)).length ∧
      (trigger T).length ≤ 30*(2*(d+1) + (outside hτ S z d + children S z d)) := by sorry

end FourierSchur.MainInstall.Execution

end
end

-- Main Install Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run the sampled tensor program in the complete dense clock. Account for
each input by subtracting the length of precisely the marked invocations.
This version has no asymptotic space hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7700
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWorkWith machineCircuitWith machineRowWith machineRowsWith machineSizeWith)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWorkWith Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open DigitalPulse.Edge.Guard (Trace)

omit engine in
theorem measured {n m k : ℕ} {D : Circuit n} {U : Circuit m} (ht : Trace (trigger D) U k)
    (R : Circuit m) (hr : R.length ≤ m) :
    Visit.budget (trigger D) 0 (Interlock.close R U) k (m+(U.length-k*(trigger D).length)+m) := by sorry

def measuredFee (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c+T c)) (Q : Loaders A r a) (z : ℕ) (d : Bool) :=
  let m := ActiveKeys.machineWidthWith (fanAccuracy A r) (precisionFactor a) a d T (fan z)
  let U := ActiveKeys.machineWith (fanAccuracy A r) (precisionFactor a) a d ha T Z (Q d)
    alphabet (fan z)
  m + (U.length - calls A r a z d * (targetWith A r a z).length) + m

theorem measured_row (ha : 0 ≤ a) (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c))
    (Q : Loaders A r a) (z : ℕ) (d : Bool) (i : ℕ) :
    Visit.budget (targetWith A r a z) 0 (devicesWith A r a ha T Z Q d (fan z) i)
      (calls A r a z d) (measuredFee A r a ha T Z Q z d) := by sorry

theorem measured_run (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hq : ∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z)))) :
    let F := machineCircuitWith hA r a T (devicesWith A r a ha₀ T Z Q) z
    let cost := sideFee (Query.Wire.precision A r z) (fanData z) (measuredFee A r a ha₀ T Z Q z)
    Query.Wire.sides (fun _ => targetWith A r a z) (fun _ => 0) (inUse A r a z) cost F ∧
    arrived F (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z)) := by sorry

def Implemented (A : ℝ) (r : ℕ) (a : ℝ) : Prop :=
  ∃ (T : ℕ → ℕ) (V : ∀ z, Circuit (machineSizeWith A r a T z)) (S : Polynomial ℕ),
    Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
    Uniform parameters _ (fun z => dagger (V z)) ∧
    ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → 2^Physical.field z.unpair.1 ≤ sites z →
      let lib := Visit.parts (targetWith A r a z) (sizeCall z) 0
      let l := List.replicate (uses A r a z) (sizeCall z)
      QueryPhysical.squares l ≤ sites z*S.eval (height z) ∧
      (∃ cost, Query.Wire.sides (fun _ => targetWith A r a z) (fun _ => 0)
        (inUse A r a z) cost (V z) ∧ ∃ g ≤ cost true + cost false,
        QueryPhysical.Billed lib (V z) g l ∧ QueryPhysical.Billed lib (dagger (V z)) g l) ∧
      arrived (V z) (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
        (Real.exp (-(Query.Wire.budget A r)*height z))

theorem implemented [MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ)
    (ha : (power countPower:ℝ) ≤ a) : Implemented A r a := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

namespace FourierSchur.MainInstall.Wide
open EffectiveLibraryBits
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open DigitalPulse.Edge.Echo.Local (trigger)

theorem device_exact {τ : ℝ} (hτ : Rank.omega < τ) {S : ℕ → ℕ} (hs : Fast S)
    (P : Polynomial ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :
    targetWith (engine:=engine hτ P hs) A r a z =
      trigger (program hτ S P (Query.Wire.fanAccuracy A r) a (Query.Wire.fan z)) := by sorry

theorem dense {τ A a : ℝ} (hτ : Rank.omega < τ) {S : ℕ → ℕ} (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ P, LayoutBound hτ P ∧ Implemented (engine:=engine hτ P hs) A r a := by sorry

end FourierSchur.MainInstall.Wide

end
end

-- Main Install Native
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact lengths under placement, adjunction and time-first reordering.
The native clock below uses the child lengths of the same tensor program
in the gate count and in the generated circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 310000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control QueryPhysical
open PulseRoutePlace (relabel_length)
variable {n m d b g : ℕ} {l : List ℕ} {T : Circuit n} {U : Circuit m}

theorem block_length_zero (h : Block T U d) (hd : d = 0) : U.length = T.length := by sorry

theorem charged_length (h : Billed (parts T b 0) U g l) :
    U.length = g + l.length*T.length := by sorry

end FourierSchur.PulseSlot.Visit

namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open Query.Wire (fan fanAccuracy height sites ambient cutoff machineSizeWith machine_liveWith
  nativeOrder nativeWorks generated_order parts_close)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open MainInstall
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open OriginalAlphabet.Fan.Request (depth)
open QueryPhysical (Billed squares)
variable [engine : MainInstall.Source] {A a τ : ℝ} {S : ℕ → ℕ} {r : ℕ}

structure OnTape {m n : ℕ} (F : Circuit m) (T : Circuit n) (b k g : ℕ) : Prop where
  forward : Billed (Visit.parts T b 0) F g (List.replicate k b)
  inverse : Billed (Visit.parts T b 0) (dagger F) g (List.replicate k b)
  gates : F.length = g+k*T.length
  undo : (dagger F).length = g+k*T.length

omit engine in
theorem onTape {m n b k g : ℕ} {F : Circuit m} {T : Circuit n}
    (hf : Billed (Visit.parts T b 0) F g (List.replicate k b))
    (hi : Billed (Visit.parts T b 0) (dagger F) g (List.replicate k b)) :
    OnTape F T b k g := by sorry

def OrderedTape (A : ℝ) (r : ℕ) (a : ℝ) : Prop :=
  ∃ (T : ℕ → ℕ) (V : ∀ z, Circuit (machineSizeWith A r a T z)) (P : Polynomial ℕ),
    Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
    Uniform parameters _ (fun z => dagger (V z)) ∧
    ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → 2^Physical.field z.unpair.1 ≤ sites z →
      uses A r a z * (sizeCall z)^2 ≤ sites z*P.eval (height z) ∧
      (∃ g, OnTape (V z) (targetWith A r a z) (sizeCall z) (uses A r a z) g) ∧
      nativeWorks (V z) (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
        (Real.exp (-(Query.Wire.budget A r)*height z))

theorem Implemented.order (h : Implemented A r a) : OrderedTape A r a := by sorry

omit engine in
theorem tensor_order (hτ : Rank.omega < τ) (hs : Fast S) (hA : 0 ≤ A) (r : ℕ)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ P, Wide.LayoutBound hτ P ∧ OrderedTape (engine:=Wide.engine hτ P hs) A r a := by sorry

omit engine in
theorem tensor_cost (hτ : Rank.omega < τ) (hs : Fast S) (P : Polynomial ℕ)
    {n z g : ℕ} {F : Circuit n}
    (h : OnTape F (targetWith (engine:=Wide.engine hτ P hs) A r a z)
      (sizeCall z) (uses A r a z) g) :
    let y := fan z
    let d := depth (fanAccuracy A r) a y
    let batch := 2*(d+1) + (Execution.outside hτ S y d + Execution.children S y d)
    F.length ≤ g + uses A r a z * (30*batch) ∧
    (dagger F).length ≤ g + uses A r a z * (30*batch) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Main Install Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse side and the selected dense program share one printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- PulseSlotPortNative -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
variable [fee : FourierSchur.MainInstall.Fee engine]
include fee
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWorkWith machineCircuitWith machineRowWith machineRowsWith machineSizeWith)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWorkWith Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_liveWith parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSizeWith

theorem native_slotsWith [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSizeWith A r a T z), ∃ G R : Polynomial ℕ,
      Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ M₀ D L : ℕ, floorLevel A r a ≤ L → 1 ≤ D →
        (D:ℝ) ≤ Real.exp (a*L) → (M₀:ℝ) ≤ Real.exp (a*L) →
        let lib := menuWith A r a M₀ D L
        let b := callBits L (A+4+6) 1 r
        let ε := Real.exp (-(Query.Wire.budget A r)*L)
        (∀ u : ℕ, M₀ ≤ D*u → Priced lib (u^3*R.eval L)) ∧
        ∀ K j : ℕ, 0 < K → K ≤ M₀ → j ≤ D → 2^HaarFinalParam.bits L countPower D ≤ K →
        let z := request L K D j
        let G₀ := G.eval L
        recorded lib (V z) b K j D G₀ ε (List.replicate (uses A r a z) (sizeCall z)) ∧
        Compiles lib (digitalStep b K j D) (K*G₀) (max 1 ((K:ℝ)/D)*G₀) ε ∧
        ∀ u : ℕ, 1 ≤ u → M₀ ≤ D*u →
          machineSizeWith A r a T z + (V z).length + (dagger (V z)).length ≤
            K * (u^3 * (G+2*(G+G*R)).eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotBankJoinDense -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
variable [engine : FourierSchur.MainInstall.Source]
variable [fee : FourierSchur.MainInstall.Fee engine]
include fee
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

open Query.Wire (machineSizeWith closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSizeWith floorLevel HaarFinalParam.bits

theorem dense_issuedWith [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    Issued A r a (machineSizeWith A r a T) (menuWith A r a) (fun L D K => band L D ≤ K) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

/- PulseSlotBankJoinSparse -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
variable [engine : FourierSchur.MainInstall.Source]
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

open Query.Wire (machineSizeWith closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSizeWith floorLevel HaarFinalParam.bits

def poolWith (A : ℝ) (r : ℕ) (a : ℝ) (M D L : ℕ) : Library :=
  combined (SparseFees.menu A r a M D L) (menuWith A r a M D L)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

/- PulseSlotBankJoinSupply -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
variable [engine : FourierSchur.MainInstall.Source]
variable [fee : FourierSchur.MainInstall.Fee engine]
include fee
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

open Query.Wire (machineSizeWith closesUnderWires)
open HaarFinalParam (bits)
open NandCompiler (ket zeros)
variable {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}
variable {lib₁ lib₂ : ℕ → ℕ → ℕ → Library}
attribute [local irreducible] machineSizeWith floorLevel HaarFinalParam.bits
variable {V : ℕ → Σ n, Circuit n} {G R : Polynomial ℕ} {u d : ℕ}

theorem supplyWith [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V G R, Published A r a V G R (poolWith A r a) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

/- PulseSlotPortExactSupply -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
variable [engine : FourierSchur.MainInstall.Source]
variable [fee : FourierSchur.MainInstall.Fee engine]
include fee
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

theorem gaussian_supplyWith [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ V G R, Published A r a V G R (poolWith A r a) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Main Install Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Register the square-capacity children with the actual dense and sparse
slot generator. The raw second coordinate of a recursive query is the first
coordinate, and the invoice uses precisely that same circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7700
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.MainInstall
open Model Model.Generation EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open Fan.Request (depth)
open ClockLift.Request (capacity)
open Device (cap)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open MainTensor (Shears diagonal diagonalWidth narrowAt keys)
open SmallUniform (pvParameter pvOpen)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open RecursionNode (tensorCalls)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
variable {τ A a : ℝ}

theorem publish_tensor (s : Source) (hf : FastWidth s) (hs : Fits s) (hg : Nonempty (Fee s))
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ V G R, Published A r a V G R (poolWith (engine:=s) A r a) := by sorry

theorem compact_supply (F : Shears τ) (D : MainCount.Driver)
    (hτ : Rank.omega < τ) (ht : τ ≤ 3) (hc : F.Compact D)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ P V G R, Published A r a V G R (poolWith (engine:=MainTensor.pulse F D P) A r a) := by sorry

namespace Recursive
open Tensor
variable (F : Shears τ) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1 + B x))
variable {S : ℕ → ℕ}

def Called (S : ℕ → ℕ) (z i : ℕ) := (i,i) ∈ tensorCalls (max 1 (S z)) (capacity z)
def slot (S : ℕ → ℕ) (z d i : ℕ) : pvParameter := (i,i,3*quota S z d)
def Requests (S : ℕ → ℕ) : Prop :=
  ∀ z d i, Called S z i →
    narrowAt i (U (slot S z d i)) (1/((3*quota S z d:ℕ):ℝ))

theorem runs (h : Requests U S) (z d : ℕ) : Children (diagonal U) S z d := by sorry

theorem exact_length (S : ℕ → ℕ) (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    let l := keys (capacity z) (S z) d
    (program F D (diagonal U) S P A a z).length =
      2*(d+1) + ((raw F D MainTensor.omitted S z d).length +
        (l.map (fun i => (U i).length)).sum) := by sorry

variable (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
  (hu : Uniform params (fun x => W x.1 + B x) U) (h : Requests U S)

def installed (P : Polynomial ℕ) : Source :=
  source F D (diagonal U) P hs (MainTensor.diagonal_fast hb)
    (MainTensor.diagonal_uniform hu) (runs U h)

theorem slot_word (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) :
    (installed F D U hs hb hu h P).word A a z =
      program F D (diagonal U) S P A a z := by sorry

theorem tight (hF : F.Compact D) {X : Polynomial ℕ}
    (hw : ∀ z d i, Called S z i → B (slot S z d i) ≤ (capacity z)^2*X.eval (radius z d)) :
    ∃ P, FastWidth (installed F D U hs hb hu h P) ∧ Fits (installed F D U hs hb hu h P) := by sorry

theorem supply (hτ : Rank.omega < τ) (ht : τ ≤ 3) (hF : F.Compact D)
    {X Q : Polynomial ℕ}
    (hw : ∀ z d i, Called S z i → B (slot S z d i) ≤ (capacity z)^2*X.eval (radius z d))
    (hg : ∀ z d, capacity z ≤ 2^d → ∀ i, Called S z i →
      B (slot S z d i) + (U (slot S z d i)).length ≤ (capacity z)^3*Q.eval d)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ P V G R, Published A r a V G R
      (poolWith (engine:=installed F D U hs hb hu h P) A r a) := by sorry

end Recursive
end FourierSchur.MainInstall

end
end

-- Main Tensor Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single generated device with recycled work registers, installed in both
kinds of pulse slot. This requires no matrix arithmetic or child oracle. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7700
noncomputable section
namespace FourierSchur.MainInstall
open OriginalAlphabet OriginalAlphabet.ClockLift
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open MainTensor (compactSource compactSource_fast compactSource_fits compactSource_fee)

theorem supply_generated {τ A a : ℝ} (hτ : Rank.omega < τ)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ V G R, Published A r a V G R (poolWith (engine:=compactSource hτ) A r a) := by sorry

end FourierSchur.MainInstall

end
end

-- Main Physical Engine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Carry the substituted tensor program through installation. The library
at every precision and capacity is retained, so the downstream dimension
estimates can still inspect the actual program at every invocation. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open TransformReduction (Machine)
open EffectiveLibraryBits (Fast)
open scoped Classical
variable {V : Machine} {G R : Polynomial ℕ} {t K : ℕ}
variable {lib : ℕ → ℕ → ℕ → Library}

def exact_pool (V : Machine) (lib : ℕ → ℕ → ℕ → Library)
    (G R : Polynomial ℕ) (t K : ℕ) : Prop :=
  ∀ N ≥ K, G.eval N ≤ N^t ∧ R.eval N ≤ N^t ∧
  ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
    InteractionLayerNext.Installed V (lib M D N) N M D (G.eval N)
      (ratio M D ^ 3 * R.eval N) (precisionAt 1 10 N)

theorem deliver (hp : Published 1 10 growthRate V G R lib) :
    InteractionLayerNext.Printed V ∧ ∃ t K : ℕ, 2 ≤ t ∧ exact_pool V lib G R t K := by sorry

theorem exact_pool.hardware (hp : exact_pool V lib G R t K) :
    hardware V t K := by sorry

theorem installed_tensor {τ : ℝ} (hτ : Rank.omega < τ) :
    let cpu := MainTensor.compactSource hτ
    let market := poolWith (engine:=cpu) 1 10 growthRate
    ∃ (V T : Machine) (G R : Polynomial ℕ) (t K e : ℕ),
      2 ≤ t ∧ InteractionLayerNext.Printed V ∧ exact_pool V market G R t K ∧
      Fast (fun q => (T q).1) ∧ InteractionLayerNext.Layer61 V T t K e ∧
      InteractionLayerNext.Rows52 V T t K e ∧ execution V T K e ∧
      ∀ A B : ℝ, 0 < A → rows_run V T t K e A B := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Install Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pass the generated tensor program through the level interface. A sparse
request retains its priced inactive-row circuit. Every dense request has
its own placement of the controlled, segmented program or its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model OriginalAlphabet QueryPhysical
open DigitalPulse.Edge
open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open Query.Wire (fan fanAccuracy fan_level height)
variable [engine : MainInstall.Source]
variable {n b M D L r : ℕ} {F : Circuit n} {A a : ℝ}

theorem dense_call (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : menuWith A r a M D L n b F) :
    TensorOccurrence b (tensorDepth A r a L) F (Real.exp (-tensorRate A r a * L)) := by sorry

theorem tensor_occurrenceWith (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : poolWith A r a M D L n b F) :
    TensorOccurrence b (tensorDepth A r a L) F (Real.exp (-tensorRate A r a * L)) := by sorry

theorem tensor_callsWith (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r : ℕ) :
    ∃ (A' : ℝ) (s : ℕ), 0 < A' ∧ ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ,
      Deploy.fractionAt d + 3 ≤ s*L ∧ ∀ M D n b (F : Circuit n), poolWith A r a M D L n b F →
        TensorOccurrence b d F (Real.exp (-A'*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

namespace FourierSchur.LayerEquipment
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open EffectiveLibraryBits
open scoped Real

theorem installationWith {τ : ℝ} (hτ : Rank.omega < τ) :
    ∃ (V : ℕ → Σ n, Circuit n) (G R : Polynomial ℕ) (A' : ℝ) (s N₀ e : ℕ),
      Printed V ∧ 0 < A' ∧ 2 ≤ e ∧
      (∀ H X Y J : ℕ → ℕ, Fast H → Fast X → Fast Y → Fast J →
        Printed (fun i => V (request (H i) (X i) (Y i) (J i)))) ∧
      ∀ N ≥ N₀, G.eval N ≤ N^e ∧ R.eval N ≤ N^e ∧
      ∃ d, Deploy.fractionAt d + 3 ≤ s*N ∧
      ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        let lib := poolWith (engine:=MainTensor.compactSource hτ) 1 10 growthRate M D N
        let rate := ratio M D ^ 3 * R.eval N
        Installed V lib N M D (G.eval N) rate (precisionAt 1 10 N) ∧
        (∀ n b (F : Circuit n), lib n b F → TensorOccurrence b d F (Real.exp (-A'*N))) ∧
        (∀ K j : ℕ, 0 < K → K ≤ M → 0 < j → j ≤ D →
          let U := V (request N K D j)
          Receipt lib U 1 10 growthRate N K j D G ∧
          U.1 + U.2.length + (dagger U.2).length ≤
            K * (ratio M D ^ 3 * (G+2*(G+G*R)).eval N)) := by sorry

end FourierSchur.LayerEquipment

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

theorem provisionWith {τ : ℝ} (hτ : Rank.omega < τ) :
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
        let lib := poolWith (engine:=MainTensor.compactSource hτ) 1 10 growthRate M D N
        let rate := ratio M D ^ 3 * R.eval N
        Installed V lib N M D (G.eval N) rate (precisionAt 1 10 N) ∧
        Switched.{v} V lib N M D (G.eval N) ∧
        (∀ n b (F : Circuit n), lib n b F → TensorOccurrence b u F (Real.exp (-A*N))) ∧
        Program l lib u N M D (G.eval N) rate e (Real.exp (-A*N)) := by sorry

end FourierSchur.MainLayer

end
end
