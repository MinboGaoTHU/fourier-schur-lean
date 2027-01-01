import FourierSchur.CircuitAssembly.Dense10
import FourierSchur.PulseCircuits.PortIntro
import FourierSchur.Workspace.Rate
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitAssembly.GroverBundle
import FourierSchur.CircuitAssembly.Horner
import FourierSchur.Workspace.Ledger

-- Main Install Dense11
section

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- PulseSlotWireMachineTerminal -/
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
variable [engine : FourierSchur.MainInstall.Source]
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
attribute [local irreducible] machineWorkWith fanAccuracy height sites high low
theorem machineTerminalWith (hA : 0 ≤ A)
    {V : machineRowsWith A r u T} (hL : allSizes (budget A r) 1 ≤ height z)
    (hc : Restrict.Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (hv : ∀ i, valid (u:=machineWorkWith A r u T i z) (b:=supplyBits A r z)
      (device i) (dep i) (calls i) (cost i) (cutoff_fits z) (ambient_fits z) hc i
      (Real.exp (-(fanAccuracy A r)*height z)) (fun j => machineRowWith A r u T V i z j.val)) :
    let F := machineCircuitWith hA r u T V z
    sides device dep (sideCalls (precision A r z) calls)
      (sideFee (precision A r z) (fanData z) cost) F ∧
    arrived F (precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(budget A r)*height z)) := by
  dsimp only
  unfold machineCircuitWith output driver combined sizeAt fanData
  have hp : precision A r z < timePrecision (height z) (budget A r) 1 := precision_lt hA r z
  have he : tol (precision A r z) (Real.exp (-(fanAccuracy A r)*height z)) ≤
      Real.exp (-(budget A r)*height z) := by
    unfold fanAccuracy
    exact tolerated hp hL
  exact split_routed (U:=fun i => machineWorkWith A r u T i z)
    (V:=fun i j => machineRowWith A r u T V i z j.val)
    (h:=cutoff_fits z) (hw:=ambient_fits z) (hc:=hc)
    (device:=device) (dep:=dep) (calls:=calls) (cost:=cost)
    (precision_lt hA r z).le (sites_pos z) (Real.exp_pos _).le he hv

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

/- PulseSlotPortRates -/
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

open DigitalPulse.Edge.Guard (Trace)
open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations machineWith machineWidthWith)
open Vacua.Print (volumeRule gateFee registerRule)
open ClockLift.Device (gatesWith)
variable {P : Polynomial ℕ}

theorem paymentWith [FourierSchur.MainInstall.Fits engine] (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J B : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let D := ClockLift.Device.gatesWith A a z
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFeeWith (registerRule A a) +
        Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    let b := K * (2*Y+F+2*Y).eval L
    let V := rowWith A C a dual (memory a) (Vacua.Print.extra A a T) B (machineWith A C a dual ha₀ T Z Q J) z
    machineWidthWith A C a dual T z ≤ K*((2:Polynomial ℕ)*Y).eval L ∧
      ∀ i, Visit.budget (trigger D) 0 (V i) n b ∧
        Visit.budget (dagger (trigger D)) 0 (dagger (V i)) n b ∧
        Visit.Paid (twin D) (V i) n b := by
  obtain ⟨hW,_,v,hv,hv₀,_⟩ := ActiveKeys.machine_feeWith A C a dual ha₀ Q J z hA ha hL hd hD hK
    hk hl hR ht hq hb
  have he := hv₀.trans_le (Nat.add_le_add_right hv _)
  dsimp only
  with_reducible refine ⟨hW,fun i => ?_⟩
  with_reducible exact (chargedWith (z:=z) (D:=ClockLift.Device.gatesWith A a z) (K:=Fan.Request.limit z)
    (L:=Fan.Request.level z) (k:=invocations A C a dual z) (A:=A) (C:=C) (a:=a) (dual:=dual) (M:=memory a)
    (W:=Vacua.Print.extra A a T) (U:=machineWith A C a dual ha₀ T Z Q J)
    _ _ hW
    (ActiveKeys.machine_traceWith A C a dual ha₀ T Z Q J z).1 he B i)

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortFan -/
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

def devicesWith (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c)) (Q : Loaders A r a) : machineRowsWith A r a T :=
  fun dual => physicalWith (fanAccuracy A r) a dual ha T Z (Q dual) alphabet (fraction A r)

theorem devices_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {Q : Loaders A r a} (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) (d : Bool) :
    Uniform parameters _ (indexed (devicesWith A r a ha T Z Q d)) :=
  (physical_uniformWith (fanAccuracy A r) a d ha (Q d) ht hz (hq d) alphabet_fast
    (fraction_fast A r)).2.1

theorem printedWith [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (ha : 0 ≤ a)
    {Q : Loaders A r a} (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) :
    let V := machineCircuitWith hA r a T (devicesWith A r a ha T Z Q)
    Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
    Uniform parameters _ (fun z => dagger (V z)) :=
  ⟨Query.Wire.machineSize_fastWith A r a ht,Query.Wire.machineCircuit_uniformWith
    (V:=devicesWith A r a ha T Z Q) hA ht (devices_uniformWith A r a ha ht hz hq)⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortMarked -/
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

def targetWith (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  trigger (ClockLift.Device.gatesWith (fanAccuracy A r) a (fan z))

open Vacua.Print (volumeRule gateFee registerRule)
theorem markedWith [FourierSchur.MainInstall.Fits engine] (A : ℝ) (r : ℕ) (a : ℝ) (ha₀ : 0 ≤ a) (hA : 0 ≤ A)
    (ha : (power countPower:ℝ) ≤ a) (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ R : Bool → Polynomial ℕ, ∀ {Q : Loaders A r a} (z : ℕ),
    floorLevel A r a ≤ height z → 1 ≤ ambient z →
    (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
    ∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))) → ∀ i,
    Visit.budget (targetWith A r a z) 0 (devicesWith A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (R d).eval (height z)) := by
  let R (dual : Bool) : Polynomial ℕ :=
    let A := fanAccuracy A r
    let C := precisionFactor a
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFeeWith (registerRule A a) +
        Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    2*Y+F+2*Y
  refine ⟨R,?_⟩
  intro Q z hl hd hD hK d hq i
  obtain ⟨_,hL,hR,ht⟩ := machine_ready (threshold_fan hl)
  obtain ⟨hk,hj⟩ := Query.Wire.fanData_bounds z
  have hp := paymentWith (fanAccuracy A r) (precisionFactor a) a d ha₀ (Q d) alphabet
    (fraction A r) (fan z) (Query.Wire.fanAccuracy_pos hA r) ha hL
    (by rw [fan_dim]; exact hd) (by rw [fan_dim,fan_level]; exact hD)
    (by rw [fan_limit,fan_level]; exact hK) hk hj hR ht hq hb
  rw [← fan_limit,← fan_level]
  unfold calls targetWith devicesWith physicalWith
  with_reducible exact (hp.2 i).1

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortValid -/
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

theorem physical_validWith (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : 2^Physical.field z.unpair.1 ≤ sites z) (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (d : Bool) (hq : Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    {b : ℕ} (hp : ∀ i, Visit.budget (targetWith A r a z) 0 (devicesWith A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) b) :
    valid (u:=machineWorkWith A r a T d z) (b:=supplyBits A r z)
      (targetWith A r a z) 0 (calls A r a z d) b
      (Query.Wire.cutoff_fits z) (Query.Wire.ambient_fits z) (actual_fits ha hl hD) d
      (Real.exp (-(fanAccuracy A r)*height z))
      (fun i => machineRowWith A r a T (devicesWith A r a ha₀ T Z Q) d z i.val) := by
  have hh : base (fan z) ≤ Query.Wire.machineWidthWith A r a T d z :=
    fitsWith (fanAccuracy A r) a d T (fan z)
  refine Query.Wire.machineRow_validWith (Z:=targetWith A r a z) (d:=0) (q:=calls A r a z d) (B:=b)
    (devicesWith A r a ha₀ T Z Q) z d (show alphabet (fan z) = cutoff z from fan_cutoff z)
    (fan_fraction A r z) (alphabet_le z) (source_fits ha hl hD) (actual_fits ha hl hD)
    hh (fun i => hp i.val) ?_
  intro i v
  have e := physical_boundWith (fanAccuracy A r) a d ha₀ (Q d) alphabet (fraction A r) (fan z)
    hq hz (Query.Wire.fanAccuracy_pos hA r) ha (machine_ready (threshold_fan hl)).1
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_dim]; exact hd)
    (by rw [fan_limit,fan_exponent]; exact hk)
    (alphabet_le z) (fraction_room ha₀ A r z) (source_fits ha hl hD) i v
  dsimp only
  rw [← fan_level]
  unfold devicesWith
  with_reducible exact e.1

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortCombined -/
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

theorem combinedWith (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hq : ∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    {R : Bool → Polynomial ℕ}
    (hp : ∀ d i, Visit.budget (targetWith A r a z) 0 (devicesWith A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (R d).eval (height z))) :
    let F := machineCircuitWith hA r a T (devicesWith A r a ha₀ T Z Q) z
    Query.Wire.sides (fun _ => targetWith A r a z) (fun _ => 0)
      (inUse A r a z) (spent A r z R) F ∧
    arrived F (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z)) := by
  have hL : allSizes (Query.Wire.budget A r) 1 ≤ height z :=
    (max_le_iff.mp (max_le_iff.mp hl).1).1
  unfold inUse spent
  with_reducible exact (Query.Wire.machineTerminalWith
    (V:=devicesWith A r a ha₀ T Z Q) (device:=fun _ => targetWith A r a z) (dep:=fun _ => 0)
    (calls:=calls A r a z) (cost:=fun d => sites z*(R d).eval (height z))
    hA hL (actual_fits ha hl hD)
    (fun d => physical_validWith hA ha₀ ha hl hd hD hk hz d (hq d) (hp d)))

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortLayout -/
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

open Vacua.Print (topRule spaceFeeWith volumeRule registerRule)

theorem widthWith [FourierSchur.MainInstall.Fits engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ X : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
      machineSizeWith A r a T z ≤ sites z * X.eval (height z) := by
  refine ⟨7*(topRule (fanAccuracy A r) (precisionFactor a) a true +
    volumeRule * spaceFeeWith (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P) + 2*(topRule (fanAccuracy A r) (precisionFactor a) a false +
    volumeRule * spaceFeeWith (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P),?_⟩
  intro z hl hd hD hK
  have ht (c : ℕ) (hc : 2 ≤ c) : T c ≤ P.eval c :=
    (Nat.le_add_right _ _).trans (hb c hc)
  with_reducible exact (Query.Wire.machineSize_boundWith hA ha (max_le_iff.mp hl).1 hd hD hK ht)

theorem billedWith (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (R : Bool → Polynomial ℕ) {n : ℕ} {F : Circuit n}
    (hs : Query.Wire.sides (fun _ => targetWith A r a z) (fun _ => 0)
      (inUse A r a z) (spent A r z R) F) :
    let l := List.replicate (uses A r a z) (sizeCall z)
    let lib := Visit.parts (targetWith A r a z) (sizeCall z) 0
    ∃ g ≤ sites z * (Query.Wire.halfRule (R true)+Query.Wire.halfRule (R false)).eval (height z),
      QueryPhysical.Billed lib F g l ∧ QueryPhysical.Billed lib (dagger F) g l := by
  unfold inUse spent at hs
  obtain ⟨g,hg,hf,hr⟩ := Query.Wire.same_bill hs (sizeCall z)
  exact ⟨g,hg.trans (both_fees hA ha hl hD R),hf,hr⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortDense -/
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

theorem denseWith [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSizeWith A r a T z), ∃ X F S : Polynomial ℕ,
      Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let b := sizeCall z
        let lib := Visit.parts (targetWith A r a z) b 0
        let l := List.replicate (uses A r a z) b
        machineSizeWith A r a T z ≤ K*X.eval L ∧
        ambient z * b ≤ K*(ActiveKeys.radiusRule countPower).eval L ∧
        QueryPhysical.squares l ≤ K*S.eval L ∧
        (∃ g ≤ K * F.eval L, QueryPhysical.Billed lib (V z) g l ∧
          QueryPhysical.Billed lib (dagger (V z)) g l) ∧
        arrived (V z) (Query.Wire.precision A r z) K (ambient z) (cutoff z)
          (Real.exp (-(Query.Wire.budget A r)*L)) := by
  have ha₀ : 0 ≤ a := le_trans (Nat.cast_nonneg _) ha
  obtain ⟨Q,hq,hr⟩ := loaders A r a
  obtain ⟨R,hR⟩ := markedWith A r a ha₀ hA ha hb
  obtain ⟨S,hS⟩ := all_calls hA r a
  obtain ⟨X,hX⟩ := widthWith hA r ha hb
  obtain ⟨hw,hf,hi⟩ := printedWith hA ha₀ ht hu hq
  refine ⟨machineCircuitWith hA r a T (devicesWith A r a ha₀ T Z Q),X,
    Query.Wire.halfRule (R true) + Query.Wire.halfRule (R false),S,hw,hf,hi,?_⟩
  intro z hl hd hD hK hk L K b lib l
  have hq₀ := hr z hl hd
  have hp := combinedWith (Q:=Q) (R:=R) hA ha₀ ha hl hd hD hk hz hq₀
    (fun d => hR z hl hd hD hK d (hq₀ d))
  exact ⟨hX z hl hd hD hK,max_call hk,
    (Visit.parts_weight (uses A r a z) b).trans_le (hS z hl hd),billedWith hA ha hl hD R hp.1,hp.2⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Main Install Rate
section

/-! The sparse side and the selected dense program share one printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- PulseSlotWireArrivedMachine -/
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
variable [engine : FourierSchur.MainInstall.Source]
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

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

variable {u : ℝ}
attribute [local irreducible] machineWorkWith dataWidth live Query.spanSize

theorem machine_liveWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    size (precision A r z) (sites z) (Nat.clog 2 (cutoff z)) ≤ machineSizeWith A r u T z :=
  route_le (p:=high z) (w:=low z) (Nat.add_sub_of_le (bits_fit (cutoff_fits z))).symm
    (fits_size (precision A r z) (dataWidth (sites z) (high z) (low z))
      (fun i => machineWorkWith A r u T i z))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

/- PulseSlotPortPrice -/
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

theorem target_boundWith (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hK : (sites z:ℝ) ≤ Real.exp (a*height z)) :
    (targetWith A r a z).length ≤
      30*(64000000000000*(sizeCall z)^5*((registerRule (fanAccuracy A r) a + fee.overhead.comp (registerRule (fanAccuracy A r) a)).eval (height z))^3) := by
  have hm := (Vacua.Print.magnitude (z:=fan z) (Query.Wire.fanAccuracy_pos hA r) ha
    (machine_ready (threshold_fan hl)).2.1
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_limit,fan_level]; exact hK)).2
  have hv := fee.pay (fanAccuracy A r) a (fan z)
    (Vacua.Print.precision_positive (fanAccuracy A r) a (fan z)) hm
  have he := hv
  have ht := digits_le (fanAccuracy A r) a (fan z)
  rw [fan_level] at ht
  rw [Polynomial.eval_add,Polynomial.eval_comp]
  unfold targetWith sizeCall
  exact (trigger_bound _).2.trans (Nat.mul_le_mul_left 30
    (he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add ht (SmallCost.eval_mono fee.overhead ht)) 3))))

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortScale -/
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

theorem uniform_priceWith (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ R : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
      2^Physical.field z.unpair.1 ≤ sites z → ∀ u, sites z ≤ ambient z * u →
      Priced (Visit.parts (targetWith A r a z) (sizeCall z) 0) (u^3 * R.eval (height z)) := by
  refine ⟨30*(64000000000000*(ActiveKeys.radiusRule countPower)^3*
    (registerRule (fanAccuracy A r) a + fee.overhead.comp (registerRule (fanAccuracy A r) a))^3),?_⟩
  intro z hl hd hD hK hk u hu
  with_reducible exact (factor_bill (ActiveKeys.radiusRule countPower)
    (registerRule (fanAccuracy A r) a + fee.overhead.comp (registerRule (fanAccuracy A r) a)) (targetWith A r a z)
    (target_boundWith hA ha hl hD hK) (short hd hk hu))

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortMenu -/
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
variable [fee : FourierSchur.MainInstall.Fee engine]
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
variable {D L M₀ : ℕ}

def menuWith (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) : Library :=
  fun n b U => ∃ z, active A r a M₀ D L z ∧ Visit.parts (targetWith A r a z) (sizeCall z) 0 n b U

theorem transferWith {n g : ℕ} {V : Circuit n} {l : List ℕ}
    (h : active A r a M₀ D L z)
    (hb : Billed (Visit.parts (targetWith A r a z) (sizeCall z) 0) V g l) :
    Billed (menuWith A r a M₀ D L) V g l := by
  induction hb with
  | gates c => exact .gates c
  | call h₀ => exact .call ⟨z,h,h₀⟩
  | seq _ _ i j => exact .seq i j

include fee
theorem price_menuWith (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ R : Polynomial ℕ, ∀ M₀ D L u, M₀ ≤ D*u →
      Priced (menuWith A r a M₀ D L) (u^3 * R.eval L) := by
  obtain ⟨R,hR⟩ := uniform_priceWith hA r ha
  refine ⟨R,?_⟩
  rintro M₀ D L u hu n b V ⟨z,h,hb⟩
  obtain ⟨hl,hd,hD,hK,hk⟩ := inputs h
  obtain ⟨rfl,rfl,hm,_⟩ := h
  exact hR z hl hd hD hK hk u (hm.trans hu) n b V hb

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortOrdered -/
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

theorem menu_closedWith (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) :
    closesUnderWires (menuWith A r a M₀ D L) := by
  rintro m t V ⟨z,h,hv⟩ e
  exact ⟨z,h,parts_close _ _ _ hv e⟩

theorem orderedWith [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSizeWith A r a T z), ∃ X F S : Polynomial ℕ,
      Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let b := sizeCall z
        let lib := Visit.parts (targetWith A r a z) b 0
        let l := List.replicate (uses A r a z) b
        machineSizeWith A r a T z ≤ K*X.eval L ∧
        ambient z * b ≤ K*(ActiveKeys.radiusRule countPower).eval L ∧
        QueryPhysical.squares l ≤ K*S.eval L ∧
        (∃ g ≤ K * F.eval L, Billed lib (V z) g l ∧
          Billed lib (dagger (V z)) g l) ∧
        nativeWorks (V z) (Query.Wire.precision A r z) K (cutoff z) (ambient z)
          (Real.exp (-(Query.Wire.budget A r)*L)) := by
  obtain ⟨V,X,F,S,hw,hf,_,h⟩ := denseWith hA r ha ht hu hb hz
  have hh := generated_order (I:=Query.Wire.precision A r) (J:=sites) (T:=cutoff)
    (S:=machineSizeWith A r a T) (F:=V) (Query.Wire.precision_fast A r)
    hw (machine_liveWith A r a T) hf
  refine ⟨fun z => nativeOrder (j:=cutoff z) (machine_liveWith A r a T z) (V z),
    X,F,S,hw,hh.1,hh.2,?_⟩
  intro z hl hd hD hK hk
  obtain ⟨h₁,h₂,h₃,⟨g,hg,hg₁,hg₂⟩,he⟩ := h z hl hd hD hK hk
  obtain ⟨_,hv,hi,hw'⟩ := he.native_paid hg₁ hg₂ (parts_close _ _ _)
  exact ⟨h₁,h₂,h₃,⟨g,hg,hv,hi⟩,hw'⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortTranscript -/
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

theorem record_stepWith {n g : ℕ} {V : Circuit n} (X F S : Polynomial ℕ)
    (h : active A r a M₀ D L z)
    (hx : n ≤ sites z*X.eval (height z))
    (hg : g ≤ sites z*F.eval (height z))
    (hs : squares (List.replicate (uses A r a z) (sizeCall z)) ≤ sites z*S.eval (height z))
    (hf : Billed (Visit.parts (targetWith A r a z) (sizeCall z) 0) V g
      (List.replicate (uses A r a z) (sizeCall z)))
    (hi : Billed (Visit.parts (targetWith A r a z) (sizeCall z) 0) (dagger V) g
      (List.replicate (uses A r a z) (sizeCall z)))
    (he : nativeWorks V (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    recorded (menuWith A r a M₀ D L) V (callBits L (A+4+6) 1 r) (sites z) (cutoff z) D
      ((X+F+S+ActiveKeys.radiusRule countPower).eval L)
      (Real.exp (-(Query.Wire.budget A r)*L)) (List.replicate (uses A r a z) (sizeCall z)) := by
  obtain ⟨_,hd,_,_,hk⟩ := inputs h
  obtain ⟨hw,hg₀,hs₀,hm⟩ := enough X F S (ActiveKeys.radiusRule countPower) hx hg hs
  have ha := letters hd hk hm (uses A r a z)
  rw [h.1] at hw hg₀ hs₀
  rw [h.1,h.2.1] at ha
  rw [raw_width h,h.2.1,h.1] at he
  have lift {n g : ℕ} {Q : Circuit n} {l : List ℕ}
      (hb : Billed (Visit.parts (targetWith A r a z) (sizeCall z) 0) Q g l) :
      Billed (menuWith A r a M₀ D L) Q g l := by
    induction hb with
    | gates c => exact .gates c
    | call h₀ => exact .call ⟨z,h,h₀⟩
    | seq _ _ i j => exact .seq i j
  exact ⟨he,hw,⟨g,hg₀,lift hf,lift hi⟩,hs₀,ha⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Main Tensor Standard
section

/-! Installation of the physical count encoder, rational matrix product
and reversible Taylor shear. The exponent can always be capped at three. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
variable {τ : ℝ}

def standard (F : MainShear.Family τ) : Shears τ where
  shearWidth D {a p κ} ha hp hk l d := MainHorner.shearWidth F D ha hp hk l d
  shear D {a p κ} ha hp hk l d := MainHorner.shear F D ha hp hk l d
  shear_ok D {a p κ L} [NeZero L] {A c R} ha hp hk d hl hA hL hn he :=
    MainHorner.shear_ok F D ha hp hk d hl hA hL hn he
  shear_cost D hτ := MainHorner.shear_cost F D hτ
  shearWidth_fast D {l f u e r} hL hf hp hκ hd ha h₁ hk :=
    MainHorner.shearWidth_fast F D hL hf hp hκ hd ha h₁ hk
  shear_print D {l f u e r} hL hf hp hκ hd ha h₁ hk hv :=
    MainHorner.shear_print F D hL hf hp hκ hd ha h₁ hk hv

def physical (hτ : Rank.omega < τ) : Shears (min τ 3) :=
  standard (Classical.choice (MainShear.uniform_product (dispatch_exponent hτ)))

def countDriver : MainCount.Driver := SmallUniform.mdDriver

end FourierSchur.MainTensor

end
end
