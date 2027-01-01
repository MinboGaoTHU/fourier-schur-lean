import FourierSchur.CircuitAssembly.Dense08
import FourierSchur.PulseCircuits.PortIntro

-- Main Install Dense10
section

/-! Dense pulse assembly with the physical tensor provider selected at the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section

/- OriginalAlphabetActiveKeysMachineFee -/
namespace FourierSchur.OriginalAlphabet.ActiveKeys
variable [engine : FourierSchur.MainInstall.Source]
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gatesWith)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

open Control
open ShuffleLift (slot)
open PulseSlot.Variable.Physical
open DigitalPulse.Edge.Guard (Trace)

open PulseSlot.Variable (registerPair)
open Control (flat)

open PulseGrid (extendCircuit extend_action extend_length)
variable {w : ℕ}

open PulseSlot.Variable.Physical (digits)
variable {j : ℕ}

open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
variable {Z H O J W : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlusWith A C a dual M z (W z))}

open PulseSlot.Variable (Sectors occupied)
variable {ι : Type*}

open PulseSlot.Variable.Restrict (Raw act)
open PulseSlot.Signed (duration)
open Retained (State evolution)

open PulseSlot.Variable.Physical.Vacua
open PulseSlot.Variable.Physical.Vacua.Print (memory registerRule volumeRule gateFee)
attribute [local irreducible] Nat.unpair
attribute [local irreducible] Fan.Request.input Fan.Request.limit Fan.Request.level
attribute [local irreducible] Rack.localBits Rack.groupBits Fan.Request.dim
variable {T : ℕ → ℕ} {Z₀ : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem machine_feeWith [FourierSchur.MainInstall.Fits engine] (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z₀ c).length ≤ P.eval c) :
    let U := machineWith A C a dual ha₀ T Z₀ Q J z
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let D := trigger (gatesWith A a z)
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFeeWith (registerRule A a) +
      Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*parityRule + Y +
      (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    let B := K * F.eval L
    machineWidthWith A C a dual T z ≤ K * ((2:Polynomial ℕ)*Y).eval L ∧
      n * (2^localBits z)^2 ≤ K * (Series.totalPoly A C a dual).eval L ∧
      ∃ b ≤ B, U.length = b + n*D.length ∧ (dagger U).length = b+n*(dagger D).length := by
  intro U K L n D Y F B
  have hS := Vacua.stackWith A C a dual ha₀ hA ha z hk hl hL hd hD hK hb
  dsimp only at hS
  rw [dagger_cost] at hS
  let V := entranceWith A C a dual ha₀ T Z₀ z
  let w := Vacua.Print.extra A a T z
  have hv : widthPlusWith A C a dual (Vacua.Print.memory a) z w + V.length + V.length ≤
      K * Y.eval L := by
    unfold K L Y V w
    with_reducible exact hS
  have he : U.length ≤ B + n * D.length := by
    unfold U machineWith B F n D K L
    with_reducible exact (guarded_feeWith (Vacua.Print.memory a) Q z w (J z) V hA ha hL hd hD hK
      hk hl hR ht hq Y hv)
  with_reducible exact (machine_costs (K:=K) (L:=L) (v:=allowanceWith A C a dual T z)
    (m:=annotations A C z) (n:=n) (q:=(2^localBits z)^2) (Y:=Y) (F:=F)
    (W:=Series.totalPoly A C a dual) (U:=U) (D:=D) (s:=V.length) hv
    (annotations_leWith A C a dual (Vacua.Print.memory a) z w) (tensors A C a dual z hL hd)
    (machine_traceWith A C a dual ha₀ T Z₀ Q J z).1 he)

end FourierSchur.OriginalAlphabet.ActiveKeys

/- PulseSlotWireMachineReady -/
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

abbrev machineRowsWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) :=
  ∀ dual x, ℕ → Circuit (ActiveKeys.machineWidthWith (fanAccuracy A r) (Vacua.precisionFactor u) u dual T x)

def machineRowWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : machineRowsWith A r u T) (dual : Bool) (z i : ℕ) :
    Circuit (dataWidth (sites z) (high z) (low z)+machineWorkWith A r u T dual z) :=
  relocate (machine_splitWith A r u T dual z).symm (V dual (fan z) i)

theorem machineRow_uniformWith {V : machineRowsWith A r u T}
    (hv : Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters _ (indexed (machineRowWith A r u T V dual)) :=
  relocated_indexed (I:=machineWidthWith A r u T dual)
    (J:=fun z => dataWidth (sites z) (high z) (low z)+machineWorkWith A r u T dual z)
    (F:=fun z => V dual (fan z)) (fun z => (machine_splitWith A r u T dual z).symm)
    (indexed_reindex hv fan_fast)

def machineCircuitWith (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ)
    (V : machineRowsWith A r u T) (z : ℕ) :=
  output (U:=machineWorkWith A r u T) hA r (machineRowWith A r u T V) z

def machineSizeWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  sizeAt (precision A r z) (sites z) (high z) (low z) (fun i => machineWorkWith A r u T i z)

theorem machineSize_fastWith [FourierSchur.MainInstall.FastWidth engine] (A : ℝ) (r : ℕ) (u : ℝ) (ht : Fast T) : Fast (machineSizeWith A r u T) :=
  size_fast (U:=machineWorkWith A r u T) (precision_fast A r) sites_fast high_fast low_fast
    (machineWork_fastWith A r u ht)

theorem machineCircuit_uniformWith [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) {V : machineRowsWith A r u T} (ht : Fast T)
    (hv : ∀ dual, Generation.Uniform parameters _ (indexed (V dual))) :
    Generation.Uniform parameters (machineSizeWith A r u T) (machineCircuitWith hA r u T V) ∧
    Generation.Uniform parameters (machineSizeWith A r u T) (fun z => dagger (machineCircuitWith hA r u T V z)) :=
  output_uniform (U:=machineWorkWith A r u T) hA r (machineRowWith A r u T V)
    (machineWork_fastWith A r u ht) (fun dual =>
      machineRow_uniformWith (V:=V) (dual:=dual) (hv dual))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

/- PulseSlotPortMachine -/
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

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (spanWith A C a dual M z (W z))}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

def physicalWith (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c))
    (Q : Tape.Loader A (precisionFactor a) a dual) (J B : ℕ → ℕ) :=
  rowWith A (precisionFactor a) a dual (memory a) (Vacua.Print.extra A a T) B
    (ActiveKeys.machineWith A (precisionFactor a) a dual ha₀ T Z Q J)

abbrev fitsWith (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  fitBaseWith A (precisionFactor a) a dual (memory a) z (Vacua.Print.extra A a T z)

theorem physical_uniformWith [FourierSchur.MainInstall.FastWidth engine] (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual)
    (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) (hb : Fast B) :
    let V := physicalWith A a dual ha₀ T Z Q J B
    Fast (ActiveKeys.machineWidthWith A (precisionFactor a) a dual T) ∧
      Uniform parameters _ (indexed V) ∧
      Uniform parameters _ (indexed (fun z i => dagger (V z i))) := by
  obtain ⟨hn,hu,_⟩ := ActiveKeys.machine_uniformWith ha₀ ht hz hq hj
  exact ⟨hn,row_uniformWith (A:=A) (C:=precisionFactor a) (a:=a) (dual:=dual)
    (Vacua.Print.memory_fast a) (Vacua.Print.extra_fast A a ht) hb hu⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotPortAction -/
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

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (spanWith A C a dual M z (W z))}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

theorem physical_boundWith (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J B : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hdense : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    (hj : J z ≤ Fan.Request.dim z)
    (hb : B z ≤ precision A (precisionFactor a) z)
    (hc : matchesDim z (J z)) (i : Fin (B z+2)) (v : SourceSpace z (J z)) :
    let F := physicalWith A a dual ha₀ T Z Q J B z i.val
    let E := packet (hj.trans (has_room z)) (has_room z) hc
    let y := Restrict.act dual (weight (B z) i) v
    let ε := ‖v‖ * Real.exp (-A*Fan.Request.level z)
    ‖defect F (fitsWith A a dual T z) (E v) (E y)‖ ≤ ε ∧
    ‖defect (dagger F) (fitsWith A a dual T z) (E y) (E v)‖ ≤ ε := by
  dsimp only [physicalWith,fitsWith]
  have h := ActiveKeys.machine_boundWith A a dual ha₀ Q J z hQ hz hA ha hL hd hd₁ hdense hj
  unfold ActiveKeys.assemblyWith at h
  with_reducible exact (translateWith (A:=A) (C:=precisionFactor a) (a:=a) (dual:=dual)
    (M:=memory a) (W:=Vacua.Print.extra A a T)
    (U:=ActiveKeys.machineWith A (precisionFactor a) a dual ha₀ T Z Q J)
    (hj.trans (has_room z)) (has_room z) hc hb i v (Real.exp (-A*Fan.Request.level z)) h)

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotWireMachineSize -/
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
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

theorem machineSize_eqWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    machineSizeWith A r u T z =
      1+4*(fanData z+(2*precision A r z+4)) +
        machineWidthWith A r u T true z + machineWidthWith A r u T false z := by
  rw [← machine_splitWith,← machine_splitWith]
  unfold machineSizeWith sizeAt Size live spanSize fanData
  ring

theorem annotation_fitWith (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    fanData z + (2*fanBits A r u z+4) ≤ fanWidthWith A r u T dual z := by
  rw [← fan_annotations]
  exact ActiveKeys.annotations_leWith _ _ u dual (Vacua.Print.memory u) (fan z)
    (Vacua.Print.extra _ u T (fan z))

theorem machineSize_leWith (hA : 0 ≤ A) (hu : 0 ≤ u) (r : ℕ) (T : ℕ → ℕ) (z : ℕ) :
    machineSizeWith A r u T z ≤ 7*fanWidthWith A r u T true z + 2*fanWidthWith A r u T false z := by
  rw [machineSize_eqWith]
  have hd := annotation_fitWith A r u T true z
  have hb := fanBits_strict hA hu r z
  have hp := machineWidth_boundWith A r u T true z
  have hn := machineWidth_boundWith A r u T false z
  omega

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

/- PulseSlotWireMachineValid -/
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

theorem machineRow_validWith (V : machineRowsWith A r u T) (z : ℕ) (dual : Bool)
    (ej : j = cutoff z) (eb : b = supplyBits A r z)
    (hj : j ≤ Fan.Request.dim (fan z))
    (hc₀ : Fits (groupBits (fan z)) (localBits (fan z)) (Fan.Request.limit (fan z)) j
      (Fan.Request.dim (fan z)))
    (hc : Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (h : dataWidth (Fan.Request.limit (fan z)) (groupBits (fan z)) (localBits (fan z)) ≤
      machineWidthWith A r u T dual z)
    (hp : ∀ i : Fin (b+2), Visit.budget Z d (V dual (fan z) i.val) q B)
    (hv : ∀ (i : Fin (b+2)) (v : ActiveKeys.SourceSpace (fan z) j),
      let E := packet (hj.trans (Vacua.has_room _)) (Vacua.has_room _) hc₀
      ‖defect (V dual (fan z) i.val) h (E v) (E (act dual (weight b i) v))‖ ≤ ‖v‖*δ) :
    valid (u:=machineWorkWith A r u T dual z) (b:=supplyBits A r z) Z d q B
      (cutoff_fits z) (ambient_fits z) hc dual δ (fun i => machineRowWith A r u T V dual z i.val) := by
  unfold machineRowWith
  delta machineWidthWith
  have e := machine_splitWith A r u T dual z
  unfold machineWidthWith at h e
  with_reducible exact (reframe (Z:=Z) (d:=d) (q:=q) (B:=B) (dual:=dual) (δ:=δ)
    (fan_limit z) (fan_group z) (fan_local z) (fan_dim z) ej eb
    e (cutoff_fits z) (ambient_fits z) hc h
    (hj.trans (Vacua.has_room _)) (Vacua.has_room _) hc₀ (V dual (fan z)) hp hv)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

/- PulseSlotPortCharge -/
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

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (spanWith A C a dual M z (W z))}

open DigitalPulse.Edge.Guard (Trace primitive)
open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger)

theorem write_costWith (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ) (z i : ℕ) :
    (writeWith A C a dual M W B z i).length ≤ spanWith A C a dual M z (W z) := by
  erw [writeWith,load_lengthWith]
  have ht : 2*precision A C z+4 ≤ annotations A C z := Nat.le_add_left _ _
  exact (Query.Wire.load_length _ _ _).trans (ht.trans (Nat.le_add_left _ _))

theorem chargedWith {n k K L : ℕ} {D : Circuit n} (X F : Polynomial ℕ)
    (hm : spanWith A C a dual M z (W z) ≤ K*X.eval L)
    (ht : Trace (trigger D) (U z) k)
    (hf : (U z).length ≤ K*F.eval L+k*(trigger D).length) (B : ℕ → ℕ) (i : ℕ) :
    let V := rowWith A C a dual M W B U z i
    let b := K*(X+F+X).eval L
    Visit.budget (trigger D) 0 V k b ∧
    Visit.budget (dagger (trigger D)) 0 (dagger V) k b ∧
    Visit.Paid (twin D) V k b := by
  exact ActiveKeys.trace_charged_le (closed_trace ht _)
    (closed_cost X F hm hf _ (write_costWith A C a dual M W B z i))

end FourierSchur.PulseSlot.Variable.Physical.Digit

/- PulseSlotWireMachineBudget -/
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
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

open Vacua.Print (topRule volumeRule spaceFeeWith registerRule)
attribute [local irreducible] topRule Vacua.Print.overhead

theorem fanWidth_leWith [FourierSchur.MainInstall.Fits engine] (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ u)
    (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u * height z))
    (hK : (sites z:ℝ) ≤ Real.exp (u * height z))
    (hb : ∀ c, 2 ≤ c → T c ≤ R₀.eval c) (dual : Bool) :
    fanWidthWith A r u T dual z ≤ sites z * ((topRule (fanAccuracy A r) (Vacua.precisionFactor u) u dual +
      volumeRule * spaceFeeWith (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)).eval (height z) := by
  have hu : 0 ≤ u := le_trans (Nat.cast_nonneg _) ha
  have he := Vacua.stackWith (fanAccuracy A r) (Vacua.precisionFactor u) u dual hu
    (P:=R₀) (T:=T) (Z:=fun _ => []) (fanAccuracy_pos hA r) ha (fan z)
    (fanData_bounds z).1 (fanData_bounds z).2
    (by rw [fan_level]; exact fan_lower hl) (by rw [fan_dim]; exact hd)
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_limit,fan_level]; exact hK)
    (fun c hc => hb c hc)
  rw [fan_limit,fan_level] at he
  dsimp only at he
  rw [fanWidthWith]
  exact trimSum he

theorem machineSize_boundWith [FourierSchur.MainInstall.Fits engine] (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ u)
    (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u * height z))
    (hK : (sites z:ℝ) ≤ Real.exp (u * height z))
    (hb : ∀ c, 2 ≤ c → T c ≤ R₀.eval c) :
    machineSizeWith A r u T z ≤ sites z * (7*(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u true +
      volumeRule * spaceFeeWith (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀) + 2*(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u false +
      volumeRule * spaceFeeWith (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)).eval (height z) := by
  have hu : 0 ≤ u := le_trans (Nat.cast_nonneg _) ha
  have h := fanWidth_leWith hA ha hl hd hD hK hb
  exact stackJoin (U:=(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u true +
      volumeRule * spaceFeeWith (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)) (V:=(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u false +
      volumeRule * spaceFeeWith (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀))
    (L:=height z) (K:=sites z) (machineSize_leWith hA hu r T z) (h true) (h false)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
