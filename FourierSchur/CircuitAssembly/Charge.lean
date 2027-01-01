import FourierSchur.TensorPowers.Diagonal
import FourierSchur.CircuitAssembly.Dense06
import FourierSchur.CircuitAssembly.Dense11
import FourierSchur.Gaussian.RowCircuit
import FourierSchur.Workspace.Rate
import FourierSchur.Hecke.BasisChange
import FourierSchur.Recursion.Direct

-- Main Install Charge
section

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
      outside hτ S z d + children S z d :=
  MainTensor.gate_equation (physical hτ) countDriver psRoot (cap z) (Tensor.positive d)
    (fractionAt d) (S z) d

theorem exact_length (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    (program hτ S A a z).length = 2*(d+1) + (outside hτ S z d + children S z d) := by
  intro d
  rw [program,Tensor.length,raw_length]

theorem local_price :
    ∃ G, IsPolynomial G ∧ ∀ (S : ℕ → ℕ) (z d : ℕ),
      (outside hτ S z d:ℝ) ≤
        ((((capacity z)^2/max 1 (S z):ℕ):ℝ)+2) *
          ((capacity z:ℝ)^(min τ 3) * (G (Tensor.radius z d):ℝ)) := by
  obtain ⟨G,hG,h⟩ := MainTensor.outside_cost (physical hτ) countDriver (MainTensor.dispatch_exponent hτ)
  exact ⟨G,hG,fun S z d => h (v:=d) (R:=Tensor.radius z d) (cap z) (S z)
    (le_max_right ..) (le_max_left ..)⟩

theorem width_exact (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    Tensor.width (physical hτ) countDriver psRootExtra S 0 A a z =
      Tensor.rawWidth (physical hτ) countDriver psRootExtra S z (depth A a z) + 1 := by
  simp only [Tensor.width,Meter.span,Tensor.allot,Polynomial.eval_zero,mul_zero,Nat.max_zero]

theorem width_bound :
    ∃ G, IsPolynomial G ∧ ∀ (S : ℕ → ℕ) (A a : ℝ) (z : ℕ),
      let R := Tensor.radius z (depth A a z)
      (Tensor.width (physical hτ) countDriver psRootExtra S 0 A a z:ℝ) ≤
        8 * (((capacity z)^2 * MainTensor.rootSpaceFee R:ℕ):ℝ) +
          (capacity z:ℝ)^(min τ 3) * (G R:ℝ) + 1 := by
  obtain ⟨G,hG,h⟩ := MainTensor.calibrated_width (physical hτ) countDriver
    (MainTensor.dispatch_exponent hτ)
  refine ⟨G,hG,?_⟩
  intro S A a z R
  have hm : Nat.clog 2 (capacity z) ≤ R := le_max_right ..
  have hd : depth A a z ≤ R := le_max_left ..
  rw [width_exact,Nat.cast_add,Nat.cast_one]
  exact add_le_add (h (B:=psRootExtra) (cap z) (S z) hm hd
    (fun _ hi => MainTensor.child_space hm hd hi)) le_rfl

theorem range_price {n b : ℕ} (U : ℕ → Circuit n) (r : ℕ) (h : ∀ i, (U i).length ≤ b) :
    ((List.range r).flatMap U).length ≤ r*b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih (h r)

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
      wiring A a z + slots z*ClockLift.Request.rounds z*(trigger T).length :=
  unit_budgetWith (engine:=E) C dual M z i hA ha hL hD hK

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
      (trigger T).length ≤ 30*(2*(d+1) + (outside hτ S z d + children S z d)) := by
  intro d T U
  let b := wiring A a z + slots z*ClockLift.Request.rounds z*(trigger T).length
  have hunit (i : ℕ) : (Segment.one A C a dual M z i T).length ≤ b :=
    unit_charge (E:=implementation hτ hS) C dual M z i hA ha hL hD hK
  have hv : (Segment.slice A C a dual M z h o T).length ≤ PulseAddress.total (level z)*b :=
    range_price (fun j => Segment.one A C a dual M z (ActiveKeys.base A a dual z h o+j) T)
      _ (fun j => hunit _)
  have hu : U.length ≤ Series.repeats A a (Fan.Request.input z) * (PulseAddress.total (level z)*b) :=
    range_price (fun _ => Segment.slice A C a dual M z h o T) _ (fun _ => hv)
  have ht := (signed_trace hτ S A C a dual M z h o).1
  have hc : U.length ≤ passes A a z * wiring A a z + Segment.calls A a z * (trigger T).length := by
    refine hu.trans_eq ?_
    unfold b passes Segment.calls
    simp only [Nat.mul_add, Nat.mul_assoc]
  obtain ⟨u,hle,he⟩ := DigitalPulse.Edge.Guard.unmarked ht hc
  refine ⟨u,hle,he,?_,(trigger_bound T).2.trans_eq ?_⟩
  · rw [dagger_cost,dagger_cost]
    exact he
  · exact congrArg (30 * ·) (exact_length hτ S A a z)

end FourierSchur.MainInstall.Execution

end
end

-- Main Install Machine
section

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
    Visit.budget (trigger D) 0 (Interlock.close R U) k (m+(U.length-k*(trigger D).length)+m) := by
  have hc : (Interlock.close R U).length ≤ m+(U.length-k*(trigger D).length)+m+
      k*(trigger D).length := by
    rw [Interlock.close_length _ _ rfl rfl]
    omega
  exact (ActiveKeys.trace_charged_le (closed_trace ht R) hc).1

def measuredFee (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c+T c)) (Q : Loaders A r a) (z : ℕ) (d : Bool) :=
  let m := ActiveKeys.machineWidthWith (fanAccuracy A r) (precisionFactor a) a d T (fan z)
  let U := ActiveKeys.machineWith (fanAccuracy A r) (precisionFactor a) a d ha T Z (Q d)
    alphabet (fan z)
  m + (U.length - calls A r a z d * (targetWith A r a z).length) + m

theorem measured_row (ha : 0 ≤ a) (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c))
    (Q : Loaders A r a) (z : ℕ) (d : Bool) (i : ℕ) :
    Visit.budget (targetWith A r a z) 0 (devicesWith A r a ha T Z Q d (fan z) i)
      (calls A r a z d) (measuredFee A r a ha T Z Q z d) := by
  have h := (ActiveKeys.machine_traceWith (fanAccuracy A r) (precisionFactor a) a d ha
    T Z (Q d) alphabet (fan z)).1
  unfold devicesWith physicalWith rowWith measuredFee targetWith calls
  exact measured h _ (write_costWith (fanAccuracy A r) (precisionFactor a) a d (memory a)
    (Vacua.Print.extra (fanAccuracy A r) a T) (fraction A r) (fan z) i)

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
      (Real.exp (-(Query.Wire.budget A r)*height z)) := by
  have hL : allSizes (Query.Wire.budget A r) 1 ≤ height z :=
    (max_le_iff.mp (max_le_iff.mp hl).1).1
  unfold inUse
  with_reducible exact (Query.Wire.machineTerminalWith
    (V:=devicesWith A r a ha₀ T Z Q) (device:=fun _ => targetWith A r a z) (dep:=fun _ => 0)
    (calls:=calls A r a z) (cost:=measuredFee A r a ha₀ T Z Q z)
    hA hL (actual_fits ha hl hD)
    (fun d => physical_validWith hA ha₀ ha hl hd hD hk hz d (hq d) (measured_row ha₀ T Z Q z d)))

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
    (ha : (power countPower:ℝ) ≤ a) : Implemented A r a := by
  obtain ⟨T,_,Z,ht,hu,_,hz⟩ := DiscreteGaussianSpec.gaussian
  have ha₀ : 0 ≤ a := le_trans (Nat.cast_nonneg _) ha
  obtain ⟨Q,hq,hr⟩ := loaders A r a
  obtain ⟨S,hS⟩ := all_calls hA r a
  obtain ⟨hw,hf,hi⟩ := printedWith hA ha₀ ht hu hq
  refine ⟨T,machineCircuitWith hA r a T (devicesWith A r a ha₀ T Z Q),S,hw,hf,hi,?_⟩
  intro z hl hd hD hk lib l
  have hp := measured_run (Q:=Q) (T:=T) (Z:=Z) hA ha₀ ha hl hd hD hk
    (fun c h => (hz c h).2) (hr z hl hd)
  refine ⟨(Visit.parts_weight (uses A r a z) (sizeCall z)).trans_le (hS z hl hd),?_,hp.2⟩
  exact ⟨_,hp.1,Query.Wire.same_bill hp.1 (sizeCall z)⟩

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
      trigger (program hτ S P (Query.Wire.fanAccuracy A r) a (Query.Wire.fan z)) := rfl

theorem dense {τ A a : ℝ} (hτ : Rank.omega < τ) {S : ℕ → ℕ} (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ P, LayoutBound hτ P ∧ Implemented (engine:=engine hτ P hs) A r a := by
  obtain ⟨P,hP⟩ := cubic hτ
  letI : Source := engine hτ P hs
  letI : FastWidth (engine hτ P hs) := fast_engine hτ P hs hP
  exact ⟨P,hP,implemented (engine:=engine hτ P hs) hA r ha⟩

end FourierSchur.MainInstall.Wide

end
end

-- Main Install Native
section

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

theorem block_length_zero (h : Block T U d) (hd : d = 0) : U.length = T.length := by
  induction h with
  | base => rfl
  | embed e _ ih => rw [place_length,ih hd]
  | rename e _ ih => rw [relabel_length,ih hd]
  | guard => contradiction

theorem charged_length (h : Billed (parts T b 0) U g l) :
    U.length = g + l.length*T.length := by
  induction h with
  | gates => simp
  | call hc =>
    rcases hc.2 with hf | hr
    · simpa using block_length_zero hf rfl
    · simpa only [dagger_cost,List.length_singleton,one_mul,zero_add] using block_length_zero hr rfl
  | seq _ _ ih hj =>
    rw [append_cost,List.length_append,Nat.add_mul,ih,hj]
    omega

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
    OnTape F T b k g := by
  have h := Visit.charged_length hf
  rw [List.length_replicate] at h
  exact ⟨hf,hi,h,(dagger_cost _).trans h⟩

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

theorem Implemented.order (h : Implemented A r a) : OrderedTape A r a := by
  obtain ⟨T,V,P,hw,hf,_,h⟩ := h
  have hh := generated_order (I:=Query.Wire.precision A r) (J:=sites) (T:=cutoff)
    (S:=machineSizeWith A r a T) (F:=V) (Query.Wire.precision_fast A r)
    hw (machine_liveWith A r a T) hf
  refine ⟨T,fun z => nativeOrder (j:=cutoff z) (machine_liveWith A r a T z) (V z),P,
    hw,hh.1,hh.2,?_⟩
  intro z hl hd hD hk
  obtain ⟨hc,⟨_,_,g,_,hg,hi⟩,he⟩ := h z hl hd hD hk
  obtain ⟨_,hv,hi',hp⟩ := he.native_paid hg hi (parts_close _ _ _)
  exact ⟨(Visit.parts_weight _ _).symm.trans_le hc,⟨g,onTape hv hi'⟩,hp⟩

omit engine in
theorem tensor_order (hτ : Rank.omega < τ) (hs : Fast S) (hA : 0 ≤ A) (r : ℕ)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ P, Wide.LayoutBound hτ P ∧ OrderedTape (engine:=Wide.engine hτ P hs) A r a := by
  obtain ⟨P,hP,h⟩ := Wide.dense hτ hs hA r ha
  exact ⟨P,hP,Implemented.order (engine:=Wide.engine hτ P hs) h⟩

omit engine in
theorem tensor_cost (hτ : Rank.omega < τ) (hs : Fast S) (P : Polynomial ℕ)
    {n z g : ℕ} {F : Circuit n}
    (h : OnTape F (targetWith (engine:=Wide.engine hτ P hs) A r a z)
      (sizeCall z) (uses A r a z) g) :
    let y := fan z
    let d := depth (fanAccuracy A r) a y
    let batch := 2*(d+1) + (Execution.outside hτ S y d + Execution.children S y d)
    F.length ≤ g + uses A r a z * (30*batch) ∧
    (dagger F).length ≤ g + uses A r a z * (30*batch) := by
  intro y d batch
  have hl : (targetWith (engine:=Wide.engine hτ P hs) A r a z).length ≤ 30*batch := by
    rw [Wide.device_exact]
    refine (trigger_bound _).2.trans_eq ?_
    rw [Wide.length,Execution.exact_length]
  rw [h.gates,h.undo]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _,
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Main Install Supply
section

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
            K * (u^3 * (G+2*(G+G*R)).eval L) := by
  obtain ⟨V,X,F,S,hw,hf,hi,h⟩ := orderedWith hA r ha ht hu hb hz
  obtain ⟨R,hR⟩ := price_menuWith hA r ha
  refine ⟨V,X+F+S+ActiveKeys.radiusRule countPower,R,hw,hf,hi,?_⟩
  intro M₀ D L hl hd hD hM lib b ε
  refine ⟨hR M₀ D L,?_⟩
  intro K j hk hm hj hs z G₀
  have h₁ : 1 ≤ L := (by decide : 1 ≤ 240).trans
    (machine_ready (max_le_iff.mp hl).2).2.1
  have ht₀ := encode h₁ hd hk hm hj hD hM hs hl
  obtain ⟨hl',hd',hD',hK',hk'⟩ := inputs ht₀
  obtain ⟨hx,_,hs₀,⟨g,hg,hu₀,hi₀⟩,he⟩ := h z hl' hd' hD' hK' hk'
  have hw₀ := record_stepWith X F S ht₀ hx hg hs₀ hu₀ hi₀ he
  have ek : sites z = K := (Query.Wire.unpack_key h₁ hk hj).2.2.1
  have ej : cutoff z = j := (Query.Wire.unpack_key h₁ hk hj).2.2.2
  change recorded lib (V z) b (sites z) (cutoff z) D G₀ ε
    (List.replicate (uses A r a z) (sizeCall z)) at hw₀
  rw [ek,ej] at hw₀
  exact ⟨hw₀,hw₀.compiles (menu_closedWith A r a M₀ D L),
    fun u hu hm' => recorded.total (G:=X+F+S+ActiveKeys.radiusRule countPower) (R:=R)
      (L:=L) hw₀ hu (hR M₀ D L u hm')⟩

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
    Issued A r a (machineSizeWith A r a T) (menuWith A r a) (fun L D K => band L D ≤ K) := by
  obtain ⟨F,G,R,hw,hf,_,hc⟩ := native_slotsWith hA r ha ht hu hb hz
  refine ⟨F,G,R,hw,hf,?_⟩
  rintro M D L ⟨hL,hd,hD,hM⟩
  obtain ⟨hp,h⟩ := hc M D L hL hd hD hM
  exact ⟨hp, fun K j hk hm hj hs => (h K j hk hm hj hs).1⟩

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
    ∃ V G R, Published A r a V G R (poolWith A r a) :=
  publish (X:=SparseFees.fanPrice A r a) (SparseFees.menu_closed A r a)
    (Digit.menu_closedWith A r a) (SparseFees.price_menu hA r ha)
    (sparse_issued hA r ha ht hu hb hz) (dense_issuedWith hA r ha ht hu hb hz)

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
    ∃ V G R, Published A r a V G R (poolWith A r a) := by
  obtain ⟨T,P,Z,ht,hu,_,hz⟩ := DiscreteGaussianSpec.gaussian
  exact supplyWith (P:=P) hA r ha ht hu (fun c h => (hz c h).1) (fun c h => (hz c h).2)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Main Install Ready
section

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
    ∃ V G R, Published A r a V G R (poolWith (engine:=s) A r a) := by
  obtain ⟨fee⟩ := hg
  letI : FastWidth s := hf
  letI : Fits s := hs
  exact gaussian_supplyWith (engine:=s) (fee:=fee) hA r ha

theorem compact_supply (F : Shears τ) (D : MainCount.Driver)
    (hτ : Rank.omega < τ) (ht : τ ≤ 3) (hc : F.Compact D)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ P V G R, Published A r a V G R (poolWith (engine:=MainTensor.pulse F D P) A r a) := by
  obtain ⟨P,hs,hf,hg⟩ := MainTensor.compact_pulse F D hτ ht hc
  exact ⟨P,publish_tensor (MainTensor.pulse F D P) hs hf hg hA r ha⟩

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

theorem runs (h : Requests U S) (z d : ℕ) : Children (diagonal U) S z d :=
  fun i hi => MainTensor.diagonal_short (U:=U) (capacity z) (h z d i hi)

theorem exact_length (S : ℕ → ℕ) (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    let l := keys (capacity z) (S z) d
    (program F D (diagonal U) S P A a z).length =
      2*(d+1) + ((raw F D MainTensor.omitted S z d).length +
        (l.map (fun i => (U i).length)).sum) := by
  intro d l
  rw [Tensor.length]
  exact congrArg (2*(d+1) + ·)
    (MainTensor.gate_equation F D U (cap z) (positive d) (fractionAt d) (S z) d)

variable (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
  (hu : Uniform params (fun x => W x.1 + B x) U) (h : Requests U S)

def installed (P : Polynomial ℕ) : Source :=
  source F D (diagonal U) P hs (MainTensor.diagonal_fast hb)
    (MainTensor.diagonal_uniform hu) (runs U h)

theorem slot_word (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) :
    (installed F D U hs hb hu h P).word A a z =
      program F D (diagonal U) S P A a z := rfl

theorem tight (hF : F.Compact D) {X : Polynomial ℕ}
    (hw : ∀ z d i, Called S z i → B (slot S z d i) ≤ (capacity z)^2*X.eval (radius z d)) :
    ∃ P, FastWidth (installed F D U hs hb hu h P) ∧ Fits (installed F D U hs hb hu h P) := by
  have hc : ChildWidth (diagonalWidth B) S X := hw
  obtain ⟨P,hP⟩ := envelope F D hF hc
  exact ⟨P,source_fast F D (diagonal U) hs (MainTensor.diagonal_fast hb)
    (MainTensor.diagonal_uniform hu) (runs U h) hP,
    source_fits F D (diagonal U) hs (MainTensor.diagonal_fast hb)
    (MainTensor.diagonal_uniform hu) (runs U h) hP⟩

theorem supply (hτ : Rank.omega < τ) (ht : τ ≤ 3) (hF : F.Compact D)
    {X Q : Polynomial ℕ}
    (hw : ∀ z d i, Called S z i → B (slot S z d i) ≤ (capacity z)^2*X.eval (radius z d))
    (hg : ∀ z d, capacity z ≤ 2^d → ∀ i, Called S z i →
      B (slot S z d i) + (U (slot S z d i)).length ≤ (capacity z)^3*Q.eval d)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ P V G R, Published A r a V G R
      (poolWith (engine:=installed F D U hs hb hu h P) A r a) := by
  obtain ⟨P,hp,hq⟩ := tight F D U hs hb hu h hF hw
  have hc : ChildCost (diagonal U) S Q := hg
  have hf := coarse_fee F D (diagonal U) hτ ht hs (MainTensor.diagonal_fast hb)
    (MainTensor.diagonal_uniform hu) (runs U h) P hc
  exact ⟨P,publish_tensor (installed F D U hs hb hu h P) hp hq hf hA r ha⟩

end Recursive
end FourierSchur.MainInstall

end
end

-- Main Tensor Supply
section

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
    ∃ V G R, Published A r a V G R (poolWith (engine:=compactSource hτ) A r a) :=
  publish_tensor _ (compactSource_fast hτ) (compactSource_fits hτ)
    ⟨compactSource_fee hτ⟩ hA r ha

end FourierSchur.MainInstall

end
end

-- Main Physical Engine
section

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
    InteractionLayerNext.Printed V ∧ ∃ t K : ℕ, 2 ≤ t ∧ exact_pool V lib G R t K := by
  obtain ⟨l,t,hw⟩ := hp.wide growth_one
  refine ⟨hp.generated,t,l,(hw l le_rfl).2.1,?_⟩
  intro N hN
  obtain ⟨hT,_,hg,hr,hc⟩ := hw N hN
  refine ⟨hg,hr,?_⟩
  intro M D hM hD hm hd
  have cert := hc M D hD hd hm
  refine ⟨hT,PulseSlot.Variable.Physical.Digit.charge 1 10 N,fun _ hb hb' =>
    cert.bank hM (ratio_pos M D) (ratio_room M hD) hb hb',?_⟩
  intro j k hj hj' _ hk
  exact LayerEquipment.slot_of_record (cert.records j k hj hj' hk)

theorem exact_pool.hardware (hp : exact_pool V lib G R t K) :
    hardware V t K := by
  intro N hN M D hM hD hm hd
  obtain ⟨hg,hr,ready⟩ := hp N hN
  exact ⟨lib M D N,G.eval N,R.eval N,_,hg,hr,ready M D hM hD hm hd⟩

theorem installed_tensor {τ : ℝ} (hτ : Rank.omega < τ) :
    let cpu := MainTensor.compactSource hτ
    let market := poolWith (engine:=cpu) 1 10 growthRate
    ∃ (V T : Machine) (G R : Polynomial ℕ) (t K e : ℕ),
      2 ≤ t ∧ InteractionLayerNext.Printed V ∧ exact_pool V market G R t K ∧
      Fast (fun q => (T q).1) ∧ InteractionLayerNext.Layer61 V T t K e ∧
      InteractionLayerNext.Rows52 V T t K e ∧ execution V T K e ∧
      ∀ A B : ℝ, 0 < A → rows_run V T t K e A B := by
  intro cpu market
  obtain ⟨V,G,R,hp⟩ := MainInstall.supply_generated (a:=growthRate)
    (A:=1) hτ zero_le_one 10 le_rfl
  obtain ⟨hv,t,K₀,ht,hi⟩ := deliver hp
  obtain ⟨K,e,T,hk,hf,_,hl,hr,hx⟩ := assemble ht hi.hardware
  have hh : exact_pool V market G R t K := fun n hn => hi n (hk.trans hn)
  exact ⟨V,T,G,R,t,K,e,ht,hv,hh,hf,hl,hr,hx,rows_deploy hh.hardware ht hr⟩

end FourierSchur.MainPhysical

end
end

-- Main Install Layer
section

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
    TensorOccurrence b (tensorDepth A r a L) F (Real.exp (-tensorRate A r a * L)) := by
  obtain ⟨z,hz,hf⟩ := hc
  let B := fanAccuracy A r
  let y := fan z
  have hl : 240 ≤ Fan.Request.level y :=
    (ActiveKeys.machine_ready (threshold_fan (Digit.inputs hz).1)).2.1
  have hlev : Fan.Request.level y = L := (fan_level _).trans hz.1
  have hb : b = ClockLift.Request.capacity y := hf.1
  subst b
  have hs := ClockLift.Device.solvedWith ha (Query.Wire.fanAccuracy_pos hA r) y hl
  have ht := (MainInstall.accurate_iff B a hl _).mp hs
  let err := ClockLift.Request.allowance B a y
  have hε : 8*err ≤ Real.exp (-tensorRate A r a*L) := by
    have he : err = Real.exp (-(tensorRate A r a+1)*L) := by
      unfold err ClockLift.Request.allowance tensorRate
      rw [hlev]
      unfold B
      congr 1
      ring
    rw [he]
    exact occurrence_bound (hl.trans_eq hlev) _
  have he : 2*err ≤ Real.exp (-tensorRate A r a*L) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (Real.exp_pos _).le).trans hε
  have hd : tensorDepth A r a L = Fan.Request.depth B a y := by
    rw [← ClockLift.Request.digit_count,hlev]
    rfl
  rw [hd]
  exact occurrence_of_trigger ht he hf

theorem tensor_occurrenceWith (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : poolWith A r a M D L n b F) :
    TensorOccurrence b (tensorDepth A r a L) F (Real.exp (-tensorRate A r a * L)) := by
  rcases hc with hs|hd
  · exact tensor_occurrence (M:=M) (D:=D) hA ha (Or.inl hs)
  · exact dense_call hA ha hd

theorem tensor_callsWith (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r : ℕ) :
    ∃ (A' : ℝ) (s : ℕ), 0 < A' ∧ ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ,
      Deploy.fractionAt d + 3 ≤ s*L ∧ ∀ M D n b (F : Circuit n), poolWith A r a M D L n b F →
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
  refine ⟨tensorDepth A r a L,?_,fun _ _ _ _ _ h => tensor_occurrenceWith hA ha h⟩
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd : ((tensorDepth A r a L + 3:ℕ):ℝ) ≤ κ*L :=
    DigitalPulse.precision_upper (show 0 < q+2 by linarith) (show 0 < c by linarith) hL'
  have hs : tensorDepth A r a L + 3 ≤ ⌈κ⌉₊ * L := by
    exact_mod_cast hd.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil κ) (Nat.cast_nonneg _))
  rw [Nat.mul_assoc]
  unfold Deploy.fractionAt DigitalPulse.Arithmetic.work ticks
  omega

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
            K * (ratio M D ^ 3 * (G+2*(G+G*R)).eval N)) := by
  obtain ⟨V,G,R,hp⟩ := MainInstall.supply_generated hτ (A:=1) (a:=growthRate) zero_le_one 10 le_rfl
  obtain ⟨l,t,hw⟩ := hp.wide growth_one
  obtain ⟨A',s,ha,ht⟩ := tensor_callsWith (engine:=MainTensor.compactSource hτ) (A:=1) (a:=growthRate) zero_le_one le_rfl 10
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
        Program l lib u N M D (G.eval N) rate e (Real.exp (-A*N)) := by
  obtain ⟨V,G,R,A,s,N₀,e,hv,ha,he,hp,hs⟩ := installationWith hτ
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
