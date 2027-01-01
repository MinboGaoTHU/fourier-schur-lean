import Reference.CircuitAssembly.Charge
import Reference.Workspace.Ledger
import Reference.Discretization.GridGroverInput
import Reference.CircuitAssembly.Budget
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Workspace.Core
import Reference.Recursion.TapePrice

-- Main Install Ticket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Refine every actual library insertion to its original request.
The refined bill uses the request identifier as its label. Forgetting it
recovers the list of dimensions in the layer bill, in the same order.
Adjoints reverse both lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model Control QueryPhysical
open OriginalAlphabet
open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (poolWith)
open Query.Wire (fan fanAccuracy fan_level sites height)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
variable [e : Source]
variable {n b z g M d L r : ℕ} {A a : ℝ} {C : Circuit n} {l : List ℕ}

def named (A : ℝ) (r : ℕ) (a : ℝ) (M d L : ℕ) : Library :=
  fun m y U =>
    (SparseFees.active A r a M d L y ∧
      PulseSlot.Visit.parts (SparseFees.fanBox A r a y) (sizeCall y) 0 m (sizeCall y) U) ∨
    (Digit.active A r a M d L y ∧
      PulseSlot.Visit.parts (targetWith A r a y) (sizeCall y) 0 m (sizeCall y) U)

theorem recover (h : poolWith A r a M d L n b C) :
    ∃ y, sizeCall y = b ∧ named A r a M d L n y C := by sorry

theorem extend (h : Extended (poolWith A r a M d L) n b C) :
    ∃ y, sizeCall y = b ∧ Extended (named A r a M d L) n y C := by sorry

theorem translate (h : Billed (Extended (poolWith A r a M d L)) C g l) :
    ∃ ys : List ℕ, ys.map sizeCall = l ∧ Billed (Extended (named A r a M d L)) C g ys := by sorry

theorem forget (h : Extended (named A r a M d L) n z C) :
    Extended (poolWith A r a M d L) n (sizeCall z) C := by sorry

theorem restore (h : Billed (Extended (named A r a M d L)) C g l) :
    Billed (Extended (poolWith A r a M d L)) C g (l.map sizeCall) := by sorry

def activeAt (A : ℝ) (r : ℕ) (a : ℝ) (M d L z : ℕ) :=
  SparseFees.active A r a M d L z ∨ Digit.active A r a M d L z

theorem entry (h : Extended (named A r a M d L) n z C) : activeAt A r a M d L z := by sorry

theorem all_active (h : Billed (Extended (named A r a M d L)) C g l) :
    ∀ z ∈ l, activeAt A r a M d L z := by sorry

omit e in
theorem fan_height (h : activeAt A r a M d L z) : Fan.Request.level (fan z) = L := by sorry

def dense (z : ℕ) : Prop := 2^Physical.field z.unpair.1 ≤ sites z

instance denseDecidable (z : ℕ) : Decidable (dense z) :=
  inferInstanceAs (Decidable (2^Physical.field z.unpair.1 ≤ sites z))

def wordLength (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) : ℕ :=
  if dense z then (targetWith A r a z).length else (SparseFees.fanBox A r a z).length

omit e in
theorem parts_length {k w : ℕ} {T : Circuit w} (h : PulseSlot.Visit.parts T k 0 n k C) :
    C.length = T.length := by sorry

theorem length (h : Extended (named A r a M d L) n z C) :
    C.length = wordLength A r a z := by sorry

theorem sum_length (h : Billed (Extended (named A r a M d L)) C g l) :
    C.length = g + (l.map (wordLength A r a)).sum := by sorry

theorem exact_charge (h : Billed (Extended (poolWith A r a M d L)) C g l) :
    ∃ ys : List ℕ, ys.map sizeCall = l ∧ ys.reverse.map sizeCall = l.reverse ∧
      Billed (Extended (named A r a M d L)) C g ys ∧
      Billed (Extended (named A r a M d L)) (dagger C) g ys.reverse ∧
      C.length = g + (ys.map (wordLength A r a)).sum ∧
      (dagger C).length = g + (ys.reverse.map (wordLength A r a)).sum ∧
      ∀ y ∈ ys, Fan.Request.level (fan y) = L := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Open
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unrestricted binary segment lengths. The finite price merely supplies
the auxiliary bank field. Recursive estimates use Ticket.charge and do
not multiply this price by the number of calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400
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

open Unified (Range Fragment band)

theorem unpriced_slots [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSizeWith A r a T z), ∃ G : Polynomial ℕ,
      Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
      ∀ M D L, Range A r a L M D →
        Fragment (menuWith A r a M D L) V A r a L M D G (fun K => band L D ≤ K) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model QueryPhysical OriginalAlphabet
open Query.Wire (fan fanInput fanAccuracy height cutoff ambient sites)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open DigitalPulse.Edge.Echo.Local (trigger)
open MainInstall (Source Fits FastWidth)
variable [e : Source] {A a : ℝ} {r L M D z : ℕ}

def Supplied (A : ℝ) (r : ℕ) (a : ℝ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ) :=
  Generated V ∧ ∀ M D L, Range A r a L M D →
    ∀ K j, 0 < K → K ≤ M → j ≤ D →
    Receipt (poolWith A r a M D L) (V (request L K D j)) A r a L K j D G

theorem provision [Fits e] [FastWidth e] (hA : 0 ≤ A) (r : ℕ)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ V G, Supplied A r a V G := by sorry

def tableEntry (A : ℝ) (r : ℕ) (a : ℝ) (D L k j : ℕ) :=
  (trigger (e.word (fanAccuracy A r) a (Fan.Request.ask (0,0,L,D,j) (k-1) 0))).length

def finitePrice (A : ℝ) (r : ℕ) (a : ℝ) (M D L : ℕ) :=
  (SparseFees.fanPrice A r a).eval L +
    ∑ k : Fin (M+1), ∑ j : Fin (D+1), tableEntry A r a D L k.val j.val

theorem finite_entry (h : Digit.active A r a M D L z) :
    (targetWith A r a z).length ≤ finitePrice A r a M D L := by sorry

theorem finite_price (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r M D L : ℕ) :
    Priced (poolWith A r a M D L) (finitePrice A r a M D L) := by sorry

theorem Supplied.installed {V : ℕ → Σ n, Circuit n} {G : Polynomial ℕ}
    (hp : Supplied 1 10 growthRate V G)
    (hL : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ L)
    (hr : Range 1 10 growthRate L M D) (hM : 0 < M) :
    LayerEquipment.Installed V (poolWith 1 10 growthRate M D L) L M D
      (G.eval L) (finitePrice 1 10 growthRate M D L) (precisionAt 1 10 L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Main Install Subcalls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the four actual narrow children of each active segment.
A request with an inactive-row table incurs only its polynomial rate.
For a dense request the controlled forward and reverse executions are
both covered by the factor in trigger_bound. No child allocation or
circuit length is counted in the ordinary term. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7700
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (poolWith)
open Query.Wire (fan fanAccuracy)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open SmallUniform (pvParameter psRoot psRootExtra pvOpen)
open FourierSchur.Uniform (params)
open Model.Generation (Uniform)
open SchurSlice (W)
open MainTensor (Shears diagonal diagonalWidth compact compactSource countDriver stride)
open DigitalPulse.Edge.Echo.Local (trigger_bound)
open Fan.Request (depth)
open ClockLift.Request (capacity)
variable {τ : ℝ} {F : Shears τ} {D : MainCount.Driver} {B : pvParameter → ℕ}
variable {U : ∀ x : pvParameter, Circuit (W x.1+B x)} {S : ℕ → ℕ} {P : Polynomial ℕ}
variable {s : Source} {A a : ℝ} {M d L r z g n : ℕ} {C : Circuit n} {l : List ℕ}

def Installed (s : Source) (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (S : ℕ → ℕ) (P : Polynomial ℕ) : Prop :=
  ∀ (A a : ℝ) (y : ℕ),
    (⟨s.cols A a y,s.word A a y⟩ : Σ m, Circuit m) =
      ⟨Tensor.width F D (diagonalWidth B) S P A a y,Tensor.program F D (diagonal U) S P A a y⟩

theorem recursive (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (hs : Fast S)
    (hb : Fast (fun y => B (pvOpen y))) (hu : Uniform params (fun x => W x.1 + B x) U)
    (h : Recursive.Requests U S) (P : Polynomial ℕ) :
    Installed (Recursive.installed F D U hs hb hu h P) F D U S P := by sorry

theorem actual (hτ : Rank.omega < τ) :
    Installed (compactSource hτ) (compact hτ) countDriver psRoot stride
      (MainTensor.compact_ready hτ).choose := by sorry

def hops (S : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) : List pvParameter :=
  if dense z then
    MainTensor.keys (sizeCall z) (S (fan z)) (depth (fanAccuracy A r) a (fan z))
  else []

def ordinary (F : Shears τ) (D : MainCount.Driver) (S : ℕ → ℕ)
    (A : ℝ) (r : ℕ) (a : ℝ) (L z : ℕ) :=
  let u := depth (fanAccuracy A r) a (fan z)
  if dense z then 30 * (2*(u+1) + (Tensor.raw F D MainTensor.omitted S (fan z) u).length)
  else (sizeCall z)^2 * (SparseFees.fanPrice A r a).eval L

def childFee (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (xs : List pvParameter) :=
  (xs.map (fun i => (U i).length)).sum

theorem dense_length (h : Installed s F D U S P) (A a : ℝ) (y : ℕ) :
    let u := depth A a y
    (s.word A a y).length = 2*(u+1) +
      ((Tensor.raw F D MainTensor.omitted S y u).length +
        childFee U (MainTensor.keys (capacity y) (S y) u)) := by sorry

theorem price_one (h : Installed s F D U S P) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hz : activeAt A r a M d L z) :
    wordLength (e:=s) A r a z ≤ ordinary F D S A r a L z +
      30 * childFee U (hops S A r a z) := by sorry

theorem price_named (h : Installed s F D U S P) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : Billed (Extended (named (e:=s) A r a M d L)) C g l) :
    C.length ≤ g + (l.map (ordinary F D S A r a L)).sum +
      30*childFee U (l.flatMap (hops S A r a)) := by sorry

structure Paid (s : Source) (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (S : ℕ → ℕ)
    (A : ℝ) (r : ℕ) (a : ℝ) (M d L : ℕ) (C : Circuit n) (g : ℕ)
    (l ys : List ℕ) : Prop where
  dimensions : ys.map sizeCall = l
  level : ∀ y ∈ ys, Fan.Request.level (fan y) = L
  forward : Billed (Extended (named (e:=s) A r a M d L)) C g ys
  backward : Billed (Extended (named (e:=s) A r a M d L)) (dagger C) g ys.reverse
  exact_count : C.length = g + (ys.map (wordLength (e:=s) A r a)).sum
  forward_cost : C.length ≤ g + (ys.map (ordinary F D S A r a L)).sum +
    30*childFee U (ys.flatMap (hops S A r a))
  reverse_cost : (dagger C).length ≤ g + (ys.reverse.map (ordinary F D S A r a L)).sum +
    30*childFee U (ys.reverse.flatMap (hops S A r a))

theorem charge (h : Installed s F D U S P) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : Billed (Extended (poolWith (engine:=s) A r a M d L)) C g l) :
    ∃ ys, Paid s F D U S A r a M d L C g l ys := by sorry

theorem charge_actual (hτ : Rank.omega < τ) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : Billed (Extended (poolWith (engine:=compactSource hτ) A r a M d L)) C g l) :
    ∃ ys, Paid (compactSource hτ) (compact hτ) countDriver psRoot stride A r a M d L C g l ys := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Translate the request bill to the recurrence. Only dense tokens are
expanded. Thirty is the bound from the physical controlled gate compiler.
The unmultiplied list retains the actual requests and their order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainTensor (keys)
open RecursionNode (tensorCalls invoice invoice_flat)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {A a : ℝ} {r z b k : ℕ} {S : ℕ → ℕ} {ys : List ℕ}

def ranks (ys : List ℕ) := (ys.filter (fun z => decide (dense z))).map sizeCall
def loaded (ys : List ℕ) := (ranks ys).flatMap (fun b => List.replicate 30 b)

theorem rank_one (z : ℕ) (zs : List ℕ) :
    ranks (z :: zs) = if dense z then sizeCall z :: ranks zs else ranks zs := by sorry

theorem rank_weight (ys : List ℕ) : squares (ranks ys) ≤ squares (ys.map sizeCall) := by sorry

theorem loaded_weight (ys : List ℕ) : squares (loaded ys) ≤ 30*squares (ys.map sizeCall) := by sorry

theorem loaded_rank {y : ℕ} (h : y ∈ loaded ys) : y ∈ ys.map sizeCall := by sorry

theorem pairs (A a : ℝ) (r : ℕ) (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k) :
    (ys.flatMap (hops S A r a)).map pair = (ranks ys).flatMap (tensorCalls k) := by sorry

theorem key_range {x : pvParameter} (h : x ∈ hops S A r a z) :
    dense z ∧ x.1 = x.2.1 ∧ 2 ≤ x.1 ∧ x.1 ≤ max 1 (S (fan z)) ∧
      x.1 ≤ (sizeCall z)^2 ∧ x.2.2 = 3*Tensor.quota S (fan z)
        (Fan.Request.depth (fanAccuracy A r) a (fan z)) := by sorry

theorem child_small {x : pvParameter} (h : x ∈ ys.flatMap (hops S A r a))
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k) :
    x.1 = x.2.1 ∧ 2 ≤ x.1 ∧ x.1 ≤ k := by sorry

theorem child_sum {xs : List pvParameter} {f : ℕ → ℕ → ℝ}
    (h : ∀ x ∈ xs, ((U x).length:ℝ) ≤ f x.1 x.2.1) :
    (childFee U xs:ℝ) ≤ invoice f (xs.map pair) := by sorry

theorem invoice_bound {f : ℕ → ℕ → ℝ}
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k)
    (h : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1) :
    30*(childFee U (ys.flatMap (hops S A r a)):ℝ) ≤
      invoice f ((loaded ys).flatMap (tensorCalls k)) := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Toll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordinary cost uses a single polynomial in the physical clock level.
It is independent of the substituted child family and the number of segments. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model OriginalAlphabet OriginalAlphabet.ClockLift QueryPhysical
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Query.Wire (fan fanAccuracy fan_level fan_dim fan_limit)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open Vacua.Print (registerRule)
open Fan.Request (depth)
open ClockLift.Request (capacity)
open Device (cap)
open RecursionNode (residueCost segmentList segment_cover)
open Polynomial (eval_mul eval_add eval_ofNat eval_one eval_comp)
variable {p A a : ℝ} {M d L r k z : ℕ} {S : ℕ → ℕ}

theorem room_bound (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hz : Digit.active A r a M d L z) :
    let u := depth (fanAccuracy A r) a (fan z)
    Nat.clog 2 (sizeCall z) ≤ u ∧ u ≤ (registerRule (fanAccuracy A r) a).eval L := by sorry

def Tariff (F : MainTensor.Shears (2+p)) (D : MainCount.Driver) (A : ℝ) (r : ℕ) (a : ℝ)
    (Q : Polynomial ℕ) : Prop :=
  ∀ {M d L z : ℕ} (S : ℕ → ℕ), Digit.active A r a M d L z →
    (ordinary F D S A r a L z:ℝ) ≤ 30*residueCost p (max 1 (S (fan z))) (sizeCall z) * (Q.eval L:ℕ)

theorem tariff (F : MainTensor.Shears (2+p)) (D : MainCount.Driver)
    (hp : Rank.omega < 2+p) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r : ℕ) :
    ∃ Q, Tariff F D A r a Q := by sorry

variable {F : MainTensor.Shears (2+p)} {D : MainCount.Driver} {Q : Polynomial ℕ}

theorem ordinary_sum (h : Tariff F D A r a Q) (ys : List ℕ)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k)
    (hv : ∀ y ∈ ys, activeAt A r a M d L y) :
    (((ys.map (ordinary F D S A r a L)).sum:ℕ):ℝ) ≤
      ((squares (ys.map sizeCall) * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) +
      ((loaded ys).map (residueCost p k)).sum * (Q.eval L:ℕ) := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A section 3 node made directly from the named occurrences in a physical
layer. Its tensor list includes the controlled-call factor, so the children
are paid at their unscaled recursive rates. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7900
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Query.Wire (fan)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open SmallUniform (pvParameter)
open SchurSlice (W)
open RecursionNode (residueCost invoice tensorCalls tensorRows reserve rows_bill node_bill sum_list_get)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {s : Source} {p A a J X : ℝ} {M d L r k m w n g : ℕ} {S : ℕ → ℕ} {C : Circuit n}
variable {F : MainTensor.Shears (2+p)} {D : MainCount.Driver} {Q : Polynomial ℕ}
variable {l ys calls : List ℕ} {f : ℕ → ℕ → ℝ}

theorem Paid.node (h : Paid s F D U S A r a M d L C g l ys)
    (hc : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hm : (30:ℝ)*squares l ≤ (m:ℝ)*J)
    (hb : ∀ b ∈ l, (b:ℝ) ≤ radius m w * J) :
    ∃ E : Node m w J, List.ofFn E.d = calls ∧ List.ofFn E.a = loaded ys := by sorry

theorem Paid.row_budget (h : Paid s F D U S A r a M d L C g l ys)
    (hq : Tariff F D A r a Q)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k)
    (hf : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1) :
    (C.length:ℝ) ≤ (g:ℝ) + ((squares l * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) +
      ((tensorRows k (loaded ys)).map (reserve (Q.eval L:ℕ) p f)).sum := by sorry

theorem Paid.node_budget (h : Paid s F D U S A r a M d L C g l ys)
    (hq : Tariff F D A r a Q)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = segmentSize (radius m w) X)
    (hf : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1)
    (E : Node m w J) (hd : List.ofFn E.d = calls) (ht : List.ofFn E.a = loaded ys)
    (hj : ((Q.eval L:ℕ):ℝ) ≤ J)
    (hg : (g:ℝ) + ((squares l * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) ≤ m*J) :
    (C.length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f := by sorry

theorem Paid.reduction (h : Paid s F D U S A r a M d L C g l ys)
    (hq : Tariff F D A r a Q)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = segmentSize (radius m w) X)
    (hf : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1)
    (hn : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hm : (30:ℝ)*squares l ≤ (m:ℝ)*J)
    (hb : ∀ b ∈ l, (b:ℝ) ≤ radius m w * J)
    (hj : ((Q.eval L:ℕ):ℝ) ≤ J)
    (hg : (g:ℝ) + ((squares l * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) ≤ m*J) :
    ∃ E : Node m w J, List.ofFn E.d = calls ∧ List.ofFn E.a = loaded ys ∧
      (C.length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f ∧
      ((dagger C).length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤
        E.work p X + E.children X f := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Install arbitrary binary segmentation, including the exact recurrence
stride. Circuit width and the ordinary tariff are uniform in this choice.
The narrow circuit selected at each child may itself be a recursive program. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model Model.Generation QueryPhysical EffectiveLibraryBits OriginalAlphabet
open PulseSlot.Variable.Physical.Digit.Unified
open SmallUniform (pvParameter pvOpen psRoot psRootExtra psRoot_uniform psRoot_oracle)
open SchurSlice (W)
open FourierSchur.Uniform (params)
open MainTensor (Shears diagonal compact compact_fit countDriver psRootExtra_fast)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Ticket (Paid charge)
variable {τ A a : ℝ} {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {S : ℕ → ℕ}

def Provides (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (S : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) :=
  ∃ (s : Source) (P : Polynomial ℕ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ),
    Ticket.Installed s F D U S P ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) A r a V G ∧
    ∀ {M d L g n : ℕ} {l : List ℕ} {C : Circuit n},
      Billed (Extended (poolWith (engine:=s) A r a M d L)) C g l →
        ∃ ys, Paid s F D U S A r a M d L C g l ys

theorem make {F : Shears τ} {D : MainCount.Driver} {s : Source} {P : Polynomial ℕ}
    (h : Ticket.Installed s F D U S P) (hf : FastWidth s) (hw : Fits s)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) : Provides F D U S A r a := by sorry

theorem next (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D)
    (hs : Fast S) (hb : Fast (fun y => B (pvOpen y))) (hu : Uniform params (fun x => W x.1+B x) U)
    (h : Recursive.Requests U S) {X : Polynomial ℕ}
    (hw : ∀ z d i, Recursive.Called S z i → B (Recursive.slot S z d i) ≤
      (ClockLift.Request.capacity z)^2 * X.eval (Tensor.radius z d))
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Provides F D U S A r a := by sorry

theorem start (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Provides F D psRoot S A r a := by sorry

theorem generated (hτ : Rank.omega < τ) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Provides (compact hτ) countDriver psRoot S A r a := by sorry

open Recursion (segmentSize radius)

theorem at_node {p : ℝ} (hp : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (Q : Polynomial ℕ),
      F.Compact D ∧ Ticket.Tariff F D 1 10 growthRate Q ∧
      ∀ (m w : ℕ) (X : ℝ), Provides F D psRoot
        (fun _ => segmentSize (radius m w) X) 1 10 growthRate := by sorry

end FourierSchur.MainInstall.Family

end
end

-- Main Install Certificate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One recursion step for an entire layer transcript. Starting with
the actual layer bill, the arithmetic on each recursive child
uses its own precision index and its executed gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate)
open Query.Wire (fan fanAccuracy)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open SmallUniform (pvParameter psRoot)
open SchurSlice (W)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {s : Source} {p A a X : ℝ} {M d L r m w n g H : ℕ} {C : Circuit n}
variable {S : ℕ → ℕ} {F : Shears (2+p)} {D : MainCount.Driver} {Q : Polynomial ℕ}
variable {l ys calls : List ℕ} {x : pvParameter}

def limit (A : ℝ) (r : ℕ) (a : ℝ) (L : ℕ) : ℕ :=
  2^(3*(registerRule (fanAccuracy A r) a).eval L+8)

def envelope (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (q i j : ℕ) : ℝ :=
  ((Finset.Icc 10 q).sup (fun t => (U (i,j,t)).length) : ℕ)

theorem Paid.precision (h : Paid s F D U S A r a M d L C g l ys)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hx : x ∈ ys.flatMap (hops S A r a)) :
    10 ≤ x.2.2 ∧ x.2.2 ≤ limit A r a L := by sorry

theorem Paid.recurse (h : Paid s F D U S A r a M d L C g l ys)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hx : x ∈ ys.flatMap (hops S A r a)) :
    ((U x).length:ℝ) ≤ envelope U (limit A r a L) x.1 x.2.1 := by sorry

def coefficient (H : ℕ) (Q : Polynomial ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (L : ℕ) :=
  factor H ((SparseFees.fanPrice A r a).eval L) (Q.eval L)

def spacing (m w : ℕ) (X : ℝ) (_ : ℕ) := segmentSize (radius m w) X

structure Certificate (s : Source) (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (Q : Polynomial ℕ)
    (A : ℝ) (r : ℕ) (a : ℝ) (M d L m w H : ℕ) (X : ℝ)
    (C : Circuit n) (g : ℕ) (l ys calls : List ℕ)
    (E : Node m w (coefficient H Q A r a L)) : Prop where
  paid : Paid s F D U (spacing m w X) A r a M d L C g l ys
  direct : List.ofFn E.d = calls
  tensors : List.ofFn E.a = loaded ys
  support : ∀ x ∈ ys.flatMap (hops (spacing m w X) A r a),
    x.1 = x.2.1 ∧ 2 ≤ x.1 ∧ x.1 < m ∧ 10 ≤ x.2.2 ∧ x.2.2 ≤ limit A r a L
  forward :
    let f := envelope U (limit A r a L)
    (C.length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f
  inverse :
    let f := envelope U (limit A r a L)
    ((dagger C).length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f

theorem Paid.certificate (h : Paid s F D U (spacing m w X) A r a M d L C g l ys)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hq : Tariff F D A r a Q)
    (hm : 2 ≤ m) (hx : 1 < X) (hn : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ b ∈ l, (b:ℝ) ≤ radius m w * (H:ℝ)) :
    ∃ E, Certificate s F D U Q A r a M d L m w H X C g l ys calls E := by sorry

theorem layer {V : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n}
    {K d' : ℕ} {R : ℝ} {P : Polynomial ℕ}
    (h : Installed s F D U (spacing m w X) P)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hq : Tariff F D A r a Q)
    (hm : 2 ≤ m) (hx : 1 < X) (hn : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (tr : InteractionLayerNext.Trace V (poolWith (engine:=s) A r a M d L) L M d' d K R v l)
    (hk : K ≤ m*H) (hr : R ≤ radius m w * (H:ℝ)) :
    ∃ g ≤ K, ∃ ys E, Certificate s F D U Q A r a M d L m w H X v.2 g l ys calls E := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Recursive Compiler Tensor Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge each printed row by its register count. The same trace witnesses the set of used wire labels. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform Control
open MainTensor.Live (Active liveCost billed_active)
open TransformReduction (Machine)
open InteractionLayerNext (chain Trace)
open InteractionLayerNext.Rows (directed)
open RowEncoding (Lock)
variable {T V : Machine} {J J' K K' n m : ℕ} {x y : Cell} {c f : Circuit n}

def Cost (T : Machine) {n : ℕ} (c : Circuit n) (J : ℕ) : Prop :=
  ∃ g l, Billed (Extended (Lock T)) c g l ∧ g+(l.map (liveCost T)).sum ≤ J

theorem Cost.active (h : Cost T c J) : Active c (2*J) := by sorry

theorem Cost.gates (T : Machine) (c : Circuit n) : Cost T c c.length := by sorry

theorem Cost.row (T : Machine) (z : ℕ) : Cost T (T z).2 (T z).1 := by sorry

theorem Cost.relax (h : Cost T c J) (hj : J≤K) : Cost T c K := by sorry

theorem Cost.dagger (h : Cost T c J) : Cost T (Model.dagger c) J := by sorry

theorem Cost.direction (h : Cost T x.2 J) (b : Bool) : Cost T (directed x b).2 J := by sorry

theorem Cost.conjugate (h : Cost T c J) :
    Cost T (c.map QuerySegmentsConjugate.gate) J := by sorry

theorem Cost.layout {a : ℕ} (h : Cost T c J) (e : Layout m n a) :
    Cost T (place e c) J := by sorry

theorem Cost.append (h : Cost T c J) (hf : Cost T f K) : Cost T (c++f) (J+K) := by sorry

theorem serial (a : Cost T x.2 J) (b : Cost T y.2 K) : Cost T (chain x y).2 (J+K) := by sorry

theorem spectator (a : Cost T x.2 J) (m : ℕ) :
    Cost T (leave m x).2 J := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Main Install Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate a stage directly at the receipt of the printed slot.
The scalar and list hypotheses of the recurrence follow from the slot,
without a separate layer or an external price oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model QueryPhysical OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate Range Receipt callsAt)
open SmallUniform (pvParameter psRoot)
open SchurSlice (W)
open MainTensor (Shears)
open Ticket (Certificate spacing Tariff)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {p X : ℝ} {F : Shears (2+p)} {D : MainCount.Driver}
variable {m w K j d L : ℕ} {Q : Polynomial ℕ}

def Stage (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (Q : Polynomial ℕ)
    (m w : ℕ) (X : ℝ) : Prop :=
  ∃ (s : Source) (P : Polynomial ℕ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ),
    Ticket.Installed s F D U (spacing m w X) P ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) 1 10 growthRate V G ∧
    ∀ {K j d L : ℕ}, Range 1 10 growthRate L m d → 0 < K → K ≤ m → j ≤ d →
      K ≤ d*w → K ≤ 3*d^2 →
      let z := request L K d j
      let v := V z
      let l := callsAt 1 10 growthRate z
      Receipt (poolWith (engine:=s) 1 10 growthRate m d L) v 1 10 growthRate L K j d G ∧
      v.1 ≤ K*G.eval L ∧
      ∃ g ≤ K*G.eval L, ∃ ys E,
        Certificate s F D U Q 1 10 growthRate m d L m w (2*G.eval L) X v.2 g l ys [] E

theorem chunk_ok {p g : ℕ} {l : List ℕ}
    (hd : 1 ≤ d) (hk : K ≤ m) (hw : K ≤ d*w) (ha : K ≤ 3*d^2)
    (hs : squares l ≤ K*p) (hg : g ≤ K*p)
    (hb : ∀ b ∈ l, (b:ℝ) ≤ max 1 ((K:ℝ)/d)*p) :
    RecursionNode.Good m w p ⟨K,d,l,g⟩ := by sorry

theorem stage (hp : Provides F D U (spacing m w X) 1 10 growthRate)
    (hq : Tariff F D 1 10 growthRate Q)
    (hm : 2 ≤ m) (hw : 1 ≤ w) (hx : 1 < X) : Stage F D U Q m w X := by sorry

theorem single_level (hp : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (Q : Polynomial ℕ),
      F.Compact D ∧ Tariff F D 1 10 growthRate Q ∧
      ∀ (m w : ℕ) (X : ℝ), 2 ≤ m → 1 ≤ w → 1 < X → Stage F D psRoot Q m w X := by sorry

end FourierSchur.MainInstall.Family

end
end
