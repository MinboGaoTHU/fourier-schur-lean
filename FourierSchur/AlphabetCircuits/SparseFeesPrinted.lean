import FourierSchur.PulseCircuits.BankJoinCert

-- Original Alphabet Sparse Fees Printed
section

/-! A single binary machine prints the fully charged two-way sparse list and its exact inverse. -/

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

theorem printed (hA : 0 ≤ A) (r : ℕ) (ha₀ : 0 ≤ a₀)
    (ha : (power countPower:ℝ) ≤ a₀) (ht : Fast T)
    (hg : Uniform parameters _ Z) (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ (Q : Loaders A r a₀) (X E S : Polynomial ℕ),
      let V := sparseCircuit hA r a₀ T (sparseDevices A r a₀ ha₀ T Z Q)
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
  obtain ⟨Q,hq,hr⟩ := Digit.loaders A r a₀
  obtain ⟨X,E,S,h⟩ := paid hA r ha₀ ha hZ
  obtain ⟨hw,hf,hi⟩ := sparsePrinted hA ha₀ ht hg hq
  refine ⟨Q,X,E,S,hq,hw,hf,hi,?_⟩
  intro z hl hd hD hK hs
  have hq₀ := hr z hl hd
  exact ⟨hq₀,h z hl hd hD hK hs Q hq₀⟩

end FourierSchur.OriginalAlphabet.SparseFees

end
end
