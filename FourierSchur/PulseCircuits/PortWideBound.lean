import FourierSchur.PulseGeneration.BookFineOutside
import FourierSchur.Hecke.BasisChange

-- Pulse Slot Port Wide Bound
section

/-! Digital evolution for unnormalised vectors on the whole padded alphabet. -/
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

attribute [local irreducible] seedBranches seedCap sparseClocked sparseExtent
  sparseState seedDesign equipped Fan.Request.exponent
  ActiveKeys.selected Interlock.close QueryPrecision.evolution PaddedPhysical.blockHamiltonian
  SparseFees.digit SparseFees.switched SparseFees.switch

open Retained (State evolution)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open OriginalAlphabet.ActiveKeys (angleAt)

theorem wide_digital_bound
    (hQ : ActiveKeys.Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd : 1 ≤ Fan.Request.dim z)
    (hk : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (f : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (g : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (hZ : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (ha₀ : 0 ≤ a)
    (x : State k l j (Fan.Request.dim z))
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : x ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := encoded A C a dual T z t f g hj hw
    let y := PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t
    let V := seedCap A C a dual ha₀ T z
    let U := SparseFees.digital A C a dual (seedMemory a) T Q z j V Z
    let Y := evolution k l j (Fan.Request.dim z) dual y x
    ‖run U (B x) - B Y‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) ∧
      ‖run (dagger U) (B Y) - B x‖ ≤ ‖x‖ * Real.exp (-A*Fan.Request.level z) := by
  intro B y V U Y
  unfold Y
  with_reducible refine (ActiveKeys.ampfactor U B ?_ dual y _ x ?_)
  · intro c v
    unfold B encoded
    rw [map_smul (pad k l (inside hj) hw)]
    exact map_smul (Query.Wire.seedView A C a dual T z t f g) c
      (pad k l (inside hj) hw v)
  intro h₀ v hn
  unfold B y U V
  with_reducible exact (wide_digital_unit (z:=z) (θ:=θ) hQ hr hs t ha hA H hD hd hk f g hZ ha₀
    v hj hw hb hp hn (ht h₀))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Original Alphabet Sparse Fees Linear
section

/-! The actual sparse circuit and its inverse require at most K times a polynomial in L gates and wires, uniformly in the ratio of sites to ambient dimension. -/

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

theorem native_linear (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a₀)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (sparseSize A r a₀ T z), ∃ G : Polynomial ℕ,
      Fast (sparseSize A r a₀ T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ M₀ D L : ℕ, floorLevel A r a₀ ≤ L → 1 ≤ D →
        (D:ℝ) ≤ Real.exp (a₀*L) → (M₀:ℝ) ≤ Real.exp (a₀*L) →
        let lib := menu A r a₀ M₀ D L
        let b := callBits L (A+4+6) 1 r
        let ε := Real.exp (-(Query.Wire.budget A r)*L)
        let R := fanPrice A r a₀
        Priced lib (R.eval L) ∧
        ∀ K j : ℕ, 0 < K → K ≤ M₀ → j ≤ D → K < 2^HaarFinalParam.bits L countPower D →
        let z := Digit.request L K D j
        let l := List.replicate (uses A r a₀ z) (groupScale.eval L)
        let G₀ := G.eval L
        Digit.recorded lib (V z) b K j D G₀ ε l ∧
        Compiles lib (digitalStep b K j D) (K*G₀) (max 1 ((K:ℝ)/D)*G₀) ε ∧
        sparseSize A r a₀ T z + (V z).length + (dagger (V z)).length ≤
          K * (G+2*(G+G*R)).eval L := by
  obtain ⟨V,G,_,hw,hf,hi,h⟩ := native_slots hA r ha ht hu hb hz
  refine ⟨V,G,hw,hf,hi,?_⟩
  intro M₀ D L hl hd hD hM lib b ε R
  have hp := price_menu hA r ha M₀ D L
  refine ⟨hp,?_⟩
  intro K j hk hm hj hs z l G₀
  have h₁ : 1 ≤ L := (by decide : 1 ≤ 240).trans (machine_ready (max_le_iff.mp hl).2).2.1
  have hkey := encode h₁ hd hk hm hj hD hM hs hl
  obtain ⟨hr,hc,_⟩ := (h M₀ D L hl hd hD hM).2 K j hk hm hj hs
  change Digit.recorded lib (V z) b K j D G₀ ε
    (List.replicate (uses A r a₀ z) (sizeCall z)) at hr
  rw [size_key (inputs hkey).2.2.2.2,hkey.1] at hr
  refine ⟨hr,hc,?_⟩
  have H := Digit.recorded.total (G:=G) (R:=R) (L:=L) hr (u:=1) le_rfl
    (by rw [one_pow,one_mul]; exact hp)
  rw [one_pow,one_mul] at H
  exact H

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Digital Pulse Edge TM Book Fine Step
section

/-! Retain the word transforms and physical sparse slots through the full signed clock. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

open PulseSparseSample (sum_charges)
open PulseGrid (CoherentBound coherent_add)
open Finset (range)
universe ν

open HaarLoops (States)
open HaarDynamics (chosen)
open HaarTail (groupedPulse capacity)
open PulseSparseSample (comparison atStep rotatedData grouped prefix_drift prefix_guard start_error end_error)
open PulseGrid (initialGrid samplePrepared clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prep_clock)
open Dispatch.Coordinate.Inline (Valid)
open HaarFinalParam (cut power)
open PulseCompact.Program.Expanded (Represents)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type ν} {L' J' D' : ℕ} {a' A' C' : ℝ}

open PulseSparseSample (overallError)
open HaarDynamics (chosen_regime chosen_nonzero chosen_count)

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget)

open PaddedPhysical (orbit_end blockHamiltonian)
open PulseGrid (circuit_append circuit_idle)

open PaddedPhysical (repetitions)

namespace Wide
set_option maxHeartbeats 1000000
def processor (k p b q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a)) (hm : 1 ≤ m)
    (h : Idle.input b c ≤ N) (T : Circuit N) :
    Circuit (space 2 m k p c (b^2) (depth m k b q c N) (occupiedWidth c a)) :=
  pulse (Unpack.raw k (p+1) 0) 2 m k p c (b^2) (trail m k b q c (padding b c N))
    a y.2.2.1 C (Precise.engine (Unpack.raw k (p+1) 0) k p b q c hm (branch h T))

def step (k p b q c a : ℕ) (y : PulseChoice) (C : Circuit (2*c+a)) (hm : 1 ≤ m)
    (h : Idle.input b c ≤ N) (T : Circuit N) : Circuit (total 2 m k p b q c a N) :=
  switched 2 m k p c (b^2) (depth m k b q c N) (occupiedWidth c a) y (processor k p b q c a y C hm h T)

theorem step_error
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hz : z = Fine.fill (header dual y (clockWord (ticks c) sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    {x w : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hw : Small m w) :
    let d := padding b c N
    let E := store m b q₀ N a P C z f g
    let U := step k p b q₀ c a y C (hk.trans_le hm) h T
    let A := reference m k b q₀ c (branch h T)
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let G := digitalError k (refBound hk hm f.le b q₀ c d)
      (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample)
    ‖run U (E x) - E w‖ ≤ 2 * (m * (10 * prepError c 1 1)) * ‖F x‖ + G (F x) (F w) := by
  intro d E U A F G
  unfold E U step store
  rw [switched_error]
  have hx' : Small r (F x) := by
    have hx'' := gate_small r y x
    rw [PulseSparseBridge.project_eq hx] at hx''
    exact hx''
  have hw' : Small m (F w) := by
    have hw'' := gate_small m y w
    rw [PulseSparseBridge.project_eq hw] at hw''
    exact hw''
  exact Precise.oriented hk hb hq hc hm h T z dual y sample hz f g P C hP hC hx' hr hw'

theorem step_charge
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (2*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hz : z = Fine.fill (header dual y (clockWord (ticks c) sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C)
    (x w : Vec p l l₁ (2*c)) (hr : r+k ≤ m) :
    let d := padding b c N
    let E := store m b q₀ N a P C z f g
    let U := step k p b q₀ c a y C (hk.trans_le hm) h T
    let A := reference m k b q₀ c (branch h T)
    let F := PulseSparseSample.words (wordGate p l l₁ y)
    let G := digitalError k (refBound hk hm f.le b q₀ c d)
      (refBound hk hm g.le b q₀ c d) A A P dual y (clockWord (ticks c) sample)
    ‖run U (E (PulseSparseBridge.project r x)) - E (PulseSparseBridge.project (r+k) w)‖ ^ 2 +
      tail (r+k) w ^ 2 ≤
      (tail r x + G (F x) (F w) + 2 * (m * (10 * prepError c 1 1)) * ‖x‖)^2 := by
  intro d E U A F G
  have he := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (bank_close m P y.2.2.1 C hP hC).zero
  have hu := step_error hk hb hq hc hm h T z dual y sample hz f g P C hP hC
    (project_small r x) hr ((project_small (r+k) w).mono hr)
  exact charge k (refBound hk hm f.le b q₀ c d) (refBound hk hm g.le b q₀ c d)
    A A P dual y (clockWord (ticks c) sample) r x w _ _ (norm_nonneg _) he hu

end Wide
end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Wide Joint
section

/-! Keep the clock and masks coherent at the full padded alphabet. -/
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

theorem wide_guarded_bound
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
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (hb : (2*OriginalAlphabet.bill (Tape.outer A a) a)^2 ≤ Fan.Request.level z)
    (hp : coefficient A C+1 ≤ Fan.Request.level z)
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1) :
    let B := sparseBundle A C a dual T z hj hw
    let y := evolveAll A C dual z x
    let V := seedCap A C a dual ha₀ T z
    let G := SparseFees.guarded A C a dual (seedMemory a) T Q z j V Z
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  intro B y V G ε
  unfold B G SparseFees.guarded ε
  with_reducible refine (sparseBranch_join A C a dual T z hj hw x y
    (SparseFees.digital A C a dual (seedMemory a) T Q z j V Z) _ (Real.exp_pos _).le ?_)
  rintro ⟨t,i⟩
  have ht' : x t i ≠ 0 → |PulseSlot.Signed.duration (Timed.precision A C (Fan.Request.input z)) t| ≤ 1 := by
    intro hh
    apply ht t
    intro hz
    exact hh (by rw [hz]; rfl)
  have hh := wide_digital_bound (z:=z) (θ:=θ) hQ hr hs t ha hA H hD hd hk
    (Stamp.entry i) (Stamp.exitWord i) hZ ha₀ (x t i) hj hw hb hp ht'
  dsimp only [sparseBranch,y,evolveAll,V,Restrict.act]
  dsimp only [encoded] at hh
  with_reducible exact hh.1

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Digital Pulse Edge TM Book Fine Bound
section

/-! One complete sparse pulse for the independent capacity and matrix promises. Both the stored error and the discarded tail are charged. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

open PulseSparseSample (sum_charges)
open PulseGrid (CoherentBound coherent_add)
open Finset (range)
universe ν

open HaarLoops (States)
open HaarDynamics (chosen)
open HaarTail (groupedPulse capacity)
open PulseSparseSample (comparison atStep rotatedData grouped prefix_drift prefix_guard start_error end_error)
open PulseGrid (initialGrid samplePrepared clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prep_clock)
open Dispatch.Coordinate.Inline (Valid)
open HaarFinalParam (cut power)
open PulseCompact.Program.Expanded (Represents)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type ν} {L' J' D' : ℕ} {a' A' C' : ℝ}

open PulseSparseSample (overallError)
open HaarDynamics (chosen_regime chosen_nonzero chosen_count)

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget)

open PaddedPhysical (orbit_end blockHamiltonian)
open PulseGrid (circuit_append circuit_idle)

open PaddedPhysical (repetitions)

open HaarTail (guardedBlock groupProduct groupedPulse_good)
open PulseSlot.Variable.Flex (size_pos)
open PulseCompact (defect groupCost)
variable {t₀ δ₀ : ℝ}

namespace Wide
set_option maxHeartbeats 1500000

theorem promise_square

    (hk : 0 < k) (hm : k ≤ m) (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (hb : 2 ≤ b) (hq : 0 < q₀) (hA : 0 < A') (ha : 2 ≤ a') (hL : 1 ≤ C')
    (hu : 7*((A'+2+4*a'+2)/Real.log 2+4) ≤ C')
    (he : (b:ℝ) ≤ Real.exp (a'*C')) (hq' : (q₀:ℝ) ≤ Real.exp (a'*C'))
    (h : Idle.input b (Arithmetic.digits A' a' C') ≤ N)
    (T : Circuit N) (ht : Valid hb (Arithmetic.digits A' a' C') T
      ((2:ℝ)^Arithmetic.digits A' a' C')⁻¹)
    (dual : Bool) (y : PulseChoice) (hu' : |t₀| ≤ 1)
    (v : HaarPulse.Pulse.W l l₁ (2^p) 1)
    (hv : Promise l l₁ (show 2*1 ≤ b from hb) (chosen 1 ⟨p,rfl⟩ dual y)
      q₀ (Deploy.fractionAt (Arithmetic.digits A' a' C')) t₀ v)
    (P : Circuit (gridBits 1 1 (2*Arithmetic.digits A' a' C')))
    (C : Circuit (2*Arithmetic.digits A' a' C'+a))
    (hP : Gaussian (Arithmetic.digits A' a' C') P)
    (hC : calibrated (Arithmetic.digits A' a' C') a C) (hr : r+k ≤ m) :
    let d := Arithmetic.digits A' a' C'
    let U := step k p b q₀ d a y C (hk.trans_le hm) h T
    let E := store m b q₀ N a P C (Fine.fill (header dual y (clockWord (ticks d) t₀))) f g
    let w := ((chosen 1 ⟨p,rfl⟩ dual y).groupH l l₁).U t₀ v
    let x := readWave P y v
    let z := readWave P y w
    ‖run U (E (PulseSparseBridge.project r x)) - E (PulseSparseBridge.project (r+k) z)‖ ^ 2 + tail (r+k) z ^ 2 ≤
      (tail r x + ‖v‖ * chargePrice m p d A' C') ^ 2 := by
  intro d U E w x z
  have hc : 0 < d := (Arithmetic.bits_control hA ha hL).1
  have hs := step_charge hk hb hq hc hm h T _ dual y t₀ rfl f g P C hP hC x z hr
  have hd := promise_delta hk hm f.le g.le hb hq hA ha hL hu he hq' h T ht dual y hu' v hv P
  dsimp only at hs hd
  refine hs.trans ?_
  rw [add_assoc]
  have hh : 0 ≤ 2 * (m * (10 * prepError d 1 1)) := by
    have hsp := Grid.spacing_pos (2^(2*d))
    unfold prepError
    positivity
  refine pow_le_pow_left₀ (add_nonneg ?_ (add_nonneg ?_ (mul_nonneg hh (norm_nonneg _))))
    (add_le_add le_rfl hd) _
  · exact norm_nonneg _
  exact Real.sqrt_nonneg _
end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Wide Machine
section

/-! The actual gate sequence on letters up to the full padded dimension. -/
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
theorem wide_machine_bound (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hsparse : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (hj : J z ≤ sparseDim z)
    (x : sparseFamily A (precisionFactor a) z (J z))
    (ht : ∀ t, x t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := sparseBundle A (precisionFactor a) a dual T z hj (sparseDim_room hsparse)
    let y := evolveAll A (precisionFactor a) dual z x
    let G := SparseFees.machine A (precisionFactor a) a dual ha₀ T Z Q J z
    let ε := Real.sqrt (∑ t, ‖x t‖^2) * Real.exp (-A*Fan.Request.level z)
    ‖run G (B x) - B y‖ ≤ ε ∧ ‖run (dagger G) (B y) - B x‖ ≤ ε := by
  obtain ⟨θ,hq,hr,hs⟩ := Vacua.provides (z:=z) (Q:=Q) hQ
  obtain ⟨H,hb,hp⟩ := Vacua.ready A a _ hL
  unfold SparseFees.machine SparseFees.circuit
  have hh := wide_guarded_bound (Q:=Q) (z:=z) (θ:=θ)
    hq hr hs ha hA H hd hd₁ hsparse hz ha₀ x hj (sparseDim_room hsparse) hb hp ht
  unfold SparseFees.guarded at hh
  with_reducible exact hh

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end

-- Digital Pulse Edge TM Book Fine TM
section

/-! Generate the entire sparse pulse and its inverse from binary parameters. The full signed clock is a data input independent of the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Connect
open Interlock (Writes)
open Control
open NandCompiler (zeros join bits_ext left right join_left join_right)
open PulseRoutePlace (transport transport_ket relabel relabel_length run_relabel)
variable {s t u r g j : ℕ} {S₀ T₀ R₀ N₀ : ℕ → ℕ}

open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet)
open PulseSlot.Variable.Physical.Masked.Link (source)
open Unpack (plain)
open Feed (half)
variable {α : State p b m k}

open PulseSparse (Modes support rows bitsWord)
open PulseSparsePlace (fields)
open Fan (Planes bytes)
open BitCircuit (code width Encoding code_loc loc)
variable {κ : ℕ}

variable {β : State p (4*κ) m k}

open ClockLift (Active.offset Cell.head)
open Port (span)
open ShuffleLift (slot slot_ket slot_run)
variable {h N q₀ : ℕ}

variable {δ : State p (4*(2*c)) m k}

open SmallCycleControl (tagged)
open PulseCompact (beside)
open Coherent (withPort distance)
variable {ι : Type} [Fintype ι]

open Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open PulseRoute (widthN)
open Guard (Trace)
open Coherent (fan)
open ClockLift (Cell.head)
variable {B₀ Q : ℕ}

open ClockLift (lift)
open GridTensorCore (read)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable (separate)
open PulseSlot.Variable.Flex (kept spills masks same_asks)
open PulseSlot.Variable.Physical.Masked.Link (header_eq header_iff)
open PulseRoute (mask Source spill)
variable {l : ℕ}

namespace Clock

open Echo.Local (trigger)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
open ClockLift (lift)
open PulseSlot (Header)
open scoped InnerProductSpace

open PulseSlot.Variable.Flex (RowBits)
open PulseSparsePlace (read)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq)
open PulseRoute (slots_unique slots_complete slots_iff Source)
open Dispatch (restoredRow fit portBits)
variable {u₀ v₀ : Source p 0 l}

open PulseSparse (occupied request)
open PulseSlot.Variable.Flex (requested)

open PulseSparseBridge (rowKernel addresses Compatible)
open PulseSlot.Variable.Flex (row_bound referenceSize shared as_reference)

open PulseSlot.Variable.Flex (no_overflow)
open PulseSparseBridge (Dense)
variable {l₁ : ℕ}

open PulseSlot (faithful noCross)
open Binary.Order (cellOrder physical_room)
open PulseSlot.Variable.Flex (port_eq)
open PulseCompact (totalWidth defect)

open PulseSparseBridge (Vec Kernel fits act act_apply Small gap)

namespace Wave

open PulseCompact (gridBits gridCode)
open PulseGrid (axisCircuit gridSequence axis_at)
open Dispatch.Coordinate (index dim)
open PulseCoordinate (Axis)
open PulseSparseBridge (digitBits)

open PulseSlot.Variable.Physical.Vacua (Print.assemble measure)
open OriginalAlphabet.VacuumGrid (prepError bank oneLine)
open Grid (spacing)
open PulseSparseBridge (column)

open PulseSlot.Variable.Physical.Vacua.Print (assemble)
open PulseSparseBridge (Gaussian)

open Compress (weight)
open PulseSparse (mem_support)
variable {a₁ : ℕ}

open OriginalAlphabet.Hot (rows)

open PulseSparseBridge (digitEquiv)
open ClockLift (Stripe.merge)
open PulseSlot.Variable.Physical.Vacua (merged)
open PulseSparseRotate (amp)

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

open PulseCompact (clockWord)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseSparseRotate (digitalError)
open PulseSparseSample (wordGate DataState)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot.Variable.Physical
open PulseSlot.Variable ( Pair paired paired_inj)

namespace Basis
open PulseSlot.Variable (Frame Letter gated both both_entry pair_full on_frame in_frame CharAt)
open PulseGrid (pair_at pairedCircuit letterCircuit letter_chosen idle_entry)
open PulseSparseBridge (Words raw)
open PulseSparseSample (action_run)
open HaarDynamics (chosen)
open Masked (loaded)

open Masked.Link (data scratch matchWidth)

open PulseSparseSample (slice)
open PulseSparseBridge (project)

open PulseSparseBridge (Compared Growth tail project_small decompose act_small project_inner)
open PulseSparseRotate (coordinateStage stage_gap)
open PulseSparseSample (words_tail words_project words_norm)
open PulseSparsePlace (rowWidth)
variable {M₁ B₂ τ₁ : ℕ}

open PulseSparseSample (sum_charges)
open PulseGrid (CoherentBound coherent_add)
open Finset (range)
universe ν

open HaarLoops (States)
open HaarDynamics (chosen)
open HaarTail (groupedPulse capacity)
open PulseSparseSample (comparison atStep rotatedData grouped prefix_drift prefix_guard start_error end_error)
open PulseGrid (initialGrid samplePrepared clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prep_clock)
open Dispatch.Coordinate.Inline (Valid)
open HaarFinalParam (cut power)
open PulseCompact.Program.Expanded (Represents)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type ν} {L' J' D' : ℕ} {a' A' C' : ℝ}

open PulseSparseSample (overallError)
open HaarDynamics (chosen_regime chosen_nonzero chosen_count)

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget)

open PaddedPhysical (orbit_end blockHamiltonian)
open PulseGrid (circuit_append circuit_idle)

open PaddedPhysical (repetitions)

open HaarTail (guardedBlock groupProduct groupedPulse_good)
open PulseSlot.Variable.Flex (size_pos)
open PulseCompact (defect groupCost)
variable {t₀ δ₀ : ℝ}

namespace Wide
set_option maxHeartbeats 1500000
section
variable {B₁ Q₁ J₁ : ℕ → ℕ}
variable {F₁ : ∀ z, Circuit (J₁ z+1)}
variable (hs : Fast S₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hf : Generation.Uniform parameters _ F₁)
include hs hm hk hp hb hq hc hj hm₁ hq₁ hf

theorem engine_issued :
    Generation.Uniform parameters _ (fun z =>
      Precise.engine (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (F₁ z)) := by
  have hn : Fast (fun _ : ℕ => (2:ℕ)) := fast_const 2
  have hw : Fast (fun _ : ℕ => (0:ℕ)) := fast_const 0
  have hr : Fast (fun _ : ℕ => (2:ℕ)^(0:ℕ)) := fast_const 1
  have ht := top_fast hs hn hm hc
  have hspan := ActiveKeys.span_fast hk hm hw hr hb hq hc hj hq₁ hf
  have hd : Fast (fun z => bytes 1 (2*C z)) := by
    simp only [Fan.bytes_eq,one_pow,one_mul]
    exact fmul (fast_const 4) (fmul (fast_const 2) hc)
  have hfan := Fine.release_uniform hs hm hc hd hm₁
  have hu := ClockLift.Cell.generated (D:=fun z => 2^widthN (K z+M z)) (U:=fun _ => 2^(0+1:ℕ))
    coeff_fast (ActiveKeys.fan_fast (W:=fun _ => 0) hs hn hm hr hc) hm hm₁ hk
    (ActiveKeys.count_fast hk hm) (ActiveKeys.alphabet_fast hw) hr hb hc hj hq hq₁ hfan hf
  exact (Window.compiler hk hm (fadd hp (fast_const 1)) hw hb ht hspan
    (fun z => GroupRows.enough (K z) (M z) (K z) 0 (B₁ z) (Q₁ z) (C z) (J₁ z)) hu.2.1).2.1

end

section
open PulseAddress (fdiv fmod)
open ClockLift.Stripe (first last)
variable {A₁ D₀ H₀ B₁ Q₁ J₁ : ℕ → ℕ} {R' : ℕ → Bool}
variable {F₁ : ∀ z, Circuit (J₁ z)}
variable (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hf : Generation.Uniform parameters _ F₁)
variable {U₀ : ∀ z, Circuit (2*C z + A₁ z)}
variable (ha : Fast A₁) (hc₀ : ∀ z, 0 < C z)
variable (hu : Uniform parameters _ U₀)
variable {Y₁ : ℕ → PulseChoice}
variable (hy : Fast (fun z => (Y₁ z).1)) (hv : Fast (fun z => (Y₁ z).2.1))
variable (hr : Fast (fun z => (Y₁ z).2.2.1)) (hk₁ : ∀ z, 0 < K z)
include hk₁ hy hv hm hk hp hb hq hc hj hm₁ hq₁ hf ha hc₀ hr hu

theorem step_uniform (h : ∀ z, Idle.input (B₁ z) (C z) ≤ J₁ z) :
    let W₁ := fun z => total 2 (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z) (J₁ z)
    let V₁ := fun z => step (K z) (P z) (B₁ z) (Q₁ z) (C z) (A₁ z) (Y₁ z) (U₀ z)
      (hm₁ z) (h z) (F₁ z)
    Fast W₁ ∧ Uniform parameters W₁ V₁ ∧ Uniform parameters W₁ (fun z => dagger (V₁ z)) := by
  have hn : Fast (fun _ : ℕ => (2:ℕ)) := fast_const 2
  obtain ⟨ht,hf',_⟩ := Idle.compiled (Idle.input_fast hb hc) hj h hf
  have hj' := fadd ht ht
  have hg := Echo.Local.uniform_trigger hf'
  have hw : Fast (fun _ : ℕ => (0:ℕ)) := fast_const 0
  have hr' : Fast (fun _ : ℕ => (2:ℕ)^(0:ℕ)) := fast_const 1
  have hs' := ActiveKeys.span_fast hk hm hw hr' hb hq hc hj' hq₁ hg
  have hd : Fast (fun z => (B₁ z)^2) := by simp only [sq]; exact fmul hb hb
  have hw' := occupiedWidth_fast hc ha
  have hs := ports_fast hk hp
  have hD := pulse_uniform hs hn hm hk hp hc hd (fmul hm hs') ha hm₁ hc₀ hr hu
    (engine_issued hs hm hk hp hb hq hc hj' hm₁ hq₁ hg)
  have hU := switched_uniform (Y₁:=Y₁) hn hm hk hp hc hd (fmul hm hs') hw' hk₁ hy hv hD.2.1
  exact ⟨width_fast hn hm hk hp hc hd (fmul hm hs') hw',hU,TMAdjoint.uniform_dagger hU⟩

end
end Wide

end Basis

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Pulse Slot Port Wide Reference
section

/-! Include external reference amplitudes for the full padded alphabet. -/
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
theorem wide_machine_reference (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → calibrated c (T c) (Z c))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hsparse : Fan.Request.limit z < 2^Fan.Request.exponent z)
    (hj : J z ≤ sparseDim z)
    (x : I → sparseFamily A (precisionFactor a) z (J z))
    (hn : HasSum (fun i => ∑ t, ‖x i t‖^2) 1)
    (ht : ∀ i t, x i t ≠ 0 → |PulseSlot.Signed.duration
      (Timed.precision A (precisionFactor a) (Fan.Request.input z)) t| ≤ 1) :
    let B := sparseBundle A (precisionFactor a) a dual T z hj (sparseDim_room hsparse)
    let y := fun i => evolveAll A (precisionFactor a) dual z (x i)
    let G := SparseFees.machine A (precisionFactor a) a dual ha₀ T Z Q J z
    let E := fun i => ‖run G (B (x i)) - B (y i)‖^2
    let F := fun i => ‖run (dagger G) (B (y i)) - B (x i)‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*Fan.Request.level z)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*Fan.Request.level z)) := by
  intro B y G E F
  let n := fun i => Real.sqrt (∑ t, ‖x i t‖^2)
  have ha' : HasSum (fun i => n i ^ 2) 1 := by
    simp only [n,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact hn
  unfold E F
  with_reducible refine (ActiveKeys.by_reference G (fun i => B (x i)) (fun i => B (y i))
    n _ (Real.exp_pos _).le ha' ?_)
  intro i
  unfold n G B y
  with_reducible exact (wide_machine_bound A a dual ha₀ Q J z hQ hz hA ha hL hd hd₁ hsparse hj
    (x i) (ht i))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Book

end
end
