import Reference.PulseCircuits.VacuaPlane
import Reference.PulseCircuits.PrepareSample
import Reference.AlphabetCircuits.ActiveKeysPaidLeft
import Reference.PulseCircuits.VariableVacuum
import Reference.PulseCircuits.VacuaJoint
import Reference.PulseGeneration.RouteInsertRateDense
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.PulseCircuits.PhysicalGuard
import Reference.PulseCircuits.VacuaPrintRequest

-- Pulse Slot Vacua Sockets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical storage of a single field sample. Every displaced work register is prepared with zeros. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim field layout planeWidth index)
open Fan (bytes)
variable {N : ℕ}

open ShuffleLift (slot)
open Port (span)
open ActiveKeys (start total)
open HaarLoops (States)
variable {K p w k l q : ℕ}

theorem space_for_plane (K p w m n g b q c N : ℕ) :
    ActiveKeys.start K p w m+n*span c+g*bytes (2^w) (2*c) ≤ ActiveKeys.total K p w m n g b q c N := by sorry

theorem space_for_time (K p w m n g b q c N : ℕ) :
    ActiveKeys.start K p w m+n*span c ≤ ActiveKeys.total K p w m n g b q c N := by sorry

theorem store_field (K p w b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Fan.Planes (2^w) (2*c)) (u : Space (Masked.total K p w)) :
    ActiveKeys.register K p w b q N y z B u =
    ReachPad (space_for_plane K p w m n g b q c N)
      (slot (flat (ActiveKeys.start K p w m+n*span c) (g*bytes (2^w) (2*c))) (bundle (arrays B))
        (slot (flat _ (n*span c)) z (slot (flat _ m) y u))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the actual field amplitudes on each physical branch, including the sign convention and the library weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim field layout planeWidth index)
open Fan (bytes)
variable {N : ℕ}

open ShuffleLift (slot)
open Port (span)
open ActiveKeys (start total)
open HaarLoops (States)
variable {K p w k l q : ℕ}

open HaarLoops HaarDynamics HaarPulse HaarPulse.Pulse HaarTail PulseCoordinate FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

theorem cell (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r)
    (j : Fin D.n) (z : Axis g r → ZMod (2^κ)) :
    PulseGrid.average (basisMap k l g r false ((PaddedPhysical.preparation k l g r dual D v) j)) z =
      VacuumGrid.bank κ g r (PulseCompact.gridCode z) • seededData dual D v j := by sorry

theorem prepared_eq (b q N : ℕ) (he : g = 2^p) (y : Bits m)
    (dual : Bool) (D : Haar.Design ((2^p)*(2^w))) (v : States k l (2^p) (2^w)) (j : Fin D.n) :
    ActiveKeys.prepared (c:=c) (B:=n)
      A₀ A₁ b q N he y (zeros (n*span c)) dual D v j =
      ReachPad (space_for_plane K p w m n g b q c N)
        (withSeed (Model.clean _ (n*span c)
          (Prepare.before A₀ A₁ (seededData dual D v j) y)) (plane g (2^w) (2*c))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Branches
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The plane is shared by the superposition across the sampler. No sum of separate per-key approximation errors is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim field layout planeWidth index)
open Fan (bytes)
variable {N : ℕ}

open ShuffleLift (slot)
open Port (span)
open ActiveKeys (start total)
open HaarLoops (States)
variable {K p w k l q : ℕ}

open HaarLoops HaarDynamics HaarPulse HaarPulse.Pulse HaarTail PulseCoordinate FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

variable {s₀ : ℕ}
variable (dual : Bool) (dist : Haar.Design ((2^p)*(2^w)))
variable (f : Fin dist.n → Bits s₀) (t : Bits m) (v : States k l (2^p) (2^w))

theorem seed_sum {I : Type} [Fintype I] (u : I → Space m) (y : Space n) :
    withSeed (∑ i, u i) y = ∑ i, withSeed (u i) y := by sorry

def branches :=
  ∑ j : Fin dist.n, Prepare.before A₀ A₁ (seededData dual dist v j) (join (f j) t)

theorem branches_eq (b q N : ℕ) (he : g = 2^p) :
    (∑ j : Fin dist.n, ActiveKeys.prepared (c:=c) (B:=n) A₀ A₁ b q N he
      (join (f j) t) (zeros (n*span c)) dual dist v j) =
    ReachPad (space_for_plane K p w (s₀+m) n g b q c N)
      (withSeed (Model.clean _ (n*span c) (branches A₀ A₁ dual dist f t v))
        (plane g (2^w) (2*c))) := by sorry

theorem before_norm :
    ‖Prepare.before A₀ A₁ v (join (zeros s₀) t)‖ = ‖v‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Injection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical sampler and the entire plane act before the first signed pulse, preserving the unchanged clock input. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim field layout planeWidth index)
open Fan (bytes)
variable {N : ℕ}

open ShuffleLift (slot)
open Port (span)
open ActiveKeys (start total)
open HaarLoops (States)
variable {K p w k l q : ℕ}

open HaarLoops HaarDynamics HaarPulse HaarPulse.Pulse HaarTail PulseCoordinate FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

variable {s₀ : ℕ}
variable (dual : Bool) (dist : Haar.Design ((2^p)*(2^w)))
variable (f : Fin dist.n → Bits s₀) (t : Bits m) (v : States k l (2^p) (2^w))

variable {W : ℕ}

theorem injection (b q N : ℕ) (he : g = 2^p)
    (ht : ActiveKeys.total K p w (s₀+m) n g b q c N ≤ W)
    (hp : ActiveKeys.start K p w (s₀+m) ≤ W)
    (hq : ActiveKeys.start K p w (s₀+m) + n*span c +
      (dim g (2^w)*(2*c)+dim g (2^w)*a) ≤ W)
    (U : Circuit (ActiveKeys.start K p w (s₀+m))) (C : Circuit (2*c+a))
    (hu : run U (Prepare.before A₀ A₁ v (join (zeros s₀) t)) =
      branches A₀ A₁ dual dist f t v)
    (hc : ‖run C (ket (zeros (2*c+a))) - Model.clean (2*c) a
      (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ‖run (joint _ (n*span c) hp hq U (Print.assemble (dim g (2^w)) (2*c) a C))
        (ReachPad hp (Prepare.before A₀ A₁ v (join (zeros s₀) t))) -
      ReachPad ht (∑ j : Fin dist.n, ActiveKeys.prepared (c:=c) (B:=n) A₀ A₁ b q N he
        (join (f j) t) (zeros (n*span c)) dual dist v j)‖ ≤
      VacuumGrid.prepError c g (2^w) * ‖v‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Spectator Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single computed then uncomputed live table, with exact squared norm at arbitrary spectator labels and both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

theorem close_mass {V : Circuit k} (U : Circuit n) (e : Layout n k m)
    (u : Fin d → Bits m) (hu : Function.Injective u)
    (x y : Fin d → Space k) (f g : Fin d → Space n)
    (hf : ∀ i, run U (f i) = slot e (u i) (x i))
    (hg : ∀ i, run U (g i) = slot e (u i) (y i)) :
    let T := Interlock.close U (place e V)
    let a := ∑ i, f i
    let b := ∑ i, g i
    let δ := ∑ i, ‖run V (x i) - y i‖^2
    ‖run T a-b‖^2 = δ ∧ ‖run (dagger T) b-a‖^2 = δ := by sorry

theorem joined_bound {I : Type*} {ε : ℝ} {V : Circuit k} (U : Circuit n) (e : Layout n k m)
    (u : I → Fin d → Bits m) (hu : ∀ i, Function.Injective (u i))
    (x y : I → Fin d → Space k) (f g : I → Fin d → Space n)
    (hf : ∀ i j, run U (f i j) = slot e (u i j) (x i j))
    (hg : ∀ i j, run U (g i j) = slot e (u i j) (y i j))
    (hv : PulseGrid.CircuitBound V x y ε) :
    let T := Interlock.close U (place e V)
    let a := fun i => ∑ j, f i j
    let b := fun i => ∑ j, g i j
    let E := fun i => ‖run T (a i) - b i‖^2
    let E' := fun i => ‖run (dagger T) (b i) - a i‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ ε) ∧
    (Summable E' ∧ Real.sqrt (∑' i, E' i) ≤ ε) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical prepared states with arbitrary design-key spectators factor through the same embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

open ClockLift
open Interlock.Packet (attachAll)
open Port (span)
open Fan (Planes bytes)
variable {r c g B : ℕ}

def busLayout (D m d B g r c s : ℕ) :=
  shellLayout (appendLayout (splice D m d) (B*span c)) g r c s

theorem layout_inserts (D m d B g r c s : ℕ) :
    Inserts D (busLayout D m d B g r c s) := by sorry

theorem bus_slot (x : Bits k) (y : Bits m) (w : Bits d) (z : Bits (B*span c))
    (b : Fin g → Planes r (2*c)) (s : ℕ) :
    slot (busLayout k m d B g r c s) y
        (attachAll (k+d) B g r c s b (ket (join (join x w) z))) =
      attachAll (k+(m+d)) B g r c s b (ket (join (join x (join y w)) z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The spectator register appears immediately after the masked pair and before the command tape. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

open Binary.Order (physical_room cellOrder)
open RowMove.Matrix (token)
open Dispatch (live)
open FourierSchur.OriginalAlphabet.Coherent (Points scan)

open Interlock.Packet (attachAll Two)
open Interlock (joint)
open PulseCoordinate (basisMap)
open PulseGrid (average)
open PulseSlot.Variable (registerPair paired)

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open NandCompiler (ket join zeros)
open GridPrinter.Request (Input)
open Interlock (loader loaded_once)
open SmallEraseTM (uniform_flat)
open Model.Generation Computability
variable {d : ℕ}

def keepKey (K p w m d B g b q c N : ℕ) :
    Layout (total K p w (m+d) B g b q c N)
      (total K p w d B g b q c N) m :=
  busLayout (Masked.total K p w) m d B g (2^w) c (space K g p w b q c N)

theorem keepKey_run (b q N : ℕ) (he : g = 2^p) (x : Bits m) (y : Bits d)
    (z : Bits (B*span c)) (u : Bool) (v : W k l (2^p) (2^w)) :
    slot (keepKey K p w m d B g b q c N) x (signal A₀ A₁ b q N he y z u v) =
      signal A₀ A₁ b q N he (join x y) z u v := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Keep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generation and placement for the arbitrary retained seed, using only the prefix width as a new binary parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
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
open Device (gates)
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

def layoutKey (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :
    Layout (extent A C a dual (spectator A C a dual M) z)
      (extent A C a dual (prefixSize A C a dual) z) (M z) :=
  keepKey (limit z) (groupBits z) (localBits z) (M z) (prefixSize A C a dual z)
    (Fan.Request.count A C a dual z) (slots z) (capacity z) (Request.rounds z)
    (depth A a z) (Rack.workspace A a z)

theorem key_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M)
    {Z : ℕ → ℕ} (hz : Fast Z)
    {V : ∀ t, Circuit (extent A C a dual (prefixSize A C a dual) (Z t))}
    (hV : Uniform parameters _ V) :
    Uniform parameters (fun t => extent A C a dual (spectator A C a dual M) (Z t))
      (fun t => place (layoutKey A C a dual M (Z t)) (V t)) := by sorry

def single (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (L : Sector z k) (R : Sector z l)
    (dist : Haar.Design (dimension z)) :=
  packet A C a dual (prefixSize A C a dual) z θ t he
    (clockLoaded A C a dual (Fan.Request.input z) t θ) L R dist

theorem key_slot (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    slot (layoutKey A C a dual M z) u (single A C a dual z θ t he L R dist v j) =
      active A C a dual M z θ t he u L R dist v j := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! With the clock and all spectator bits explicitly present, an arbitrary generated subprogram is executed and the clock is returned clean. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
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
open Device (gates)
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

def equipped (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z : ℕ)
    (V : Circuit (extent A C a dual (prefixSize A C a dual) z)) :=
  Interlock.close (arm A C a dual M Q z) (place (layoutKey A C a dual M z) V)

theorem arm_slot (hQ : Supplied Q z θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    run (arm A C a dual M Q z) (inlet A C a dual M z t he u L R dist v j) =
      slot (layoutKey A C a dual M z) u (single A C a dual z θ t he L R dist v j) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Bare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Initial masked words and clock, with the work area entirely blank before vacuum and design preparation. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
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
open Device (gates)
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

theorem blank_room (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :
    start (limit z) (groupBits z) (localBits z) (spectator A C a dual M z) ≤
      extent A C a dual (spectator A C a dual M) z := by sorry

def bare (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (v : States k l (2^groupBits z) (2^localBits z)) :
    Space (extent A C a dual (spectator A C a dual M) z) :=
  ReachPad (blank_room A C a dual M z)
    (slot (flat (Masked.total (limit z) (groupBits z) (localBits z)) (spectator A C a dual M z))
      (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))
      (Masked.loaded (limit z) (groupBits z) (localBits z) (registerPair L R v)))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent command error summed over variable labels for the full physical circuit. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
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
open Device (gates)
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

theorem equipped_bound (hQ : Supplied Q z θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (u : I → Fin dist.n → Bits (M z)) (hu : ∀ i, Function.Injective (u i))
    (x y : I → States k l (2^groupBits z) (2^localBits z)) (ε : ℝ)
    (V : Circuit (extent A C a dual (prefixSize A C a dual) z))
    (hV : let J := single A C a dual z θ t he L R dist
          CircuitBound V (fun i => J (x i)) (fun i => J (y i)) ε) :
    let T := equipped A C a dual M Q z V
    let J := fun (i : I) (j : Fin dist.n) => inlet A C a dual M z t he (u i j) L R dist
    let X := fun (i : I) => ∑ j : Fin dist.n, J i j (x i) j
    let Y := fun (i : I) => ∑ j : Fin dist.n, J i j (y i) j
    let E := fun i => ‖run T (X i) - Y i‖^2
    let E' := fun i => ‖run (dagger T) (Y i) - X i‖^2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ ε) ∧
    (Summable E' ∧ Real.sqrt (∑' i, E' i) ≤ ε) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Clocked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Orthogonality of the retained seed turns a true-time command into a single physical operation on the superposition. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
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
open Device (gates)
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

theorem singleton_error {a ε : ℝ} (ha : 0 ≤ a)
    (h : Real.sqrt (∑' _ : Unit, a^2) ≤ ε) : a ≤ ε := by sorry

def clocked (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z h o : ℕ) :=
  equipped A C a dual M Q z (segment A C a dual (prefixSize A C a dual) z h o)

theorem clocked_bound (hQ : Supplied Q z θ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : ‖x‖ = 1) (hx : SetZero x)
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))))
    (u : Fin dist.n → Bits (M z)) (hu : Function.Injective u) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := QueryPrecision.evolution (blockHamiltonian k l (dimension z) dual) (dimension z:ℕ) y
    let J := fun v => ∑ j : Fin dist.n, inlet A C a dual M z t he (u j) L R dist v j
    ‖run (clocked A C a dual M Q z h.val o.val) (J x) - J (Y x)‖ ≤
      Real.exp (-(Request.target A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Close
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Padding with clean final qubits incurs no amplification of either endpoint error. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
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
open Device (gates)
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

theorem two_caps {n N : ℕ} (h : n ≤ N) (V : Circuit N) (U : Circuit n)
    {δ ε : ℝ} (x y u v : Space n)
    (hp : ‖run V (ReachPad h x) - ReachPad h u‖ ≤ δ)
    (hr : ‖run V (ReachPad h y) - ReachPad h v‖ ≤ δ)
    (ht : ‖run U u - v‖ ≤ ε) :
    ‖run (Interlock.close V (extendCircuit h U)) (ReachPad h x) - ReachPad h y‖ ≤ δ + ε + δ := by sorry

def widthPlus (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  extent A C a dual (spectator A C a dual M) z + w

theorem extra (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    extent A C a dual (spectator A C a dual M) z ≤ widthPlus A C a dual M z w := by sorry

def fresh (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) (w : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (L : Sector z k) (R : Sector z l)
    (x : States k l (2^groupBits z) (2^localBits z)) :=
  ReachPad (extra A C a dual M z w) (bare A C a dual M z t L R x)

def pulseBody (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z w : ℕ)
    (V : Circuit (widthPlus A C a dual M z w)) (h o : ℕ) :=
  Interlock.close V (extendCircuit (extra A C a dual M z w) (clocked A C a dual M Q z h o))

def Cap (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (widthPlus A C a dual M z w)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (L : Sector z k) (R : Sector z l)
    (dist : Haar.Design (dimension z)) (u : Fin dist.n → Bits (M z)) : Prop :=
  ∀ v : States k l (2^groupBits z) (2^localBits z),
    ‖run V (fresh A C a dual M z w t L R v) -
      ReachPad (extra A C a dual M z w)
        (∑ j : Fin dist.n, inlet A C a dual M z t he (u j) L R dist v j)‖ ≤
      VacuumGrid.prepError (depth A a z) (slots z) (2^localBits z) * ‖v‖

theorem cap_price (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hL : 240 ≤ Fan.Request.level z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    VacuumGrid.prepError (depth A a z) (slots z) (2^localBits z) ≤
      Real.exp (-(Request.target A a)*Fan.Request.level z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Body Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation of each physical command including both instances of the design preparation and the computed pulse table. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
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
open Device (gates)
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

variable {Z W H O : ℕ → ℕ}
variable {V : ∀ z, Circuit (widthPlus A C a dual M z (W z))}

theorem uniform_close {E : ℕ → ℕ} {U F : ∀ z, Circuit (E z)}
    (hu : Uniform parameters E U) (hf : Uniform parameters E F) :
    Uniform parameters E (fun z => Interlock.close (U z) (F z)) := by sorry

theorem widthPlus_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Fast (fun z => widthPlus A C a dual M z (W z)) := by sorry

theorem clocked_uniform (hm : Fast M)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => extent A C a dual (spectator A C a dual M) (Z i))
      (fun i => clocked A C a dual M Q (Z i) (H i) (O i)) := by sorry

theorem pulseBody_uniform (hm : Fast M) (hw : Fast W)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => pulseBody A C a dual M Q (Z i) (W (Z i)) (V (Z i)) (H i) (O i)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Allocate time, key and field for every binary input, including those below the accuracy threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

abbrev allowance (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  widthPlus A C u dual (memory u) z (Print.extra A u T z)

abbrev reserved (A C u : ℝ) (dual : Bool) (z : ℕ) :=
  Fan.Request.count A C u dual z * span (depth A u z)

theorem room_first (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    Print.initial A C u dual z ≤ allowance A C u dual T z := by sorry

theorem room_second (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    Print.initial A C u dual z + reserved A C u dual z + Print.width A u T z ≤
    allowance A C u dual T z := by sorry

theorem allowance_fast (A C u : ℝ) (dual : Bool) (ht : Fast T) :
    Fast (allowance A C u dual T) := by sorry

theorem reserved_fast (A C u : ℝ) (dual : Bool) : Fast (reserved A C u dual) := by sorry

def entrance (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c + T c)) (z : ℕ) : Circuit (allowance A C u dual T z) :=
  joint (Print.initial A C u dual z) (reserved A C u dual z) (room_first A C u dual T z)
    (room_second A C u dual T z) (Print.sampler A C u dual hu z) (Print.gaussian A u T Z z)

theorem entrance_uniform (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (ht : Fast T)
    (hz : Uniform parameters _ Z) :
    Uniform parameters (allowance A C u dual T) (entrance A C u dual hu T Z) ∧
    Uniform parameters (allowance A C u dual T) (fun z => dagger (entrance A C u dual hu T Z z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One fixed sampler from the library at the actual request dimension. Its keys are shared by the two coherent words. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

open HaarFinalParam (bits cut)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open ActiveKeys (dimension clockReady)

theorem request_dim (z : ℕ) : dimension z =
    2^bits (Fan.Request.level z) countPower (Fan.Request.dim z) := by sorry

def design (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) : Haar.Design (dimension z) :=
  library.sampler (request_dim z) hL u

def key (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Fin (design u z hL).n → Bits (memory u z) :=
  Prepare.sampledKey (Print.bit_sum z) (request_dim z) hL u

theorem key_inj (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Function.Injective (key u z hL) := by sorry

theorem design_good (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    (design u z hL).Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-((designCoefficient u:ℝ)*cut (Fan.Request.level z) countPower*Fan.Request.level z))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same emitted sample request produces the coherent input branches. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open Fan.Request (depth)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector)
open Print (memory)
open Interlock.Packet (ClockInput)
open DigitalPulse.Edge.Dispatch.Coordinate (planeWidth)
open Fan (bytes)
open Port (span)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
variable {A C u : ℝ} {dual : Bool} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c + T c)}
variable {z k l : ℕ}

open HaarFinalParam (bits cut)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open ActiveKeys (dimension clockReady)

attribute [local irreducible] Nat.unpair

theorem sample_act (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (t : ClockInput A C (Fan.Request.input z))
    (L : ActiveKeys.Sector z k) (R : ActiveKeys.Sector z l) (x : States k l (2^groupBits z) (2^localBits z)) :
    run (Print.sampler A C u dual hu z)
      (Prepare.before L R x (join (zeros (memory u z)) (clockReady A C u dual (Fan.Request.input z) t))) =
    branches L R dual (design u z hL) (key u z hL)
      (clockReady A C u dual (Fan.Request.input z) t) x := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identification of the incoming words with their norm-preserving physical embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim field layout planeWidth index)
open Fan (bytes)
variable {N : ℕ}

open ShuffleLift (slot)
open Port (span)
open ActiveKeys (start total)
open HaarLoops (States)
variable {K p w k l q : ℕ}

open HaarLoops HaarDynamics HaarPulse HaarPulse.Pulse HaarTail PulseCoordinate FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

theorem before_slot (v : States k l (2^p) (2^w)) (y : Bits m) :
    Prepare.before A₀ A₁ v y =
      slot (flat (Masked.total K p w) m) y (Masked.loaded K p w (registerPair A₀ A₁ v)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end
