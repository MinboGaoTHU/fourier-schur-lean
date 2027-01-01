import FourierSchur.PulseCircuits.VacuaPlane
import FourierSchur.PulseCircuits.PrepareSample
import FourierSchur.AlphabetCircuits.ActiveKeysPaidLeft
import FourierSchur.PulseCircuits.VariableVacuum
import FourierSchur.PulseCircuits.VacuaJoint
import FourierSchur.PulseGeneration.RouteInsertRateDense
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.PulseCircuits.PhysicalGuard
import FourierSchur.PulseCircuits.VacuaPrintRequest

-- Pulse Slot Vacua Sockets
section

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
    ActiveKeys.start K p w m+n*span c+g*bytes (2^w) (2*c) ≤ ActiveKeys.total K p w m n g b q c N :=
  Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

theorem space_for_time (K p w m n g b q c N : ℕ) :
    ActiveKeys.start K p w m+n*span c ≤ ActiveKeys.total K p w m n g b q c N :=
  (Nat.le_add_right _ _).trans (space_for_plane K p w m n g b q c N)

theorem store_field (K p w b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Fan.Planes (2^w) (2*c)) (u : Space (Masked.total K p w)) :
    ActiveKeys.register K p w b q N y z B u =
    ReachPad (space_for_plane K p w m n g b q c N)
      (slot (flat (ActiveKeys.start K p w m+n*span c) (g*bytes (2^w) (2*c))) (bundle (arrays B))
        (slot (flat _ (n*span c)) z (slot (flat _ m) y u))) := by
  rw [ActiveKeys.register,Interlock.Packet.attachAll,OriginalAlphabet.Select.attach_ket]
  let X := slot (flat (ActiveKeys.start K p w m+n*span c) (g*bytes (2^w) (2*c))) (bundle (arrays B))
    (slot (flat _ (n*span c)) z (slot (flat _ m) y u))
  change Model.clean _ _ (Model.clean _ _ (Model.clean _ 1 (Model.clean _ _ X))) = _
  rw [← ReachPad_add,← ReachPad_add,← ReachPad_add,← ReachPad_add,
    ReachPad_comp,ReachPad_comp,ReachPad_comp]

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Signal
section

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
      VacuumGrid.bank κ g r (PulseCompact.gridCode z) • seededData dual D v j := by
  rw [VacuumGrid.bank_at]
  exact VacuumGrid.projection false (seededData dual D v j) z

theorem prepared_eq (b q N : ℕ) (he : g = 2^p) (y : Bits m)
    (dual : Bool) (D : Haar.Design ((2^p)*(2^w))) (v : States k l (2^p) (2^w)) (j : Fin D.n) :
    ActiveKeys.prepared (c:=c) (B:=n)
      A₀ A₁ b q N he y (zeros (n*span c)) dual D v j =
      ReachPad (space_for_plane K p w m n g b q c N)
        (withSeed (Model.clean _ (n*span c)
          (Prepare.before A₀ A₁ (seededData dual D v j) y)) (plane g (2^w) (2*c))) := by
  subst g
  rw [ActiveKeys.prepared,ActiveKeys.signal,plane_as_sum,withSeed_sum,map_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [cell,ActiveKeys.openState,map_smul]
  erw [store_field (g:=2^p) (c:=c) (n:=n) K p w b q N y (zeros (n*span c))]
  change ReachPad _ (slot _ _ (slot _ _ (slot _ _ (Masked.loaded K p w (padData A₀ A₁
    (VacuumGrid.bank (2*c) (2^p) (2^w) (PulseCompact.gridCode z) • seededData dual D v j)))))) = _
  simp only [map_smul]
  rfl

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Branches
section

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
    withSeed (∑ i, u i) y = ∑ i, withSeed (u i) y := by
  unfold withSeed
  simp only [BinaryQFT.sum_at,Finset.sum_smul]
  rw [Finset.sum_comm]

def branches :=
  ∑ j : Fin dist.n, Prepare.before A₀ A₁ (seededData dual dist v j) (join (f j) t)

theorem branches_eq (b q N : ℕ) (he : g = 2^p) :
    (∑ j : Fin dist.n, ActiveKeys.prepared (c:=c) (B:=n) A₀ A₁ b q N he
      (join (f j) t) (zeros (n*span c)) dual dist v j) =
    ReachPad (space_for_plane K p w (s₀+m) n g b q c N)
      (withSeed (Model.clean _ (n*span c) (branches A₀ A₁ dual dist f t v))
        (plane g (2^w) (2*c))) := by
  rw [branches,map_sum,seed_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => prepared_eq A₀ A₁ b q N he _ dual dist v j

theorem before_norm :
    ‖Prepare.before A₀ A₁ v (join (zeros s₀) t)‖ = ‖v‖ := by
  exact ((slot (flat (Masked.total K p w) (s₀+m)) (join (zeros s₀) t)).norm_map _).trans
    (((Masked.loaded K p w).norm_map _).trans ((padData A₀ A₁).norm_map _))

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Injection
section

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
      VacuumGrid.prepError c g (2^w) * ‖v‖ := by
  rw [branches_eq,ReachPad_comp,← before_norm (s₀:=s₀) A₀ A₁ t v]
  exact joint_bound (n:=n*span c) (g:=g) (r:=2^w) (c:=c) (a:=a) hp hq
    ((space_for_plane K p w (s₀+m) n g b q c N).trans ht) U C _ _ hu hc

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Original Alphabet Active Keys Spectator Mass
section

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
    ‖run T a-b‖^2 = δ ∧ ‖run (dagger T) b-a‖^2 = δ := by
  intro T a b δ
  have ha : run U a = collect e u x := by simp only [a,collect,map_sum,hf]
  have hb : run U b = collect e u y := by simp only [b,collect,map_sum,hg]
  have h : ‖run T a-b‖^2 = δ := by
    unfold T
    rw [Interlock.close,run_append,run_append,run_dagger,← LinearIsometryEquiv.norm_map (run U) (_-_),
      map_sub,LinearIsometryEquiv.apply_symm_apply,ha,hb,branch_mass e u hu]
  exact ⟨h,by rw [Interlock.opposite,h]⟩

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
    (Summable E' ∧ Real.sqrt (∑' i, E' i) ≤ ε) := by
  intro T a b E E'
  let δ := fun i => ∑ j, ‖run V (x i j) - y i j‖^2
  have h (i : I) : E i = δ i ∧ E' i = δ i :=
    close_mass U e (u i) (hu i) (x i) (y i) (f i) (g i) (hf i) (hg i)
  rw [show E = δ from funext (fun i => (h i).1),show E' = δ from funext (fun i => (h i).2)]
  exact ⟨hv,hv⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Signal
section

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
    Inserts D (busLayout D m d B g r c s) := by
  have hh := (splice_is D m d).extend (B*span c)
  let u := bytes r (2*c)
  exact ((((hh.extend (g*u)).extend (g*(span c+u))).extend 1).extend (g*Cell.head r c)).extend s

theorem bus_slot (x : Bits k) (y : Bits m) (w : Bits d) (z : Bits (B*span c))
    (b : Fin g → Planes r (2*c)) (s : ℕ) :
    slot (busLayout k m d B g r c s) y
        (attachAll (k+d) B g r c s b (ket (join (join x w) z))) =
      attachAll (k+(m+d)) B g r c s b (ket (join (join x (join y w)) z)) := by
  have h := shell_append (k:=k+d) (n:=k+(m+d))
    (appendLayout (splice k m d) (B*span c)) y b s (ket (join (join x w) z))
  rw [slot_ket,append_pack,splice_pack] at h
  exact h

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Slot
section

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
      signal A₀ A₁ b q N he (join x y) z u v := by
  rw [signal_eq,signal_eq,weighted,weighted,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  refine congrArg (fun U => scan (dataLeft (2*c) u v) j • U) ?_
  unfold keepKey cell seed
  have h := bus_slot (Masked.ready (paired A₀ A₁ j.2)) x y z
    (Loss.observed (Fin.cast he) j.1) (space K g p w b q c N)
  exact h

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Keep
section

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
      (fun t => place (layoutKey A C a dual M (Z t)) (V t)) := by
  refine splice_uniform ((initial_fast limit_fast Rack.group_fast Rack.local_fast).comp hz)
    (hm.comp hz) ((extent_fast A C a dual (spectator_fast A C a dual hm)).comp hz) ?_ hV
  intro t
  let z := Z t
  exact layout_inserts (Masked.total (limit z) (groupBits z) (localBits z)) (M z)
    (prefixSize A C a dual z) (Fan.Request.count A C a dual z) (slots z)
    (2^localBits z) (depth A a z)
    (space (limit z) (slots z) (groupBits z) (localBits z) (capacity z) (Request.rounds z)
      (depth A a z) (Rack.workspace A a z))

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
      active A C a dual M z θ t he u L R dist v j := by
  unfold layoutKey single active packet enter
  have hh := keepKey_run (c:=depth A a z) (B:=Fan.Request.count A C a dual z)
    L R (capacity z) (Request.rounds z) (Rack.workspace A a z) he u
    (clockLoaded A C a dual (Fan.Request.input z) t θ)
    (Port.snapshot A C a dual (Fan.Request.input z) t θ) false
    ((preparation k l (2^groupBits z) (2^localBits z) dual dist v) j)
  unfold extent spectator prefixSize
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Spectator Join
section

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
      slot (layoutKey A C a dual M z) u (single A C a dual z θ t he L R dist v j) := by
  have h₁ := arm_state (M:=M) (z:=z) (θ:=θ) hQ t he u L R dist v j
  have h₂ := key_slot (z:=z) (θ:=θ) (M:=M) t he u L R dist v j
  exact h₁.trans h₂.symm

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Bare
section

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
      extent A C a dual (spectator A C a dual M) z := by
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
    (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
    (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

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
    (Summable E' ∧ Real.sqrt (∑' i, E' i) ≤ ε) := by
  unfold equipped
  with_reducible exact (joined_bound (V:=V) (ε:=ε) (arm A C a dual M Q z) (layoutKey A C a dual M z) u hu
    (fun i => single A C a dual z θ t he L R dist (x i))
    (fun i => single A C a dual z θ t he L R dist (y i))
    (fun i j => inlet A C a dual M z t he (u i j) L R dist (x i) j)
    (fun i j => inlet A C a dual M z t he (u i j) L R dist (y i) j)
    (fun i j => arm_slot (M:=M) (z:=z) (θ:=θ) hQ t he (u i j) L R dist (x i) j)
    (fun i j => arm_slot (M:=M) (z:=z) (θ:=θ) hQ t he (u i j) L R dist (y i) j) hV)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Clocked
section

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
    (h : Real.sqrt (∑' _ : Unit, a^2) ≤ ε) : a ≤ ε := by
  simpa [Real.sqrt_sq ha] using h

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
      Real.exp (-(Request.target A a)*Fan.Request.level z) := by
  intro y Y J
  have hs' := signed (M:=prefixSize A C a dual) (z:=z) (θ:=θ)
    hr hs t he (clockLoaded A C a dual (Fan.Request.input z) t θ) L R
    ha hA H hD hD₁ hC dist (fun _ : Unit => x) hd hk hl
    (by simp [hn]) (fun _ => hx) h o
  have hh := equipped_bound (M:=M) (z:=z) (θ:=θ) hQ t he L R dist
    (fun _ : Unit => u) (fun _ => hu) (fun _ => x) (fun _ => Y x)
    (Real.exp (-(Request.target A a)*Fan.Request.level z))
    (segment A C a dual (prefixSize A C a dual) z h.val o.val)
    (by unfold single; with_reducible exact hs')
  refine singleton_error (norm_nonneg _) ?_
  unfold clocked J
  with_reducible exact hh.1.2

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Close
section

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
    ‖run (Interlock.close V (extendCircuit h U)) (ReachPad h x) - ReachPad h y‖ ≤ δ + ε + δ := by
  rw [Interlock.close,run_append,run_append,run_dagger,
    ← LinearIsometryEquiv.norm_map (run V) (_-_),map_sub,LinearIsometryEquiv.apply_symm_apply]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad h v) _).trans
  refine add_le_add ?_ (by rwa [norm_sub_rev])
  apply (norm_sub_le_norm_sub_add_norm_sub _ (run (extendCircuit h U) (ReachPad h u)) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map,extend_action,← map_sub,LinearIsometry.norm_map]
  exact add_le_add hp ht

def widthPlus (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  extent A C a dual (spectator A C a dual M) z + w

theorem extra (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    extent A C a dual (spectator A C a dual M) z ≤ widthPlus A C a dual M z w :=
  Nat.le_add_right _ _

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
      Real.exp (-(Request.target A a)*Fan.Request.level z) := by
  have hT := target_pos hA a
  have hp := PulseGrid.quality_pos (by linarith : 0 < (Request.target A a+1)+1) ha
  rw [depth_eq]
  refine le_trans (VacuumGrid.prep_clock (K:=limit z) hL ha hp hD he rfl) ?_
  apply Real.exp_le_exp.mpr
  rw [neg_mul]
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold quality
  linarith only [ha,Nat.cast_nonneg (α:=ℝ) (power countPower),Nat.cast_nonneg (α:=ℝ) countPower]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Body Uniform
section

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
    Uniform parameters E (fun z => Interlock.close (U z) (F z)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hf) (TMAdjoint.uniform_dagger hu)

theorem widthPlus_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Fast (fun z => widthPlus A C a dual M z (W z)) :=
  fadd (extent_fast A C a dual (spectator_fast A C a dual hm)) hw

theorem clocked_uniform (hm : Fast M)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => extent A C a dual (spectator A C a dual M) (Z i))
      (fun i => clocked A C a dual M Q (Z i) (H i) (O i)) := by
  have ha := uniform_reindex (arm_uniform hm hq) hz
  have hs := (segment_uniform A C a dual (prefix_fast A C a dual) hz hh ho).1
  have he := key_uniform A C a dual hm hz hs
  unfold clocked equipped
  with_reducible exact uniform_close ha he

theorem pulseBody_uniform (hm : Fast M) (hw : Fast W)
    (hq : Uniform GridPrinter.Request.parameters _ Q)
    (hv : Uniform parameters _ V)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => widthPlus A C a dual M (Z i) (W (Z i)))
      (fun i => pulseBody A C a dual M Q (Z i) (W (Z i)) (V (Z i)) (H i) (O i)) := by
  have he := (widthPlus_fast A C a dual hm hw).comp hz
  have hs := clocked_uniform hm hq hz hh ho
  have hU := PulseSlot.Variable.Physical.extend_uniform he
    (fun i => extra A C a dual M (Z i) (W (Z i))) hs
  unfold pulseBody
  with_reducible exact uniform_close (uniform_reindex hv hz) hU

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Vacua Request
section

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
    Print.initial A C u dual z ≤ allowance A C u dual T z :=
  (ActiveKeys.blank_room A C u dual (memory u) z).trans
    (ActiveKeys.extra A C u dual (memory u) z (Print.extra A u T z))

theorem room_second (A C u : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    Print.initial A C u dual z + reserved A C u dual z + Print.width A u T z ≤
    allowance A C u dual T z := by
  rw [Print.width,Print.axes,← Nat.add_assoc,planeWidth]
  exact Nat.add_le_add_right
    (space_for_plane (Fan.Request.limit z) (groupBits z) (localBits z)
      (ActiveKeys.spectator A C u dual (memory u) z) (Fan.Request.count A C u dual z)
      (Fan.Request.slots z) (Request.capacity z) (Request.rounds z)
      (depth A u z) (Rack.workspace A u z)) _

theorem allowance_fast (A C u : ℝ) (dual : Bool) (ht : Fast T) :
    Fast (allowance A C u dual T) :=
  ActiveKeys.widthPlus_fast A C u dual (Print.memory_fast u) (Print.extra_fast A u ht)

theorem reserved_fast (A C u : ℝ) (dual : Bool) : Fast (reserved A C u dual) :=
  fmul (Fan.Request.count_fast A C u dual) (Port.span_fast (Fan.Request.depth_fast A u))

def entrance (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c + T c)) (z : ℕ) : Circuit (allowance A C u dual T z) :=
  joint (Print.initial A C u dual z) (reserved A C u dual z) (room_first A C u dual T z)
    (room_second A C u dual T z) (Print.sampler A C u dual hu z) (Print.gaussian A u T Z z)

theorem entrance_uniform (A C u : ℝ) (dual : Bool) (hu : 0 ≤ u) (ht : Fast T)
    (hz : Uniform parameters _ Z) :
    Uniform parameters (allowance A C u dual T) (entrance A C u dual hu T Z) ∧
    Uniform parameters (allowance A C u dual T) (fun z => dagger (entrance A C u dual hu T Z z)) :=
  joint_uniform (T:=reserved A C u dual)
    (fadd (Print.initial_fast A C u dual) (reserved_fast A C u dual))
    (allowance_fast A C u dual ht) (room_first A C u dual T) (room_second A C u dual T)
    (Print.sampler_uniform A C u dual hu).1 (Print.gaussian_uniform A u ht hz).1

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Design
section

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
    2^bits (Fan.Request.level z) countPower (Fan.Request.dim z) := by
  rw [Print.bit_sum,pow_add]

def design (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) : Haar.Design (dimension z) :=
  library.sampler (request_dim z) hL u

def key (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Fin (design u z hL).n → Bits (memory u z) :=
  Prepare.sampledKey (Print.bit_sum z) (request_dim z) hL u

theorem key_inj (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    Function.Injective (key u z hL) :=
  Prepare.key_injective (Print.bit_sum z) (request_dim z) hL u

theorem design_good (u : ℝ) (z : ℕ) (hL : 240 ≤ Fan.Request.level z) :
    (design u z hL).Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-((designCoefficient u:ℝ)*cut (Fan.Request.level z) countPower*Fan.Request.level z))) :=
  library.sampler_good (request_dim z) hL u

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Sample
section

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
      (clockReady A C u dual (Fan.Request.input z) t) x := by
  have hs := Prepare.enter (Print.bit_sum z) (request_dim z) hL hu dual L R x
    (clockReady A C u dual (Fan.Request.input z) t)
  dsimp only [Print.sampler,Print.walk,Print.memory,Print.initial,ActiveKeys.spectator,
    Fan.Request.prefixSize,Prepare.branched,branches,key,design,ActiveKeys.start,Masked.total,dataSize] at hs ⊢
  exact hs

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Input
section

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
      slot (flat (Masked.total K p w) m) y (Masked.loaded K p w (registerPair A₀ A₁ v)) := rfl

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end
