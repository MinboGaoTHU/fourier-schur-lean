import FourierSchur.PulseGeneration.BookReferenceKernel

-- Digital Pulse Edge TM Book Plane
section

/-! The physical bank has all four planes, the complete workspace, and either Fourier branch. -/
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
abbrev extra (a : ℕ) := dim 1 1 * a
abbrev occupiedWidth (c a : ℕ) := grid (2*c) + extra a

def vacuum (c a : ℕ) (C : Circuit (2*c+a)) : Circuit (occupiedWidth c a) :=
  assemble (dim 1 1) (2*c) a C

def harmonic (c a : ℕ) (r : Bool) : Circuit (occupiedWidth c a) :=
  Dispatch.Coordinate.lift (extra a) (transform (2*c) r)

def localGates (c a : ℕ) (r : Bool) (C : Circuit (2*c+a)) : Circuit (occupiedWidth c a) :=
  vacuum c a C ++ harmonic c a r

def load (c a : ℕ) : Space (gridBits 1 1 (2*c)) →ₗᵢ[ℂ] Space (occupiedWidth c a) :=
  (Model.clean (grid (2*c)) (extra a)).comp (transport (shape (2*c))).toLinearIsometry

theorem harmonic_run (hc : 0 < c) (a : ℕ) (r : Bool) (x : Space (gridBits 1 1 (2*c))) :
    run (harmonic c a r) (load c a x) = load c a (run (PulseSparsePlace.fourier (2*c) r) x) := by
  change run (Dispatch.Coordinate.lift _ _) (Model.clean _ _ (transport (shape _) x)) = _
  rw [Dispatch.Coordinate.lift_run,transform_run (by omega)]
  rfl

def calibrated (c a : ℕ) (C : Circuit (2*c+a)) :=
  ‖run C (ket (zeros (2*c+a))) - Model.clean (2*c) a (oneLine (2*c))‖ ≤
    5 * spacing (2^(2*c))

theorem vacuum_error (c a : ℕ) (C : Circuit (2*c+a)) (hC : calibrated c a C) :
    ‖run (vacuum c a C) (ket (zeros _)) - load c a (VacuumGrid.bank (2*c) 1 1)‖ ≤ prepError c 1 1 := by
  rw [vacuum,PulseSlot.Variable.Physical.Vacua.Print.action]
  exact measure (index 1 1) C hC

def startup (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) :=
  load c a (run P (ket (zeros _)))

def ready (c a : ℕ) (C : Circuit (2*c+a)) :=
  run (vacuum c a C) (ket (zeros _))

theorem startup_unit (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) :
    ‖startup c a P‖ = 1 := by
  rw [startup,LinearIsometry.norm_map,LinearIsometryEquiv.norm_map]
  exact ExactThree.ket_norm _

theorem ready_unit (c a : ℕ) (C : Circuit (2*c+a)) : ‖ready c a C‖ = 1 := by
  rw [ready,LinearIsometryEquiv.norm_map]
  exact ExactThree.ket_norm _

theorem startup_error (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) :
    ‖ready c a C - startup c a P‖ ≤ 2 * prepError c 1 1 := by
  rw [two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (load c a (VacuumGrid.bank (2*c) 1 1)) _).trans
  apply add_le_add (vacuum_error c a C hC)
  rw [startup,← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  exact hP.2

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Vacuum Codec
section

/-! A vacuum-preserving code for the signed Gaussian initializer. The estimate holds on the entire input space. -/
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

def target (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :=
  (load c a).comp (run (P ++ PulseSparsePlace.fourier (2*c) r)).toLinearIsometry

def adjust (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) :=
  Gauge.align (startup_unit c a P) (ready_unit c a C)

def codec (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) :
    Space (gridBits 1 1 (2*c)) →ₗᵢ[ℂ] Space (occupiedWidth c a) :=
  ((run (vacuum c a C)).symm.toLinearIsometry).comp
    ((adjust c a P C).toLinearIsometry.comp ((load c a).comp (run P).toLinearIsometry))

theorem codec_apply (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (x) :
    codec c a P C x = (run (vacuum c a C)).symm (adjust c a P C (load c a (run P x))) :=
  rfl

theorem codec_zero (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) :
    codec c a P C (ket (zeros _)) = ket (zeros _) := by
  rw [codec_apply]
  change (run (vacuum c a C)).symm (adjust c a P C (startup c a P)) = _
  rw [adjust,Gauge.align_zero,ready,LinearIsometryEquiv.symm_apply_apply]

theorem codec_accuracy (hc : 0 < c) (a : ℕ)
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) (r : Bool) (x : Space (gridBits 1 1 (2*c))) :
    ‖run (localGates c a r C) (codec c a P C x) - target c a P r x‖ ≤
      10 * prepError c 1 1 * ‖x‖ := by
  change ‖run (localGates c a r C) (codec c a P C x) -
    load c a (run (P ++ PulseSparsePlace.fourier (2*c) r) x)‖ ≤ _
  rw [localGates,run_append,codec_apply,LinearIsometryEquiv.apply_symm_apply,run_append,
    ← harmonic_run hc,← map_sub,LinearIsometryEquiv.norm_map,adjust]
  refine (Gauge.align_distance (startup_unit c a P) (ready_unit c a C) (load c a (run P x))).trans ?_
  rw [LinearIsometry.norm_map,LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (by linarith [startup_error c a P C hP hC]) (norm_nonneg _)

def encoded (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (u : Point c) :=
  codec c a P C (ket (digitBits u))

theorem encoded_blank (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) :
    encoded c a P C 0 = ket (zeros _) := by
  rw [encoded,PulseSparseBridge.digit_zero,codec_zero]

theorem encoded_inner (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (u v : Point c) :
    ⟪encoded c a P C u,encoded c a P C v⟫_ℂ = if u = v then 1 else 0 := by
  rw [encoded,encoded,LinearIsometry.inner_map_map,Dispatch.ket_product]
  simp only [(PulseSparseBridge.digit_inj _).eq_iff]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Plane Print
section

/-! Definition 2.1 generation, for the four-coordinate preparation and the optional centered transform. -/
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

open Hot.Actual (pair_nat)
open Dispatch.Coordinate (key sizes lift_width)
open PulseSlot.Variable.Physical.Vacua.Print (count)
open TMAdjoint (uniform_append uniform_dagger)
variable {D₀ : ℕ → ℕ} {R' : ℕ → Bool}

theorem grid_fast (hc : Fast C) : Fast (fun z => grid (2*C z)) :=
  fmul (fast_const _) (fmul (fast_const 2) hc)

theorem occupiedWidth_fast (hc : Fast C) (hd : Fast D₀) :
    Fast (fun z => occupiedWidth (C z) (D₀ z)) :=
  fadd (grid_fast hc) (fmul (fast_const _) hd)

theorem transform_uniform (hc : Fast C) (hc₀ : ∀ z, 0 < C z) (hr : Fast R') :
    Uniform parameters (fun z => grid (2*C z)) (fun z => transform (2*C z) (R' z)) := by
  have hk : Fast (fun z => key 1 1 (C z)) :=
    pair_nat (nat_sub.comp ((fmul (fast_const 2) hc).pair (fast_const 1)))
      (fast_const _)
  have hu := SmallUniform.uniform_reindex GridPrinter.bank_uniform hk
  have hf : Uniform parameters (fun z => grid (2*C z)) (fun z => GridPrinter.bank (dim 1 1) (2*C z)) := by
    refine GridPrinter.Request.change_width hu ?_ ?_
    · intro z
      obtain ⟨hs,hd⟩ := sizes (by decide : 0 < 1) (by decide : 0 < 1) (hc₀ z)
      unfold GridPrinter.grid
      rw [hs,hd]
    · intro z
      obtain ⟨hs,hd⟩ := sizes (by decide : 0 < 1) (by decide : 0 < 1) (hc₀ z)
      unfold GridPrinter.grid
      rw [hs,hd]
  exact PulseAddress.guard_uniform hr (grid_fast hc) hf

theorem local_uniform (hc : Fast C) (hc₀ : ∀ z, 0 < C z) (hd : Fast D₀) (hr : Fast R')
    {U₀ : ∀ z, Circuit (2*C z+D₀ z)} (hu : Uniform parameters _ U₀) :
    let W := fun z => occupiedWidth (C z) (D₀ z)
    let V := fun z => localGates (C z) (D₀ z) (R' z) (U₀ z)
    Uniform parameters W V ∧ Uniform parameters W (fun z => dagger (V z)) := by
  have hv := PulseSlot.Variable.Physical.Vacua.Print.generated (fast_const (dim 1 1))
    (fmul (fast_const 2) hc) hd (fun _ => by decide) (fun z => by
      exact Nat.mul_pos (by decide) (hc₀ z)) hu
  have ht := lift_width (grid_fast hc) (fmul (fast_const (dim 1 1)) hd) (transform_uniform hc hc₀ hr)
  have hg := uniform_append hv.1 ht
  exact ⟨hg,uniform_dagger hg⟩

theorem local_cost (hc : 0 < c) (r : Bool) (C : Circuit (2*c+a)) :
    0 < (localGates c a r C).length ∧
      (localGates c a r C).length ≤ 4*(C.length + 2 + ((2*c)^2 + 3*(2*c) + 2)) := by
  rw [localGates,List.length_append,vacuum,count _ _ _ _ (by omega),harmonic,Dispatch.Coordinate.lift,
    place_length,transform]
  have hd : dim 1 1 = 4 := rfl
  cases r
  · simp only [Bool.false_eq_true,if_false,List.length_nil,hd]
    omega
  simp only [if_true,GridPrinter.bank_length,hd]
  have h := PulseGrid.centered_length (2*c)
  omega

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Bank
section

/-! A comparison operator on a whole bank of occupied slots. This operator is used only in the proof. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Bank
open scoped ComplexConjugate InnerProductSpace Classical
open Model Control GridTensorCore OriginalAlphabet.Hot
variable {n m N a : ℕ}
theorem placed (L : Wires (fun _ : Fin m => n) N) (v : Fin m → Space n) (i : Fin m)
    (e : Layout N n a) (he : ∀ j, e (.inl j) = L ⟨i,j⟩) (C : UnitaryOn n) :
    Model.extend e C (state L v) = state L (Function.update v i (C (v i))) := by
  apply PiLp.ext
  intro b
  let c := ∏ j ∈ Finset.univ.erase i, v j (GridTensorCore.read L b j)
  have hread : (splitBits e b).2 = GridTensorCore.read L b i := by
    funext j
    rw [splitBits_active,he,read_at]
  have hsplit : split e (state L v) (splitBits e b).1 = c • v i := by
    apply PiLp.ext
    intro x
    change state L v (overwrite e b x) = _
    rw [state_at,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      PiLp.smul_apply,smul_eq_mul,mul_comm c]
    have hx : GridTensorCore.read L (overwrite e b x) i = x := by
      funext j
      rw [read_at,← he,overwrite_active]
    rw [hx]
    congr 1
    unfold c
    exact Finset.prod_congr rfl fun j hj => by rw [off_slot L i e he b x (Finset.mem_erase.mp hj).1]
  rw [extend_apply,hsplit,hread,map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm c,
    state_at,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  unfold c
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

noncomputable def sweep (m : ℕ) (U : UnitaryOn n) : List (Fin m) → UnitaryOn (m*n)
  | [] => LinearIsometryEquiv.refl _ _
  | i::is => (Model.extend (bankLayout (OriginalAlphabet.Hot.rows m n) i) U).trans (sweep m U is)

theorem apply_sweep (U : UnitaryOn n) (l : List (Fin m)) (h : l.Nodup) (v : Fin m → Space n) :
    sweep m U l (state (OriginalAlphabet.Hot.rows m n) v) =
      state (OriginalAlphabet.Hot.rows m n) (fun i => if i ∈ l then U (v i) else v i) := by
  induction l generalizing v with
  | nil => simp [sweep]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [sweep,LinearIsometryEquiv.trans_apply,placed _ _ _ _ (bankLayout_at _ _),ih hl]
    apply congrArg (state _)
    funext j
    by_cases he : j=i
    · subst j; simp [hi]
    simp [he]

theorem real_sweep (C : Circuit n) (l : List (Fin m)) (x : Space (m*n)) :
    sweep m (run C) l x = run (OriginalAlphabet.Hot.batch (OriginalAlphabet.Hot.rows m n) (fun _ => C) l) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change _ = run (place (bankLayout (OriginalAlphabet.Hot.rows m n) i) C ++ OriginalAlphabet.Hot.batch (OriginalAlphabet.Hot.rows m n) (fun _ => C) l) x
    rw [sweep,LinearIsometryEquiv.trans_apply,run_append,run_place,ih]

def many (m : ℕ) (U : UnitaryOn n) := sweep m U (List.finRange m)

theorem many_apply (m : ℕ) (U : UnitaryOn n) (v : Fin m → Space n) :
    many m U (state (OriginalAlphabet.Hot.rows m n) v) = state (OriginalAlphabet.Hot.rows m n) (fun i => U (v i)) := by
  rw [many,apply_sweep U _ (List.nodup_finRange _)]
  simp

theorem real_many (m : ℕ) (C : Circuit n) :
    many m (run C) = run (OriginalAlphabet.PulseAddress.Bank.bank (fun _ : Fin m => C)) :=
  LinearIsometryEquiv.ext (real_sweep C _)

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Bank

end
end

-- Digital Pulse Edge TM Book Bank Bound
section

/-! Dimension-free gate replacement on arbitrary entangled inputs, including inverse gates and external references. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Bank
open scoped ComplexConjugate InnerProductSpace Classical
open Model Control GridTensorCore OriginalAlphabet.Hot
variable {n m N a : ℕ}

def Close (U V : UnitaryOn n) (δ : ℝ) := ∀ x, ‖U x - V x‖ ≤ δ * ‖x‖
variable {U V : UnitaryOn n} {δ : ℝ}

theorem Close.zero (h : Close U V δ) : 0 ≤ δ := by
  have hx := h (NandCompiler.ket (NandCompiler.zeros n))
  rw [show ‖NandCompiler.ket (NandCompiler.zeros n)‖ = 1 from ExactThree.ket_norm _,mul_one] at hx
  exact (norm_nonneg _).trans hx

theorem Close.extend (h : Close U V δ) (e : Layout N n a) :
    Close (Model.extend e U) (Model.extend e V) δ := by
  have hd : ‖Model.difference U V‖ ≤ δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ h.zero
    intro x
    rw [Model.difference_apply]
    exact h x
  rw [← Model.extend_error e] at hd
  intro x
  rw [← Model.difference_apply]
  exact ((Model.difference _ _).le_opNorm x).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem Close.adjoint (h : Close U V δ) : Close U.symm V.symm δ := by
  intro x
  have he := h (V.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] at he
  rw [← U.norm_map, map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he

theorem Close.product {W R : UnitaryOn n} {ε : ℝ} (h : Close U V δ) (g : Close W R ε) :
    Close (U.trans W) (V.trans R) (δ+ε) := by
  intro x
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W (V x)) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add (h x) ((g _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))

theorem Close.same (U : UnitaryOn n) : Close U U 0 := fun _ => by simp

theorem Close.sweep (h : Close U V δ) (l : List (Fin m)) :
    Close (Bank.sweep m U l) (Bank.sweep m V l) (l.length*δ) := by
  induction l with
  | nil => simp only [Bank.sweep,List.length_nil,Nat.cast_zero,zero_mul];exact Close.same _
  | cons i l ih =>
    rw [Bank.sweep,Bank.sweep,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (h.extend _).product ih

theorem Close.parallel (h : Close U V δ) (m : ℕ) :
    Close (many m U) (many m V) (m*δ) := by
  have hh := h.sweep (List.finRange m)
  rw [List.length_finRange] at hh
  exact hh

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Bank

end
end

-- Digital Pulse Edge TM Book Plane Bound
section

/-! Uniform physical and mathematical array operators differ by at most ten times the one-row error per slot. -/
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

def corrected (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (C : Circuit (2*c+a)) : UnitaryOn (occupiedWidth c a) :=
  ((run (vacuum c a C)).trans (adjust c a P C).symm).trans (run (harmonic c a r))

theorem corrects (hc : 0 < c) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (C : Circuit (2*c+a)) (u : Point c) :
    corrected c a P r C (encoded c a P C u) = load c a (column P r u) := by
  rw [corrected,encoded,codec_apply,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply,harmonic_run hc,
    PulseSparseBridge.column,run_append]

theorem close (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) :
    Bank.Close (run (localGates c a r C)) (corrected c a P r C) (10 * prepError c 1 1) := by
  intro x
  rw [localGates,run_append,corrected,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    ← map_sub,LinearIsometryEquiv.norm_map,← (adjust c a P C).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,adjust]
  refine (Gauge.align_distance (startup_unit c a P) (ready_unit c a C) (run (vacuum c a C) x)).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (by linarith [startup_error c a P C hP hC]) (norm_nonneg _)

def allGates (m c a : ℕ) (r : Bool) (C : Circuit (2*c+a)) :=
  PulseAddress.Bank.bank (fun _ : Fin m => localGates c a r C)

theorem bank_close (m : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) :
    Bank.Close (run (allGates m c a r C)) (Bank.many m (corrected c a P r C))
      (m * (10 * prepError c 1 1)) := by
  rw [allGates,← Bank.real_many]
  exact (close P r C hP hC).parallel m

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Plane Bank
section

/-! Uniform generation, inverse generation, width and price for the full array, including the variable momentum choice. -/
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

variable {D₀ : ℕ → ℕ} {R' : ℕ → Bool}

theorem printed (hm : Fast M) (hm₀ : ∀ z, 0 < M z)
    (hc : Fast C) (hc₀ : ∀ z, 0 < C z) (hd : Fast D₀) (hr : Fast R')
    {U₀ : ∀ z, Circuit (2*C z+D₀ z)} (hu : Uniform parameters _ U₀) :
    let W := fun z => M z * occupiedWidth (C z) (D₀ z)
    let V := fun z => allGates (M z) (C z) (D₀ z) (R' z) (U₀ z)
    Fast W ∧ Uniform parameters W V ∧ Uniform parameters W (fun z => dagger (V z)) := by
  have hv := (local_uniform hc hc₀ hd hr hu).1
  have hw := occupiedWidth_fast hc hd
  have ht := PulseAddress.Bank.uniform (D:=fun z _ => localGates (C z) (D₀ z) (R' z) (U₀ z))
    hm₀ hm hw (SmallUniform.uniform_reindex hv TMPair.unpair.fst)
    (fun z _ => (local_cost (hc₀ z) (R' z) (U₀ z)).1)
  exact ⟨fmul hm hw,ht,TMAdjoint.uniform_dagger ht⟩

theorem price (hc : 0 < c) (m : ℕ) (r : Bool) (C : Circuit (2*c+a)) :
    (allGates m c a r C).length ≤ m*(4*(C.length + 2 + ((2*c)^2 + 3*(2*c) + 2))) :=
  (PulseAddress.Bank.length_bank (fun _ : Fin m => localGates c a r C)
    (l:=1) (fun _ => local_cost hc r C)).2

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Choose
section

/-! Reading and writing arbitrary row payloads through a sorted finite set of visible addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Compress
open scoped ComplexConjugate InnerProductSpace Classical
open Model RoutingRecord NandCompiler
variable {m p n N : ℕ} {E : Type} {S : Finset (Word p)}

def choose (m : ℕ) (S : Finset (Word p)) (d : E) (x : Word p → E) (i : Fin m) :=
  if h : i.val < S.card then x (S.orderEmbOfFin rfl ⟨i.val,h⟩) else d

def scatter (hs : S.card ≤ m) (d : E) (x : Fin m → E) (j : Word p) :=
  if h : j ∈ S then x (Fin.castLE hs ((S.orderIsoOfFin rfl).symm ⟨j,h⟩)) else d

theorem read_slot (hs : S.card ≤ m) (d : E) (x : Fin m → E) (j : Fin S.card) :
    scatter hs d x (S.orderEmbOfFin rfl j) = x (Fin.castLE hs j) := by
  let i := S.orderIsoOfFin rfl j
  change scatter hs d x i.val = _
  rw [scatter,dif_pos i.property]
  change x (Fin.castLE hs ((S.orderIsoOfFin rfl).symm i)) = _
  simp [i]

theorem scatter_choose (hs : S.card ≤ m) (d : E) (x : Word p → E)
    (h : ∀ j, j ∉ S → x j = d) :
    scatter hs d (choose m S d x) = x := by
  funext j
  by_cases hj : j ∈ S
  · obtain ⟨i,hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨j,hj⟩
    have hi' : S.orderEmbOfFin rfl i = j := congrArg Subtype.val hi
    rw [← hi',read_slot,choose,dif_pos (show (Fin.castLE hs i).val < S.card from i.isLt)]
    rfl
  rw [scatter,dif_neg hj,h j hj]

theorem choose_scatter (hs : S.card ≤ m) (d : E) (x : Fin m → E)
    (h : ∀ i : Fin m, S.card ≤ i.val → x i = d) :
    choose m S d (scatter hs d x) = x := by
  funext i
  unfold choose
  split
  · rw [read_slot]
    rfl
  exact (h i (by omega)).symm

theorem product (hs : S.card ≤ m) (e : E) (x : Word p → E) (f : E → ℂ)
    (he : f e = 1) (h : ∀ j, j ∉ S → f (x j) = 1) :
    (∏ i, f (choose m S e x i)) = ∏ j, f (x j) := by
  let R := Finset.univ.filter (fun i : Fin m => i.val < S.card)
  have hr : (∏ i, f (choose m S e x i)) = ∏ i ∈ R, f (choose m S e x i) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [choose,dif_neg (by simpa [R] using hi),he]
  have hu : (∏ j, f (x j)) = ∏ j ∈ S, f (x j) := by
    symm
    exact Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => h j hj)
  rw [hr,hu]
  refine Finset.prod_bij (fun i hi => S.orderEmbOfFin rfl ⟨i.val,(Finset.mem_filter.mp hi).2⟩)
    (fun i hi => S.orderEmbOfFin_mem rfl _) ?_ ?_ ?_
  · intro i hi j hj hij
    exact Fin.ext (congrArg (fun t : Fin S.card => t.val) ((S.orderEmbOfFin rfl).injective hij))
  · intro j hj
    obtain ⟨i,hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨j,hj⟩
    exact ⟨Fin.castLE hs i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩,congrArg Subtype.val hi⟩
  · intro i hi
    rw [choose,dif_pos (Finset.mem_filter.mp hi).2]

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Compress

end
end

-- Digital Pulse Edge TM Book Reindex
section

/-! Exact equality of the coherent sums over all modes and over the sorted finite array. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Compress
open scoped ComplexConjugate InnerProductSpace Classical
open Model RoutingRecord NandCompiler
variable {m p n N : ℕ} {E : Type} {S : Finset (Word p)}

variable {F : Type} [Fintype F] {d : E} {e : F} {u : E → F → ℂ} {x : Word p → E}

def weight {ι : Type} [Fintype ι] (u : E → F → ℂ) (x : ι → E) (y : ι → F) :=
  ∏ i, u (x i) (y i)

theorem supported (hd : ∀ b, u d b ≠ 0 → b = e) (hx : ∀ j, j ∉ S → x j = d)
    {y : Word p → F} (h : weight u x y ≠ 0) :
    ∀ j, j ∉ S → y j = e := by
  intro j hj
  have hh := (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ _)
  rw [hx j hj] at hh
  exact hd _ hh

theorem padded (hd : ∀ b, u d b ≠ 0 → b = e)
    {y : Fin m → F} (h : weight u (choose m S d x) y ≠ 0) :
    ∀ j : Fin m, S.card ≤ j.val → y j = e := by
  intro j hj
  have hh := (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ _)
  rw [choose,dif_neg (not_lt.mpr hj)] at hh
  exact hd _ hh

theorem weight_choose (hs : S.card ≤ m) (hde : u d e = 1)
    (hx : ∀ j, j ∉ S → x j = d) (y : Word p → F) (hy : ∀ j, j ∉ S → y j = e) :
    weight u (choose m S d x) (choose m S e y) = weight u x y := by
  have he := product hs (d,e) (fun j => (x j,y j)) (fun v => u v.1 v.2) hde
    (fun j hj => by rw [hx j hj,hy j hj];exact hde)
  refine Eq.trans ?_ he
  apply Finset.prod_congr rfl
  intro i _
  unfold choose
  split <;> rfl

theorem reindex (hs : S.card ≤ m) (hd : ∀ b, u d b ≠ 0 → b = e) (hde : u d e = 1)
    (hx : ∀ j, j ∉ S → x j = d)
    (V : (Word p → F) → Space N) (W : (Fin m → F) → Space N)
    (hw : ∀ y, weight u x y ≠ 0 → V y = W (choose m S e y)) :
    (∑ y, weight u x y • V y) = ∑ z, weight u (choose m S d x) z • W z := by
  have h₁ (y : Word p → F) (h : weight u x y • V y ≠ 0) : weight u x y ≠ 0 :=
    fun he => h (by rw [he,zero_smul])
  refine Finset.sum_bij_ne_zero (fun y _ _ => choose m S e y)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro y _ hy z _ hz he
    rw [← scatter_choose hs e y (supported hd hx (h₁ y hy)),he,
      scatter_choose hs e z (supported hd hx (h₁ z hz))]
  · intro z _ hz
    let y := scatter hs e z
    have hh : weight u (choose m S d x) z ≠ 0 := fun h => hz (by rw [h,zero_smul])
    have ht : choose m S e y = z := choose_scatter hs _ _ (padded hd hh)
    have hp := weight_choose hs hde hx y (fun i hi => by unfold y scatter; rw [dif_neg hi])
    rw [ht] at hp
    have hv := hw y (hp ▸ hh)
    rw [ht] at hv
    exact ⟨y,Finset.mem_univ _,by rw [hv,← hp];exact hz,ht⟩
  · intro y _ hy
    rw [hw y (h₁ y hy),weight_choose hs hde hx y (supported hd hx (h₁ y hy))]

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Compress

end
end

-- Digital Pulse Edge TM Book Payload
section

/-! A widening of every sparse payload that preserves the exact support on every nonzero basis coefficient. -/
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

theorem word_bit (x : Bits b) (j : Fin b) :
    (bitsWord x).val.testBit j.val = x j := by
  let i := Fin.cast (SortedJoin.width_word b).symm j
  have h := PulseSparse.bitsWord_code x i
  rw [SortedJoin.code_word] at h
  exact h

theorem word_zero (b : ℕ) : bitsWord (zeros b) = 0 := by
  apply Encoding.inj
  funext i
  change code (bitsWord (zeros b)) i = code (0 : Word b) i
  rw [SortedJoin.code_word,SortedJoin.code_word]
  have h := word_bit (zeros b) ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word _)⟩
  exact h.trans (by simp [zeros])

theorem word_injective : Function.Injective (bitsWord (n:=b)) := by
  intro x y he
  exact funext fun j => (word_bit x j).symm.trans (by rw [he,word_bit])

theorem word_set (x : Fin m → Bits b) :
    (fun i : Fin (m*b) => words (fun j => bitsWord (x j)) i.val) = ClockLift.bundle x := by
  funext i
  obtain ⟨⟨j,t⟩,rfl⟩ := (Hot.rows m b).surjective i
  have ht : (Hot.rows m b ⟨j,t⟩).val = b*j.val + t.val := Nat.add_comm _ _
  rw [ht,GroupFlat.value _ j t.isLt,word_bit]
  exact (congrFun (congrFun (Equiv.apply_symm_apply (GridTensorCore.read (Hot.rows m b)) x) j) t).symm

def placedWeight (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) :
    Point c → Bits (occupiedWidth c a) → ℂ := fun u y => encoded c a P C u y

theorem zero_weight (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (y : Bits (occupiedWidth c a)) :
    placedWeight c a P C 0 y = if y = zeros _ then 1 else 0 := by
  unfold placedWeight
  rw [encoded_blank,← ExactThree.ket_inner]
  exact Dispatch.ket_product _ _

theorem support_weight (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    {u : Point c} {y : Bits (occupiedWidth c a)} (hy : placedWeight c a P C u y ≠ 0) :
    bitsWord y = 0 ↔ u = 0 := by
  constructor
  · intro he
    have hy' : y = zeros _ := word_injective (he.trans (word_zero _).symm)
    subst y
    by_contra hn
    apply hy
    have hh := encoded_inner c a P C 0 u
    rw [encoded_blank,if_neg (Ne.symm hn)] at hh
    exact (ExactThree.ket_inner _ _).symm.trans hh
  rintro rfl
  rw [zero_weight] at hy
  by_cases he : y = zeros _
  · rw [he,word_zero]
  exact False.elim (hy (if_neg he))

theorem retained (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : Modes p (4*(2*c))) (y : Word p → Bits (occupiedWidth c a))
    (h : weight (placedWeight c a P C) x y ≠ 0) :
    support (fun j => bitsWord (y j)) = support x := by
  ext j
  rw [mem_support,mem_support,Ne,Ne,support_weight c a P C
    ((Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ _))]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Widen
section

/-! The widened physical table has exactly the same requests, row order, keys, blocking bit and visible payloads. -/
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

def wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z) : State p b m k :=
  ⟨(fun j => bitsWord (y j)),x.data,by rw [hy];exact x.bound⟩

theorem blocked_wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z) :
    blocked (sheet (wide x y hy)) = blocked (sheet x) := by
  simp only [blocked,PulseSparse.domain,sheet,wide,hy]
  rfl

theorem visible_wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z) :
    visible (sheet (wide x y hy)) = visible (sheet x) := by
  rw [PulseSparse.visible,PulseSparse.visible,blocked_wide]
  simp only [PulseSparse.domain,sheet,wide,hy]
  rfl

theorem opened_wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z) (j : Fin m) :
    (opened (sheet (wide x y hy))).2.1 j =
      (labels x j,bitsWord (Compress.choose m (visible (sheet x)) (zeros b) y j)) := by
  change PulseSparse.rows m (fun j => bitsWord (y j)) (visible (sheet (wide x y hy))) j =
    ((PulseSparse.rows m x.z (visible (sheet x)) j).1,_)
  rw [visible_wide]
  unfold PulseSparse.rows Compress.choose
  split
  · rfl
  simp only [PulseSparse.blank,word_zero]

theorem labels_wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z) :
    PulseSparse.keys (opened (sheet (wide x y hy))).2.1 = labels x := by
  funext j
  rw [PulseSparse.keys,opened_wide]

theorem slots_wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z) :
    PulseRoute.slots (sheet (wide x y hy)) = PulseRoute.slots (sheet x) := by
  have hg := labels_wide x y hy
  have hq : (sheet (wide x y hy)).q = (sheet x).q := rfl
  funext j
  have hj : ((opened (sheet (wide x y hy))).2.1 j).1 = ((opened (sheet x)).2.1 j).1 :=
    congrFun hg j
  simp only [PulseRoute.slots,PulseSparse.selected,PulseSparse.hits,hq,hg,hj,blocked_wide]
  rfl

def image (x : State p (4*(2*c)) m k) (u : Bits (Feed.ports k p)) (t : Bits (m*b))
    (s : Bits (m*(p+2))) : Bits (Feed.room m k p b) :=
  let e := sheet x
  let f := words (labels x)
  let a := glue (m*(p+1)) f (glue (m*b) (spread t) (fun _ => blocked e))
  GroupFlat.state (Feed.ports k p) (half m p b) (Feed.work m k p b) (spread u) (fun _ => false)
    (glue (size m p b) a (spread s))

theorem scene_wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z)
    (u : Bits (Feed.ports k p)) (t : Bits (m*b)) (s : Bits (m*(p+2))) :
    scene (wide x y hy) u t s = image x u t s := by
  simp only [scene,image,labels_wide,blocked_wide]

theorem open_wide (x : State p (4*(2*c)) m k) (y : Word p → Bits b)
    (hy : support (fun j => bitsWord (y j)) = support x.z) :
    run (Feed.circuit m k p b) (Feed.start (wide x y hy)) =
      ket (image x (Connect.first x)
        (ClockLift.bundle (Compress.choose m (visible (sheet x)) (zeros b) y)) (Connect.slots (sheet x))) := by
  have hu : Connect.slots (sheet (wide x y hy)) = Connect.slots (sheet x) := by
    unfold Connect.slots Select.tag
    rw [slots_wide]
  have ht : samples (sheet (wide x y hy)) =
      ClockLift.bundle (Compress.choose m (visible (sheet x)) (zeros b) y) := by
    unfold samples
    simp only [opened_wide]
    exact word_set _
  rw [Feed.action,scene_eq,hu,ht]
  exact congrArg ket (scene_wide x y hy _ _ _)

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Encode
section

/-! Exact coherent sparse opening and initialization from the encoded vacuum. -/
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

def rowState (x : State p (4*(2*c)) m k) (y : Word p → Bits b) : Space (Feed.room m k p b) :=
  if h : support (fun j => bitsWord (y j)) = support x.z then Feed.start (wide x y h) else 0

def openState (x : State p (4*(2*c)) m k) (y : Fin m → Bits b) : Space (Feed.room m k p b) :=
  ket (image x (Connect.first x) (ClockLift.bundle y) (Connect.slots (sheet x)))

def storedTable (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) : Space (Feed.room m k p (occupiedWidth c a)) :=
  ∑ y, weight (placedWeight c a P C) x.z y • rowState x y

def exposedTable (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) : Space (Feed.room m k p (occupiedWidth c a)) :=
  ∑ y, weight (placedWeight c a P C) (values x) y • openState x y

theorem blank_row (c a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (b : Bits (occupiedWidth c a)) (h : placedWeight c a P C 0 b ≠ 0) : b = zeros _ := by
  by_contra ht
  exact h ((zero_weight c a P C b).trans (if_neg ht))

theorem choose_row (x : State p (4*(2*c)) m k) :
    values x = Compress.choose m (visible (sheet x)) 0 x.z := by
  funext i
  change (PulseSparse.rows m x.z (visible (sheet x)) i).2 = _
  unfold PulseSparse.rows Compress.choose
  split <;> rfl

theorem table_open (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) :
    run (Feed.circuit m k p (occupiedWidth c a)) (storedTable a P C x) = exposedTable a P C x := by
  rw [storedTable,map_sum,exposedTable,choose_row]
  simp only [map_smul]
  refine Compress.reindex (PulseSparse.visible_ok (sheet x)).2 (blank_row c a P C)
    ((zero_weight c a P C _).trans (if_pos rfl)) ?_
    (fun y => run (Feed.circuit m k p (occupiedWidth c a)) (rowState x y)) (openState x) ?_
  · intro j hj
    by_contra h
    exact hj ((PulseSparse.visible_ok (sheet x)).1 ((mem_support _ _).mpr h))
  intro y hy
  have hs := retained c a P C x.z y hy
  rw [rowState,dif_pos hs]
  exact open_wide x y hs

theorem vacuum_state (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) (he : x.z = 0) :
    storedTable a P C x = rowState x (fun _ => zeros (occupiedWidth c a)) := by
  rw [storedTable,he,Finset.sum_eq_single (fun _ => zeros _)]
  · simp [weight,zero_weight]
  · intro y _ hy
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    have hh : weight (placedWeight c a P C) (0 : Modes p (4*(2*c))) y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) ((zero_weight c a P C _).trans (if_neg hj))
    rw [hh,zero_smul]
  simp

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Surface
section

/-! Addressable blocks and immutable controls of a widened open table. -/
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
theorem writes_first (α : State p (4*(2*c)) m k) (y : Bits (m*b)) (z : Bits (m*(p+2))) :
    Writes 0 (fun x => image α x y z) := by
  unfold image GroupFlat.state
  refine Holds.writes ?_ _
  refine Holds.append ?_ (n:=Feed.ports k p + half m p b + 1) (by omega) _
  exact (located _).append (by omega) _

theorem writes_samples (α : State p (4*(2*c)) m k) (x : Bits (Feed.ports k p)) (z : Bits (m*(p+2))) :
    Writes (samplesAt m k p b) (fun y => image (b:=b) α x y z) := by
  unfold image GroupFlat.state samplesAt
  have h := ((located (m*b)).append (n:=m*b) (by omega) (fun _ => blocked (sheet α)))
  have h' := h.prepend (m*(p+1)) (words (labels α))
  rw [Nat.add_zero] at h'
  have he := (h'.append (n:=size m p b) (by unfold size; omega) (spread z)).cut
    (n:=half m p b) (by unfold half size; omega)
  exact (he.prepend (tableAt m k p b) (GroupFlat.front (Feed.ports k p) (half m p b)
    (spread x) (fun _ => false))).writes _

theorem writes_slots (α : State p (4*(2*c)) m k) (x : Bits (Feed.ports k p)) (y : Bits (m*b)) :
    Writes (slotsAt m k p b) (fun z => image α x y z) := by
  let f := words (labels α)
  let t := glue (m*(p+1)) f (glue (m*b) (spread y) (fun _ => blocked (sheet α)))
  have h := (located (m*(p+2))).prepend (size m p b) t
  rw [Nat.add_zero] at h
  exact ((h.cut (n:=half m p b) le_rfl).prepend (tableAt m k p b)
    (GroupFlat.front (Feed.ports k p) (half m p b) (spread x) (fun _ => false))).writes _

def surface (b : ℕ) (x : State p (4*(2*c)) m k) : Bits (Feed.room m k p b) :=
  image x (zeros _) (zeros _) (zeros _)

theorem surface_iff (b : ℕ) (x y : State p (4*(2*c)) m k) :
    surface b x = surface b y ↔ tags x y := by
  constructor
  · intro he
    have hr (i : ℕ) (hi : i < size m p b) :
        glue (m*(p+1)) (words (labels x)) (glue (m*b) (spread (zeros (m*b))) (fun _ => blocked (sheet x))) i =
        glue (m*(p+1)) (words (labels y)) (glue (m*b) (spread (zeros (m*b))) (fun _ => blocked (sheet y))) i := by
      have ht : i < Feed.half m p b := by unfold Feed.half; omega
      let j : Fin (Feed.half m p b + 1) := ⟨i,by omega⟩
      have h := congrFun he (flatOut (Feed.ports k p + Feed.half m p b)
        (Feed.half m p b) (Feed.work m k p b) j)
      unfold surface image at h
      rw [GroupFlat.at_end,GroupFlat.at_end] at h
      simp only [j,GroupFlat.get,if_pos ht,glue,if_pos hi] at h
      exact h
    constructor
    · apply decode_words
      intro i hi
      simpa only [glue,if_pos hi] using hr i (by unfold size;omega)
    have hb := hr (m*(p+1)+m*b) (by unfold size; omega)
    simpa only [glue,if_neg (show ¬m*(p+1)+m*b<m*(p+1) by omega),
      Nat.add_sub_cancel_left,lt_self_iff_false,if_false] using hb
  rintro ⟨hl,hb⟩
  simp only [surface,image,hl,hb]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Rail
section

/-! Physical extraction of both command arrays and the entire widened sample bank, before its coherent action. -/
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

open Clock (start top)
abbrev rail (s n m k p c d h b : ℕ) := m*b + Clock.width s n m k p c d h
abbrev area (s n m k p c d h b : ℕ) := Feed.room m k p b + rail s n m k p c d h b

def shiftKeys (s n m k p c d h b : ℕ) :
    Equiv.Perm (Fin (area s n m k p c d h b)) :=
  moveAt (room m k p b).2.2
    ((Nat.add_assoc (m*b) _ _).trans_le
      (Nat.add_le_add_left ((Nat.add_assoc (top s n m c) (addressAt k p) _).trans_le
        (Nat.add_le_add_left (load_room k m p d h).2 _)) _))

def shiftData (s n m k p c d h b : ℕ) :
    Equiv.Perm (Fin (area s n m k p c d h b)) :=
  moveAt (room m k p b).2.1
    ((Nat.zero_add (m*b)).trans_le (Nat.le_add_right _ (Clock.width s n m k p c d h)))

def shiftWord (s n m k p c d h b : ℕ) :
    Equiv.Perm (Fin (area s n m k p c d h b)) :=
  moveAt ((Nat.zero_add _).trans_le (room m k p b).1)
    ((Nat.add_assoc (m*b) _ _).trans_le
      (Nat.add_le_add_left (Nat.add_le_add_left (load_room k m p d h).1 (top s n m c)) _))

def parcel (s n m k p c d h b : ℕ) : UnitaryOn (area s n m k p c d h b) :=
  ((transport (shiftKeys s n m k p c d h b)).trans
    (transport (shiftData s n m k p c d h b))).trans (transport (shiftWord s n m k p c d h b))

def initialRight (m k p d h b : ℕ) (v : Bits s) (z : Bits (n*span c)) :=
  join (zeros (m*b)) (blank m k p d h v z)

theorem parcel_ket (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (δ : State p (4*(2*c)) m k) (x : Bits (Feed.ports k p)) (t : Bits (m*b))
    (y : Bits (m*(p+2))) :
    parcel s n m k p c d h b (ket (join (surface b δ)
        (join t (plate d h v z x (zeros _) y)))) =
      ket (join (image δ x t y) (initialRight m k p d h b v z)) := by
  have ha := exchange_word (writes_slots (b:=b) δ (zeros _) (zeros _))
    ((addressing d h v z x (zeros _)).prepend t) (room _ _ _ _).2.2
    ((Nat.add_assoc (m*b) _ _).trans_le (Nat.add_le_add_left
      ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left (load_room _ _ _ _ _).2 _)) _)) (zeros _) y
  have hb := exchange_word (writes_samples (b:=b) δ (zeros _) y)
    ((Writes.refl (m*b)).append (by omega) (plate d h v z x (zeros (m*digits c)) (zeros _)))
    (room _ _ _ _).2.1 ((Nat.zero_add _).trans_le (Nat.le_add_right _ _)) (zeros _) t
  have hc := exchange_word (writes_first δ t y)
    ((lettering (m:=m) d h v z (zeros _) (zeros _)).prepend (zeros (m*b)))
    ((Nat.zero_add _).trans_le (room _ _ _ _).1)
    ((Nat.add_assoc (m*b) _ _).trans_le (Nat.add_le_add_left (Nat.add_le_add_left (load_room _ _ _ _ _).1 _) _))
    (zeros _) x
  exact (congrArg (fun a => transport (shiftWord s n m k p c d h b)
    (transport (shiftData s n m k p c d h b) a)) ha).trans
    ((congrArg (transport (shiftWord s n m k p c d h b)) hb).trans hc)

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Rail State
section

/-! Opening the complete sparse table yields the tensor product of independently encoded widened rows. -/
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

theorem expand_rows (U : Fin m → Space b) :
    GridTensorCore.state (Hot.rows m b) U =
      ∑ y : Fin m → Bits b, (∏ j, U j (y j)) • ket (ClockLift.bundle y) := by
  let e := GridTensorCore.read (Hot.rows m b)
  refine (NandCompiler.expand _).symm.trans ?_
  refine Fintype.sum_equiv e _ _ ?_
  intro z
  rw [GridTensorCore.state_at,ClockLift.bundle,show (GridTensorCore.read (Hot.rows m b)).symm (e z) = z from
    e.symm_apply_apply z]

def rowBank (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) :=
  GridTensorCore.state (Hot.rows m (occupiedWidth c a)) (fun j => encoded c a P C (values x j))

theorem rowBank_expand (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) :
    rowBank a P C x =
      ∑ y, weight (placedWeight c a P C) (values x) y • ket (ClockLift.bundle y) :=
  expand_rows _

def prepare (s n m k p c d h b : ℕ) : Circuit (area s n m k p c d h b) :=
  place (flat _ (rail s n m k p c d h b)) (Feed.circuit m k p b)

def tape (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) :=
  slot (flat (Feed.room m k p (occupiedWidth c a)) _) (initialRight m k p d h (occupiedWidth c a) v z)
    (storedTable a P C x)

def rack (d h b : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k)
    (X : Space (m*b)) :=
  SmallCycleControl.tagged (surface b x)
    (slot (flat (m*b) _) (plate d h v z (Connect.first x) (zeros (m*digits c)) (Connect.slots (sheet x))) X)

theorem opened_bank (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) :
    let w := occupiedWidth c a
    run (prepare s n m k p c d h w) (tape d h v z a P C x) =
      parcel s n m k p c d h w (rack d h w v z x (rowBank a P C x)) := by
  intro w
  rw [prepare,tape,slot_run,table_open,exposedTable,rowBank_expand,rack]
  unfold SmallCycleControl.tagged
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro y _
  refine congrArg (_ • ·) ?_
  rw [openState,slot_ket,slot_ket,slot_ket,GridFlagAux.pack_turn]
  exact (parcel_ket d h v z x (Connect.first x) (ClockLift.bundle y) (Connect.slots (sheet x))).symm

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Grid Merge
section

/-! Transposing the scratch columns out of the physical bank leaves exactly the grid payload supplied to the engine. -/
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

def physical (κ : ℕ) : Word (4*κ) ≃ Bits (grid κ) :=
  (digitEquiv κ).trans (Equiv.arrowCongr (shape κ) (Equiv.refl Bool))

theorem packed (D : SlotMap m c) (t : Fin (m*grid (2*c))) :
    ClockLift.bundle (fun j => physical (2*c) (D j)) t =
      ClockLift.bundle (ClockLift.arrays (payload D)) (Fin.cast (congrArg (m*·) (grid_width _)) t) := by
  obtain ⟨⟨j,i⟩,rfl⟩ := (Hot.rows m (grid (2*c))).surjective t
  have hi : Fin.cast (congrArg (m*·) (grid_width (2*c))) (Hot.rows m (grid (2*c)) ⟨j,i⟩) =
      Hot.rows m (digits c) ⟨j,Fin.cast (grid_width _) i⟩ := by
    apply Fin.ext
    change i.val + grid (2*c)*j.val = i.val + digits c*j.val
    exact congrArg (fun t => i.val+t*j.val) (grid_width _)
  rw [hi]
  have hr {w : ℕ} (x : Fin m → Bits w) (j : Fin m) (i : Fin w) :
      ClockLift.bundle x (Hot.rows m w ⟨j,i⟩) = x j i :=
    congrFun (congrFun (Equiv.apply_symm_apply (GridTensorCore.read (Hot.rows m w)) x) j) i
  rw [hr,hr]
  exact grid_axis _ _

def adjustWidth (m c a : ℕ) :=
  finCongr (congrArg (fun d => m*d + m*extra a) (grid_width (2*c)))

theorem adjusted (D : SlotMap m c) (a : ℕ) :
    transport (adjustWidth m c a)
        (ket (join (ClockLift.bundle (fun j => physical (2*c) (D j))) (zeros (m*extra a)))) =
      ket (join (ClockLift.bundle (ClockLift.arrays (payload D))) (zeros (m*extra a))) := by
  rw [transport_ket]
  apply congrArg ket
  apply bits_ext
  · intro i
    let j := Fin.cast (congrArg (m*·) (grid_width (2*c))).symm i
    have h : (adjustWidth m c a).symm (NandCompiler.left _ _ i) = NandCompiler.left _ _ j :=
      Fin.ext rfl
    rw [Function.comp_apply,h,join_left,join_left,packed]
    rfl
  intro i
  have h : (adjustWidth m c a).symm (NandCompiler.right _ _ i) =
      NandCompiler.right (m*grid (2*c)) _ i := by
    apply Fin.ext
    change m*digits c + i.val = m*grid (2*c) + i.val
    rw [grid_width]
  rw [Function.comp_apply,h,join_right,join_right]

theorem plane_coefficient (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (u v : Point c) :
    transport (shape (2*c)) (PulseSparseBridge.column P r u) (physical (2*c) v) = amp P r u v := by
  rw [PulseRoutePlace.transport_apply]
  change PulseSparseBridge.column P r u (digitBits v ∘ (shape (2*c)).symm ∘ shape (2*c)) = _
  simp [amp]

def unpack (m c a : ℕ) :=
  (transport (ClockLift.Stripe.merge m (grid (2*c)) (extra a))).trans (transport (adjustWidth m c a))

theorem unpack_rows (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (x : State p (4*(2*c)) m k) :
    unpack m c a
        (GridTensorCore.state (Hot.rows m (occupiedWidth c a))
          (fun j => load c a (PulseSparseBridge.column P r (values x j)))) =
      ∑ D, amplitudes (array P r x) D •
        ket (join (ClockLift.bundle (ClockLift.arrays (payload D))) (zeros (m*extra a))) := by
  let v := fun j => transport (shape (2*c)) (PulseSparseBridge.column P r (values x j))
  rw [unpack,LinearIsometryEquiv.trans_apply]
  refine (congrArg (transport (adjustWidth m c a)) (merged v (extra a))).trans ?_
  rw [expand_rows,map_sum,map_sum]
  symm
  let e := Equiv.arrowCongr (Equiv.refl (Fin m)) (physical (2*c))
  refine Fintype.sum_equiv e _ _ ?_
  intro D
  rw [map_smul,map_smul,NandCompiler.clean_ket]
  change amplitudes (array P r x) D • _ = (∏ j, v j (physical (2*c) (D j))) •
    transport (adjustWidth m c a)
      (ket (join (ClockLift.bundle (fun j => physical (2*c) (D j))) (zeros (m*extra a))))
  rw [adjusted]
  simp only [v,plane_coefficient]
  rfl

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Switch Data
section

/-! Moving the transformed samples into the row processor and retaining zero workspace. -/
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

abbrev stripe (m c a : ℕ) := m*digits c + m*extra a

def wires (m c a : ℕ) : Fin (m*occupiedWidth c a) ≃ Fin (stripe m c a) :=
  (ClockLift.Stripe.merge m (grid (2*c)) (extra a)).trans (adjustWidth m c a)

theorem unpack_eq (m c a : ℕ) (X : Space (m*occupiedWidth c a)) :
    transport (wires m c a) X = unpack m c a X := by
  apply PiLp.ext
  intro i
  rfl

def newOrder (m c a N : ℕ) :=
  RowMove.combine (wires m c a).symm (Equiv.refl (Fin N))

theorem order_slot (m c a : ℕ) (X : Space (m*occupiedWidth c a)) (t : Bits N) :
    transport (newOrder m c a N).symm (slot (flat (m*occupiedWidth c a) N) t X) =
      slot (flat (stripe m c a) N) t (unpack m c a X) := by
  rw [← unpack_eq,← NandCompiler.expand X]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [slot_ket,transport_ket,transport_ket,slot_ket]
  apply congrArg (_ • ·)
  change ket (join i t ∘ RowMove.combine (wires m c a).symm (Equiv.refl (Fin N))) = ket _
  rw [RowMove.join_order]
  rfl

def moveGrid (s n m k p c d h a : ℕ) :
    Equiv.Perm (Fin (stripe m c a + Clock.width s n m k p c d h)) :=
  moveAt ((Nat.zero_add _).trans_le (Nat.le_add_right (m*digits c) (m*extra a)))
    ((top_room s n m c).trans (Nat.le_add_right _ _))

theorem shift_grid (a d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (x : Bits (Feed.ports k p)) (y : Bits (m*(p+2))) (t : Bits (m*digits c)) :
    transport (moveGrid s n m k p c d h a)
      (ket (join (join t (zeros (m*extra a))) (plate d h v z x (zeros _) y))) =
      ket (join (zeros (stripe m c a)) (plate d h v z x t y)) := by
  have hu := exchange_word ((Writes.refl (m*digits c)).append (by omega) (zeros (m*extra a)))
    (programmed d h v z x y) ((Nat.zero_add _).trans_le (Nat.le_add_right _ _))
    ((top_room _ _ _ _).trans (Nat.le_add_right _ _)) t (zeros _)
  refine hu.trans ?_
  have he : join (zeros (m*digits c)) (zeros (m*extra a)) = zeros (stripe m c a) :=
    GridFlagAux.pack_zero (flat (m*digits c) (m*extra a))
  rw [id_eq,he]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Unloaded
section

/-! Moving all samples into the live bank on an arbitrary coherent input. -/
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

def order (s n m k p c d h a : ℕ) :=
  (transport (newOrder m c a (Clock.width s n m k p c d h)).symm).trans
    (transport (moveGrid s n m k p c d h a))

def seated (d h a : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k)
    (X : Space (m*occupiedWidth c a)) :=
  slot (flat (m*occupiedWidth c a) _)
    (plate d h v z (Connect.first x) (zeros (m*digits c)) (Connect.slots (sheet x))) X

theorem seated_ket (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k)
    (D : SlotMap m c) :
    restore s n m k p c d h (sorted d h v z x D) =
      ket (plate d h v z (Connect.first x) (ClockLift.bundle (ClockLift.arrays (payload D)))
        (Connect.slots (sheet x))) := by
  refine (Unpack.positioned d h _ _ _).trans ?_
  rw [clock_ket,OriginalAlphabet.Select.attach_ket,slot_ket,keys,← load_state d h x]
  rfl

theorem unloaded (hc : 0 < c) (d h a : ℕ) (v : Bits s) (z : Bits (n*span c))
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) :
    order s n m k p c d h a
      (seated d h a v z x (Bank.many m (corrected c a P r C) (rowBank a P C x))) =
      SmallCycleControl.tagged (zeros (stripe m c a))
        (restore s n m k p c d h (superpose d h v z x (array P r x))) := by
  rw [order,LinearIsometryEquiv.trans_apply,seated,order_slot,rowBank,Bank.many_apply]
  simp only [corrects hc]
  rw [unpack_rows]
  unfold SmallCycleControl.tagged superpose
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro D _
  rw [seated_ket,slot_ket,slot_ket,GridFlagAux.pack_turn]
  exact congrArg (_ • ·) (shift_grid a d h v z (Connect.first x) (Connect.slots (sheet x))
    (ClockLift.bundle (ClockLift.arrays (payload D))))

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Box
section

/-! A printed conjugation by the grid permutation and its exact matrix element. -/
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

def box (s n m k p c d h a : ℕ) (U : Circuit (Clock.width s n m k p c d h)) :
    Circuit (rail s n m k p c d h (occupiedWidth c a)) :=
  relabel (newOrder m c a (Clock.width s n m k p c d h))
    (relabel (moveGrid s n m k p c d h a).symm
      (beside (stripe m c a) (stage s n m k p c d h U)))

theorem inner_relabel (e : Fin j ≃ Fin n) (U : Circuit j) (X Y : Space n) :
    ⟪X,run (relabel e U) Y⟫_ℂ =
      ⟪transport e.symm X,run U (transport e.symm Y)⟫_ℂ := by
  have eq (Z : Space n) : transport e (transport e.symm Z) = Z := by
    apply PiLp.ext
    intro t
    rw [PulseRoutePlace.transport_apply,PulseRoutePlace.transport_apply]
    apply congrArg Z.ofLp
    funext i
    exact congrArg t (e.apply_symm_apply i)
  rw [← (transport e).inner_map_map,← run_relabel,eq,eq]

theorem in_box (hc : 0 < c) (d h a : ℕ) (v w : Bits s) (z : Bits (n*span c))
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a))
    (x y : State p (4*(2*c)) m k) (U : Circuit (Clock.width s n m k p c d h)) :
    let G := Bank.many m (corrected c a P r C)
    let L := fun v x => seated d h a v z x (G (rowBank a P C x))
    let R := fun v x => superpose d h v z x (array P r x)
    ⟪L v x,run (box s n m k p c d h a U) (L w y)⟫_ℂ =
      ⟪R v x,run U (R w y)⟫_ℂ := by
  intro G L R
  have hl (v : Bits s) (x : State p (4*(2*c)) m k) :
      order s n m k p c d h a (L v x) = SmallCycleControl.tagged (zeros (stripe m c a))
        (restore s n m k p c d h (R v x)) := unloaded hc d h a v z P r C x
  have hu (Z : Space (Clock.width s n m k p c d h)) :
      run (stage s n m k p c d h U) (restore s n m k p c d h Z) =
        restore s n m k p c d h (run U Z) := run_relabel _ _ _
  rw [box,inner_relabel,inner_relabel]
  change ⟪order s n m k p c d h a (L v x),
    run (beside (stripe m c a) (stage s n m k p c d h U)) (order s n m k p c d h a (L w y))⟫_ℂ = _
  rw [hl,hl]
  unfold SmallCycleControl.tagged beside
  rw [slot_run,hu,LinearIsometry.inner_map_map,LinearIsometryEquiv.inner_map_map]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Outreach
section

/-! The external query register remains untouched while the row processor runs. -/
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

def outreach (s n m k p c d h b : ℕ) (V : Circuit (rail s n m k p c d h b)) :
    Circuit (area s n m k p c d h b) :=
  relabel (shiftWord s n m k p c d h b)
    (relabel (shiftData s n m k p c d h b)
      (relabel (shiftKeys s n m k p c d h b) (beside (Feed.room m k p b) V)))

theorem outreach_apply (V : Circuit (rail s n m k p c d h b))
    (X : Space (area s n m k p c d h b)) :
    run (outreach s n m k p c d h b V) (parcel s n m k p c d h b X) =
      parcel s n m k p c d h b (run (beside (Feed.room m k p b) V) X) := by
  unfold outreach parcel
  simp only [LinearIsometryEquiv.trans_apply,run_relabel]

def double (s n m k p c d h b : ℕ) (V : UnitaryOn (m*b)) :
    UnitaryOn (area s n m k p c d h b) :=
  Model.extend (GridFlagAux.turn (flat (Feed.room m k p b) (rail s n m k p c d h b)))
    (Model.extend (flat (m*b) (Clock.width s n m k p c d h)) V)

theorem double_run (V : Circuit (m*b)) :
    run (beside (Feed.room m k p b) (place (flat (m*b) (Clock.width s n m k p c d h)) V)) =
      double s n m k p c d h b (run V) := by rw [beside,run_place,run_place]; rfl

theorem extend_slot (e : Layout n k a) (t : Bits a) (V : UnitaryOn k) (x : Space k) :
    Model.extend e V (slot e t x) = slot e t (V x) := by
  apply (Model.split e).injective
  apply PiLp.ext
  intro j
  rw [extend_block,ShuffleLift.slot_block,ShuffleLift.slot_block]
  split <;> simp

theorem double_rack (d h b : ℕ) (v : Bits s) (z : Bits (n*span c))
    (x : State p (4*(2*c)) m k) (X : Space (m*b)) (V : UnitaryOn (m*b)) :
    double s n m k p c d h b V (rack d h b v z x X) = rack d h b v z x (V X) := by
  rw [double,rack,SmallCycleControl.tagged,extend_slot,extend_slot]
  rfl

def beginAt (s n m k p c d h b : ℕ) (V : UnitaryOn (m*b)) :
    UnitaryOn (area s n m k p c d h b) :=
  let T := parcel s n m k p c d h b
  (((run (prepare s n m k p c d h b)).trans T.symm).trans
    (double s n m k p c d h b V)).trans T

def readout (s n m k p c d h b : ℕ) (V : Circuit (m*b)) :
    Circuit (area s n m k p c d h b) :=
  prepare s n m k p c d h b ++ outreach s n m k p c d h b
    (place (flat (m*b) (Clock.width s n m k p c d h)) V)

theorem readout_run (V : Circuit (m*b)) :
    run (readout s n m k p c d h b V) = beginAt s n m k p c d h b (run V) := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [readout,run_append]
  unfold beginAt
  simp only [LinearIsometryEquiv.trans_apply]
  rw [← double_run,← outreach_apply,LinearIsometryEquiv.apply_symm_apply]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Readout
section

/-! Preparation, indexed routing, the controlled row list and their physical inverses. -/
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

def dispatch (s n m k p c d h a : ℕ) (U : Circuit (Clock.width s n m k p c d h)) :=
  outreach s n m k p c d h (occupiedWidth c a) (box s n m k p c d h a U)

def pulse (s n m k p c d h a : ℕ) (r : Bool) (C : Circuit (2*c+a))
    (U : Circuit (Clock.width s n m k p c d h)) :
    Circuit (area s n m k p c d h (occupiedWidth c a)) :=
  let V := readout s n m k p c d h (occupiedWidth c a) (allGates m c a r C)
  V ++ dispatch s n m k p c d h a U ++ dagger V

def projection (s n m k p c d h a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (C : Circuit (2*c+a)) (U : Circuit (Clock.width s n m k p c d h)) :
    UnitaryOn (area s n m k p c d h (occupiedWidth c a)) :=
  let V := beginAt s n m k p c d h (occupiedWidth c a) (Bank.many m (corrected c a P r C))
  (V.trans (run (dispatch s n m k p c d h a U))).trans V.symm

theorem prefix_close (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) :
    Bank.Close (run (readout s n m k p c d h (occupiedWidth c a) (allGates m c a r C)))
      (beginAt s n m k p c d h (occupiedWidth c a) (Bank.many m (corrected c a P r C)))
      (m * (10 * prepError c 1 1)) := by
  let w := occupiedWidth c a
  let T := parcel s n m k p c d h w
  have ht := ((bank_close m P r C hP hC).extend (flat _ (Clock.width s n m k p c d h))).extend
    (GridFlagAux.turn (flat (Feed.room m k p w) (rail s n m k p c d h w)))
  have hu := ((Bank.Close.same ((run (prepare s n m k p c d h w)).trans T.symm)).product
    ht).product (Bank.Close.same T)
  rw [zero_add,add_zero] at hu
  rw [readout_run]
  exact hu

theorem echo_close {G : Circuit n} {H : UnitaryOn n} {e : ℝ} (h : Bank.Close (run G) H e)
    (D : Circuit n) :
    Bank.Close (run (G ++ D ++ dagger G)) ((H.trans (run D)).trans H.symm) (2*e) := by
  have h₂ := (h.product (Bank.Close.same (run D))).product h.adjoint
  rw [add_zero] at h₂
  intro x
  rw [two_mul,run_append,run_append,run_dagger]
  exact h₂ x

theorem pulse_close (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a))
    (hP : Gaussian c P) (hC : calibrated c a C) (U : Circuit (Clock.width s n m k p c d h)) :
    Bank.Close (run (pulse s n m k p c d h a r C U)) (projection s n m k p c d h a P r C U)
      (2 * (m * (10 * prepError c 1 1))) := by
  have h₁ := prefix_close (s:=s) (n:=n) (m:=m) (k:=k) (p:=p) (d:=d) (h:=h) P r C hP hC
  exact echo_close h₁ (dispatch s n m k p c d h a U)

theorem begin_tape (d h a : ℕ) (v : Bits s) (z : Bits (n*span c))
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x : State p (4*(2*c)) m k) (V : UnitaryOn (m*occupiedWidth c a)) :
    let w := occupiedWidth c a
    beginAt s n m k p c d h w V (tape d h v z a P C x) =
      parcel s n m k p c d h w (rack d h w v z x (V (rowBank a P C x))) := by
  intro w
  unfold w beginAt
  simp only [LinearIsometryEquiv.trans_apply,opened_bank,LinearIsometryEquiv.symm_apply_apply,double_rack]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Readout Kernel
section

/-! Compression of the physical readout to the original pulse kernel. -/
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

theorem conjugate_inner (V W : UnitaryOn n) (X Y : Space n) :
    ⟪X,(V.trans W |>.trans V.symm) Y⟫_ℂ = ⟪V X,W (V Y)⟫_ℂ := by
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,← V.inner_map_map,
    V.apply_symm_apply]

theorem projection_inner (hc : 0 < c) (d h a : ℕ) (v w : Bits s) (z : Bits (n*span c))
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a))
    (x y : State p (4*(2*c)) m k) (U : Circuit (Clock.width s n m k p c d h)) :
    let E := fun v x => tape d h v z a P C x
    let R := fun v x => superpose d h v z x (array P r x)
    ⟪E v x,projection s n m k p c d h a P r C U (E w y)⟫_ℂ =
      if tags x y then ⟪R v x,run U (R w y)⟫_ℂ else 0 := by
  intro E R
  unfold E projection dispatch
  rw [conjugate_inner,begin_tape,begin_tape,outreach_apply,LinearIsometryEquiv.inner_map_map]
  unfold rack SmallCycleControl.tagged beside
  rw [slot_run,Dispatch.slot_product]
  simp only [surface_iff]
  by_cases he : tags x y
  · rw [if_pos he,if_pos he]
    exact in_box hc d h a v w z P r C x y U
  rw [if_neg he,if_neg he]

open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated)
open scoped ComplexConjugate

theorem projection_value (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (n*span c)) (u₀ : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code u₀)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet y) = false)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (C : Circuit (2*c+a)) :
    let d := padding b c N
    let E := fun v x => tape (b^2) (trail m k b q₀ c d) v z a P C x
    let U := engine s k p b q₀ c (hk.trans_le hm) i (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    let J := projection s n m k p c (b^2) (trail m k b q₀ c d) a P r C U
    ⟪E v x,J (E w y)⟫_ℂ =
      if v = w then rowKernel k h₀ (rotated h₀ W V) (lift u₀) y.z x.z t u else 0 := by
  intro d E U h₀ V W J
  unfold E J
  rw [projection_inner hc]
  exact transformed hk hb hq hc hm i h T v w z u₀ hz x y f u t hx hy he P r

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Tape Tags
section

/-! The physical tags and the live query retain the full source record. -/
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

theorem load_decodes {x y : State p (4*(2*c)) m k}
    (e : Connect.load k m p d h (Connect.first x) (Connect.slots (sheet x)) =
      Connect.load k m p d h (Connect.first y) (Connect.slots (sheet y))) :
    x.data.1 = y.data.1 := by
  apply ActiveKeys.plain_inj
  funext i
  have hi : i.val < Feed.ports k p := i.isLt
  have hl : i.val < addressAt k p := hi.trans_le (Nat.le_add_right _ _)
  have he := congrFun e ⟨i.val,hi.trans_le (load_room k m p d h).1⟩
  simp only [Connect.load,glue,if_pos hl,spread,dif_pos hi] at he
  exact he

theorem plate_decodes {x y : State p (4*(2*c)) m k} {v w : Bits s} {z : Bits (n*span c)}
    (e : plate d h v z (Connect.first x) (zeros (m*digits c)) (Connect.slots (sheet x)) =
      plate d h w z (Connect.first y) (zeros (m*digits c)) (Connect.slots (sheet y))) :
    v = w ∧ x.data.1 = y.data.1 := by
  have hl := (UniformDigitCoin.join_eq _ _ _ _).mp e
  have hk := (UniformDigitCoin.join_eq _ _ _ _).mp hl.1
  have hj := (UniformDigitCoin.join_eq _ _ _ _).mp hk.1
  have hi := (UniformDigitCoin.join_eq _ _ _ _).mp hj.1
  have hg := (UniformDigitCoin.join_eq _ _ _ _).mp hi.1
  exact ⟨((UniformDigitCoin.join_eq _ _ _ _).mp hg.1).1,load_decodes hl.2⟩

theorem tag_decodes {x y : State p (4*(2*c)) m k} (ht : tags x y) (he : x.data.1 = y.data.1)
    (hv : values x = values y) : x.z = y.z := by
  have hl : Clock.left x = Clock.left y := by
    rw [left_eq,left_eq]
    unfold Clock.retained
    rw [ht.1,ht.2]
  have hm : matrix x = matrix y := funext fun j => congrArg Connect.planes (congrFun hv j)
  have hq : (sheet x).q = (sheet y).q := congrArg PulseSlot.Variable.Flex.asks he
  exact congrArg PulseSparse.Frame.x (Clock.recover hl hm hq)

theorem row_inner (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a))
    (x y : State p (4*(2*c)) m k) :
    ⟪rowBank a P C x,rowBank a P C y⟫_ℂ = if values x = values y then 1 else 0 := by
  rw [rowBank,rowBank,Dispatch.tensor_product]
  simp only [encoded_inner]
  split
  next h => simp [h]
  next h =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Tape Inner
section

/-! Exact orthogonality of encoded states independent of the accuracy of single-axis preparation. -/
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

theorem tape_inner (d h a : ℕ) (v w : Bits s) (z : Bits (n*span c))
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (x y : State p (4*(2*c)) m k) :
    let B := occupiedWidth c a
    let A := fun v x => plate d h v z (Connect.first x) (zeros (m*digits c)) (Connect.slots (sheet x))
    ⟪tape d h v z a P C x,tape d h w z a P C y⟫_ℂ =
      if tags x y then if A v x = A w y then if values x = values y then 1 else 0 else 0 else 0 := by
  intro B A
  rw [← (run (prepare s n m k p c d h B)).inner_map_map]
  unfold B
  rw [opened_bank,opened_bank,LinearIsometryEquiv.inner_map_map]
  unfold rack SmallCycleControl.tagged
  rw [Dispatch.slot_product,Dispatch.slot_product,row_inner]
  simp only [surface_iff]
  rfl

theorem tape_unit (d h a : ℕ) (v : Bits s) (z : Bits (n*span c))
    (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (x : State p (4*(2*c)) m k) :
    ⟪tape d h v z a P C x,tape d h v z a P C x⟫_ℂ = 1 := by
  rw [tape_inner]
  simp [tags]

theorem tape_injective {v w : Bits s} {z : Bits (n*span c)}
    {P : Circuit (gridBits 1 1 (2*c))} {C : Circuit (2*c+a)} {x y : State p (4*(2*c)) m k}
    (e : ⟪tape d h v z a P C x,tape d h w z a P C y⟫_ℂ ≠ 0) :
    v = w ∧ x.data.1 = y.data.1 ∧ x.z = y.z := by
  rw [tape_inner] at e
  split at e
  next ht =>
    split at e
    next hp =>
      split at e
      next hv =>
        have hh := plate_decodes hp
        exact ⟨hh.1,hh.2,tag_decodes ht hh.2 hv⟩
      exact False.elim (e rfl)
    exact False.elim (e rfl)
  exact False.elim (e rfl)

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Tape Space
section

/-! Linear encoding and exact transfer of a matrix-element calculation to the full norm. -/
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

abbrev EntryMap (p l l₁ κ m N : ℕ) :=
  (x : Dense p l l₁ κ) → fits m x → Space N

def delta (E : EntryMap p l l₁ κ m N) : Prop :=
  ∀ i j hi hj, ⟪E i hi,E j hj⟫_ℂ = if i = j then 1 else 0

def entryAt (E : EntryMap p l l₁ κ m N) (x : Dense p l l₁ κ) :=
  if h : fits m x then E x h else 0

def write (E : EntryMap p l l₁ κ m N) (x : Vec p l l₁ κ) : Space N :=
  ∑ i, x i • entryAt E i

theorem write_inner {E : EntryMap p l l₁ κ m N} (he : delta E)
    {x y : Vec p l l₁ κ} (hx : Small m x) (hy : Small m y) :
    ⟪write E y,write E x⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [write,write,sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : y j = 0
  · simp [hj]
  rw [inner_smul_left,inner_sum,RCLike.inner_apply']
  apply congrArg ((starRingEnd ℂ) (y j) * ·)
  rw [Finset.sum_eq_single j]
  · by_cases hj' : x j = 0
    · simp [hj']
    rw [inner_smul_right,entryAt,dif_pos (hy j hj),he,if_pos rfl,mul_one]
  · intro i _ hi
    by_cases hi' : x i = 0
    · simp [hi']
    rw [inner_smul_right,entryAt,entryAt,dif_pos (hy j hj),dif_pos (hx i hi'),he,
      if_neg (Ne.symm hi),mul_zero]
  · simp

theorem write_norm {E : EntryMap p l l₁ κ m N} (he : delta E)
    {x : Vec p l l₁ κ} (hx : Small m x) : ‖write E x‖ = ‖x‖ := by
  have hh : ‖write E x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),write_inner he hx hx,norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Tape Gap
section

/-! The only additional error is the two-sided bank preparation error on the input norm. -/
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
def evaluates (k : ℕ) (E : EntryMap p l l₁ κ m N) (U : UnitaryOn N) (A : Kernel p l l₁ κ) : Prop :=
  ∀ i j hi hj, (support i.1).card+k ≤ m → ⟪E j hj,U (E i hi)⟫_ℂ = A i j

theorem coherent {E : EntryMap p l l₁ κ m N} {U : UnitaryOn N} {A : Kernel p l l₁ κ}
    (hc : evaluates k E U A) {x y : Vec p l l₁ κ}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    ⟪write E y,U (write E x)⟫_ℂ = ⟪y,act A x⟫_ℂ := by
  rw [write,write,map_sum,sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : y j = 0
  · simp [hj]
  rw [inner_smul_left,inner_sum,RCLike.inner_apply']
  apply congrArg ((starRingEnd ℂ) (y j) * ·)
  rw [act_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  have hu := (Nat.add_le_add_right (hx i hi) k).trans hr
  rw [map_smul,inner_smul_right,entryAt,entryAt,dif_pos (hy j hj),
    dif_pos (show fits m i from (Nat.le_add_right _ _).trans hu)]
  exact congrArg (x i * ·) (hc i j _ _ hu)

theorem projection_gap {E : EntryMap p l l₁ κ m N} {U : UnitaryOn N} {A : Kernel p l l₁ κ}
    (he : delta E) (hc : evaluates k E U A) {x y : Vec p l l₁ κ}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    ‖U (write E x) - write E y‖ = gap A x y := by
  have hu := hx.mono ((Nat.le_add_right _ _).trans hr)
  have hd : ‖U (write E x) - write E y‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖ ^ 2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map,RCLike.re_to_complex,
      write_norm he hy,write_norm he hu,coherent hc hx hr hy]
  rw [gap,← hd,Real.sqrt_sq (norm_nonneg _)]

theorem readout_gap {E : EntryMap p l l₁ κ m N} {U : UnitaryOn N} {A : Kernel p l l₁ κ}
    {C : Circuit N} {e : ℝ} (he : delta E) (hc : evaluates k E U A) (h : Bank.Close (run C) U e)
    {x y : Vec p l l₁ κ} (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    ‖run C (write E x) - write E y‖ ≤ e * ‖x‖ + gap A x y := by
  have hu := hx.mono ((Nat.le_add_right _ _).trans hr)
  rw [← write_norm he hu,← projection_gap he hc hx hr hy]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U (write E x)) _).trans
    (add_le_add_left (h _) _)

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Two Tapes
section

/-! Direct and swapped reference registers encode orthonormal families. -/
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
def primary (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    EntryMap p l l₁ (2*c) m (area (Feed.ports k p) n m k p c d h (occupiedWidth c a)) :=
  fun i hi => tape d h (other g i.2.2) z a P C (PulseSlot.Variable.Flex.direct f g i hi)

def alternate (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    EntryMap p l l₁ (2*c) m (area (Feed.ports k p) n m k p c d h (occupiedWidth c a)) :=
  fun i hi => tape d h (other f i.2.1) z a P C (PulseSlot.Variable.Flex.reversed f g i hi)

theorem primary_inj (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : delta (primary m d h a P C z f g) := by
  intro i j hi hj
  by_cases h' : i = j
  · subst j
    rw [if_pos rfl]
    exact tape_unit _ _ _ _ _ _ _ _
  rw [if_neg h']
  by_contra he
  have hx := tape_injective he
  apply h'
  exact Prod.ext hx.2.2 (Prod.ext (f.inj hx.2.1) ((other_iff g _ _).mp hx.1).symm)

theorem alternate_inj (m d h : ℕ) (a : ℕ) (P : Circuit (gridBits 1 1 (2*c))) (C : Circuit (2*c+a)) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : delta (alternate m d h a P C z f g) := by
  intro i j hi hj
  by_cases h' : i = j
  · subst j
    rw [if_pos rfl]
    exact tape_unit _ _ _ _ _ _ _ _
  rw [if_neg h']
  by_contra he
  have hx := tape_injective he
  apply h'
  exact Prod.ext hx.2.2 (Prod.ext ((other_iff f _ _).mp hx.1).symm (g.inj hx.2.1))

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
