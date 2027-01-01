import FourierSchur.PulseGeneration.BookPromisePrice

-- Digital Pulse Edge TM Book Fine Ports
section

/-! Each sparse row uses the full time signal together with its padded word and coordinate bits. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
def line (b : ℕ) (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (j : Fin m) : Line m k b c :=
  Dispatch.entry b (keys x) (source x.data.1) a (matrix x) j

theorem read_back (b : ℕ) (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (j : Fin m) :
    line b a x j = PulseSparsePlace.read j (PulseSlot.Variable.Flex.wired (b^2) a (sheet x) x.data.2 x.data.1) := by
  unfold line Dispatch.entry keys
  rw [rows_eq _ (slots_unique _)]
  rfl

theorem live_line (b : ℕ) (a : Header (ticks c)) (x : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u : Source p 0 l) (hx : x.data.1 = f.fill u)
    (j : Fin m) (t : Word p) (hj : PulseRoute.slots (sheet x) j = some t) :
    line b a x j = PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) a x.z u t := by
  rw [read_back,hx]
  exact PulseSlot.Variable.Flex.read_cell (b^2) a (sheet x) x.data.2 f u j t hj

def query (m k b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c)) (z : Modes p (4*(2*c)))
    (x y : Source p 0 l) (t : Word p) :=
  let V := PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) a z
  PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F) (V y t) (V x t)

def kernel (m k b q : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header (ticks c)) (z : Modes p (4*(2*c))) (u t : Source p 0 l) : ℂ :=
  ∏ r ∈ occupied (request k u), query m k b q (branch h T) a z u t r

def atom (m k b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c))
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) (i : Word p) :=
  let V := PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) a
  PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F) (V z t i) (V w u i)

theorem canonical (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (F : Circuit (N+1)) (a : Header (ticks c)) (z w : Modes p (4*(2*c))) (t u : Source p 0 l) :
    rowKernel k (refBound hk hm hl b q c N) (reference m k b q c F) a z w t u =
      if Compatible (b^2) (request k t) z w t u then
        ∏ i ∈ occupied (request k t), atom m k b q F a z w t u i else 0 := by
  let s := addresses (request k t)
  have hs : s.toFinset = occupied (request k t) := by
    ext i
    simp [s,PulseSparseBridge.addresses]
  have hn : s.Nodup := by simp [s,PulseSparseBridge.addresses]
  have ht : s.length ≤ m := by
    rw [← List.toFinset_card_of_nodup hn,hs]
    exact (PulseSparse.occupied_le _).trans hm
  have hc := as_reference (shared hk hm hl).symm (b^2) a z w t u s
    (rowBound m k b q c N) (refBound hk hm hl b q c N) (reference m k b q c F)
  rw [rowKernel]
  split
  · rw [← hc,reference_clean _ _ _ _ _ _ _ (by
      rw [PulseSlot.Variable.Flex.stream,List.length_map];exact ht)]
    rw [PulseSlot.Variable.Flex.stream,List.map_map]
    rw [← List.prod_toFinset _ hn,hs]
    rfl
  rfl

theorem isolated (m k b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c))
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) (i : Word p) (h : z i ≠ w i) :
    atom m k b q F a z w t u i = 0 := by
  apply off_diagonal m k b q c F
  intro he
  apply h
  exact (PulseSparsePlace.recover_signal a (z i)).symm.trans
    ((congrArg PulseSparsePlace.recover he).trans (PulseSparsePlace.recover_signal _ _))

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Reference
section

/-! The reference row kernel splits exactly into occupied groups and is diagonal in the coordinate value. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem diagonal_row (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (F : Circuit (N+1)) (a : Header (ticks c)) (z w : Modes p (4*(2*c))) (t u : Source p 0 l)
    (hw : w ≠ z) :
    rowKernel k (refBound hk hm hl b q c N) (reference m k b q c F) a z w t u = 0 := by
  rw [canonical hk hm hl]
  split
  next he =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hw)
    have hq : i ∈ occupied (request k t) := by
      by_contra hi'
      exact hi (he.1 i hi')
    exact Finset.prod_eq_zero hq (isolated m k b q F a z w t u i hi)
  rfl

theorem registered (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header (ticks c))
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) :
    rowKernel k (refBound hk hm hl b q c (padding b c N)) (reference m k b q c (branch h T))
        a z w t u =
      if w = z ∧ agrees (b^2) k u t then kernel m k b q h T a w u t else 0 := by
  by_cases he : w = z
  · subst w
    rw [canonical hk hm hl]
    by_cases hg : agrees (b^2) k u t
    · have hc : Compatible (b^2) (request k t) z z t u :=
        ⟨fun _ _ => rfl,symmetric _ _ _ _ hg⟩
      rw [if_pos hc,if_pos ⟨rfl,hg⟩,← PulseSparseBridge.request_eq k hg.1]
      rfl
    have hc : ¬ Compatible (b^2) (request k t) z z t u :=
      fun h' => hg (symmetric _ _ _ _ h'.2)
    rw [if_neg hc,if_neg (fun he => hg he.2)]
  rw [diagonal_row hk hm hl _ _ _ _ _ _ _ _ he,if_neg (fun ht => he ht.1)]

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Rows
section

/-! The parallel action exposes the matrix entry of each full-precision row. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
def component (b q N : ℕ) (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (j : Fin m)
    (u : Point c) : Space (widthAt m k b q c N) :=
  ket (Dispatch.fields k b q N (keys x) (source x.data.1) a (fun _ => Connect.planes u) j)

def input (b : ℕ) (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c) :
    Line m k b c :=
  (PulseSparsePlace.signal a u,(line b a x j).2)

theorem restored_at (b q N : ℕ) (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (j : Fin m)
    (u : Point c) :
    restoredRow k k m 0 b q c N (component b q N a x j u) =
      ReachPad (fit k k m 0 b q c N) (ket (code (input b a x j u))) := by
  rw [restoredRow,component,Dispatch.fields,portBits,Dispatch.restored]
  rfl

theorem rows (b q N : ℕ) (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (D : SlotMap m c) :
    sample b q N a x D =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N)) (fun j => component b q N a x j (D j)) :=
  Dispatch.rows_applied (Nat.le_refl k) b q N (keys x)
    (ActiveKeys.unique (PulseRoute.slots_unique (sheet x))) (source x.data.1) a (payload D)

theorem parallel (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (D : SlotMap m c) :
    run (batch m k b q c F) (sample b q N a x D) =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N))
        (fun j => run (worker m k b q c F) (component b q N a x j (D j))) := by
  rw [rows]
  exact PulseAddress.Bank.run_bank (fun _ : Fin m => worker m k b q c F) _

def factor (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c)) (x y : State p (4*(2*c)) m k)
    (j : Fin m) (u : Point c) :=
  ⟪component b q N a x j u,run (worker m k b q c F) (component b q N a y j u)⟫_ℂ

theorem product (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c)) (x y : State p (4*(2*c)) m k)
    (D : SlotMap m c) :
    ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y D)⟫_ℂ =
      ∏ j, factor b q F a x y j (D j) := by
  rw [parallel,rows]
  exact Dispatch.tensor_product _ _

theorem entry (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c)) (x y : State p (4*(2*c)) m k)
    (j : Fin m) (u : Point c) :
    factor b q F a x y j u = PulseSparseBridge.entry
      (fit k k m 0 b q c N) (localRun m k b q c F) (input b a y j u) (input b a x j u) := by
  unfold factor
  rw [← (restoredRow k k m 0 b q c N).inner_map_map,Clock.physical,restored_at,restored_at]
  rfl

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Product
section

/-! On a superposition of coordinates, the spectator bits enforce rowwise equality of the sampled field. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
def mixed (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c)) (x y : State p (4*(2*c)) m k)
    (R S : Array m c) (j : Fin m) :=
  ∑ u, (starRingEnd ℂ) (R j u) * (S j u * factor b q F a x y j u)

theorem distribute (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c)) (x y : State p (4*(2*c)) m k)
    (R S : Array m c) :
    ∏ j, mixed b q F a x y R S j =
      ∑ D, (starRingEnd ℂ) (amplitudes R D) *
        (amplitudes S D * ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y D)⟫_ℂ) := by
  unfold mixed
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,product,amplitudes,amplitudes,map_prod]

theorem coefficient (b q : ℕ) (hm : 1 ≤ m) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (2*span c)) (a : Header (ticks c))
    (hz : z = Fine.fill a)
    (x y : State p (4*(2*c)) m k) (R S : Array m c) :
    let L := trail m k b q c N
    ⟪superpose (b^2) L v z x R,run (engine s k p b q c hm F) (superpose (b^2) L w z y S)⟫_ℂ =
      if recorded b x = recorded b y ∧ v = w then ∏ j, mixed b q F a x y R S j else 0 := by
  intro L
  rw [superpose,superpose,map_sum,sum_inner,distribute]
  by_cases he : recorded b x = recorded b y ∧ v = w
  · rw [if_pos he]
    apply Finset.sum_congr rfl
    intro D _
    rw [inner_smul_left,inner_sum,Finset.sum_eq_single D]
    · rw [map_smul,inner_smul_right,diagonal b q hm F v w z a hz x y D D,if_pos he.1,if_pos ⟨he.2,rfl⟩]
    · intro E _ hE
      rw [map_smul,inner_smul_right,diagonal b q hm F v w z a hz x y D E,if_pos he.1,
        if_neg (fun h => hE h.2.symm),mul_zero]
    simp
  rw [if_neg he]
  apply Finset.sum_eq_zero
  intro D _
  rw [inner_smul_left,inner_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun E _ => ?_)
  rw [map_smul,inner_smul_right,diagonal b q hm F v w z a hz x y D E]
  by_cases h₁ : recorded b x = recorded b y
  · rw [if_pos h₁,if_neg (fun h => he ⟨h₁,h.1⟩),mul_zero]
  rw [if_neg h₁,mul_zero]

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Park
section

/-! Idle physical slots leave each sampled plane fixed, including on an empty word. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

open ShearGatesWords (Block)
open ShearGatesAccuracy (target)
open TensorCall (exactInput exactOutput)
open GridFlagAux (turn)
open scoped ShearGatesPhysical Matrix.Norms.L2Operator
variable {ε : ℝ}

open FourierSchur.DigitalPulse.Edge.Binary.Order (physical_room interpreted logical)
open PulseCompact (defect)

open FourierSchur.DigitalPulse.Edge.Binary.Order
  (inSize outSize letters tensorState letterState payloadState tensor_apply payload_apply
   packet inletCount tensorCount cellOrder)
open SmallAmplifyTM (copies copies_succ)
variable {τ : ℕ}

open SmallCycleControl (off Digit)
open FourierSchur.DigitalPulse.Edge.Binary.Order (Computes enclosing)
open RowMove (tagged_order)

open PulseSlot (Slice)
open RowMove (Matrix.inside Matrix.token)
open FourierSchur.DigitalPulse.Edge.Binary.Order (at_request)

theorem parked (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (ht : run D₁ (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (tensorCount c) ≤ N) (hf : Controls D₁ F)
    (hj : PulseRoute.slots (sheet x) j = none) :
    run (worker m k b q₀ c F) (component b q₀ N a x j u) = component b q₀ N a x j u := by
  let R := fun _ : Fin m => (((true,a),Connect.planes u) : Arithmetic.Input (2^0) (2*c) (ticks c))
  let t := GroupRows.line b (Nat.le_refl k) R (keys x) (source x.data.1) j
  have hj' : keys x j = none := by unfold keys ActiveKeys.list; rw [hj]; rfl
  have he : t.n = 0 := by
    unfold t GroupRows.line GroupRows.basis GroupRows.assigned
    rw [hj']
  have ha : t.actual := by
    unfold Slice.actual
    rw [he]
    exact congrArg (fun u => u.1.1) (GroupRows.signals b (Nat.le_refl k) R _ _ j)
  have hi : RowMove.Matrix.inputs b q₀ N (PulseSlot.cap_letters 0) (by positivity) t =
      component b q₀ N a x j u := by
    unfold t
    rw [RowMove.Matrix.input_eq,GroupRows.line,Dispatch.basic_start,
      GroupRows.assigned_src b (Nat.le_refl k) _ (keys x)
        (ActiveKeys.unique (PulseRoute.slots_unique (sheet x))),transport_ket,ReachPad_ket]
    rfl
  obtain ⟨h,h₀⟩ := Idle.token_clear (by decide : 0 < 2^0) (by simpa : 2*2^0 ≤ b) hb hk hq hc ht hw hf t ha he
  have h₁ := RowMove.Matrix.loaded coeff F h (PulseSlot.cap_letters 0) (by positivity)
    (by simpa : 2*2^0 ≤ b) hb t t ha ha rfl
  dsimp only at h₁
  rw [hi] at h₁
  exact sub_eq_zero.mp (norm_eq_zero.mp (h₁.trans h₀))

theorem dormant (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header (ticks c)) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hj : PulseRoute.slots (sheet x) j = none) :
    let v := component b q₀ (padding b c N) a x j u
    run (worker m k b q₀ c (branch h T)) v = v :=
  parked a x j u hk hb hq hc (Idle.trigger_blank h T)
    (((h.trans (Nat.le_add_right N N)).trans (Idle.fits _ _)).trans (Nat.le_add_right _ _))
    (Echo.Local.controls _) hj

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Quiet
section

/-! In a coherent superposition the unrequested rows give the identity inner product. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem parked_equal (b q N : ℕ) (a : Header (ticks c)) (x y : State p (4*(2*c)) m k)
    (hk : keys x = keys y) (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) (u : Point c) :
    component b q N a x j u = component b q N a y j u := by
  have h₀ : keys x j = none := by unfold keys ActiveKeys.list; rw [hj]; rfl
  unfold component
  rw [← hk]
  apply congrArg ket
  apply (Dispatch.fields_iff _ _ _ _ _ _ _ _ _ _).mpr
  have ha (t : PulseRoute.Source (p+1) 0 k) :
      (PulseRoute.bank (b^2) (keys x) t).2 j = (0,fun _ => 0) :=
    Prod.ext (PulseRoute.length_zero _ _ _ h₀) (funext (PulseRoute.bank_none _ _ _ h₀))
  rw [ha,ha]

theorem one (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header (ticks c))
    (x y : State p (4*(2*c)) m k) (he : keys x = keys y)
    (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) (u : Point c) :
    factor b q₀ (branch h T) a x y j u = 1 := by
  unfold factor
  rw [← parked_equal _ _ _ a x y he j hj,dormant h T a x j u hk hb hq hc hj,component,
    Dispatch.ket_product,if_pos rfl]

theorem quiet (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header (ticks c))
    (x y : State p (4*(2*c)) m k) (he : keys x = keys y)
    (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :
    mixed b q₀ (branch h T) a x y (array P r x) (array P r y) j =
      if values y j = values x j then 1 else 0 := by
  rw [← amp_orthogonal P r]
  unfold mixed array
  apply Finset.sum_congr rfl
  intro u _
  rw [one hk hb hq hc h T a x y he j hj,mul_one,mul_comm]

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Blend
section

/-! The tensor product comparison sums over the active values only. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
def blend (m k b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c))
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x y : Modes p (4*(2*c)))
    (u v : Source p 0 l) (j : Word p) : ℂ :=
  ∑ t, conj (amp P r (x j) t) * (amp P r (y j) t * query m k b q F a (fun _ => t) u v j)

def integrated (m k b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c))
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x y : Modes p (4*(2*c)))
    (u v : Source p 0 l) : ℂ :=
  ∏ j ∈ occupied (request k u), blend m k b q F a P r x y u v j

theorem blended (m k b q : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header (ticks c)) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (x y : Modes p (4*(2*c))) (u v : Source p 0 l) :
    (∑ z, tensor P r y z * conj (tensor P r x z) * kernel m k b q h T a z u v) =
      if ∀ j, j ∉ occupied (request k u) → x j = y j then
        integrated m k b q (branch h T) a P r x y u v else 0 := by
  let D := occupied (request k u)
  let g := fun j t => query m k b q (branch h T) a (fun _ => t) u v j
  let f : Word p → Point c → ℂ := fun j t => conj (amp P r (x j) t) * (amp P r (y j) t * if j ∈ D then g j t else 1)
  have hu (j : Word p) : ∑ z, f j z = if j ∈ D then blend m k b q (branch h T) a P r x y u v j
      else if x j = y j then 1 else 0 := by
    by_cases hj : j ∈ D
    · simp only [f,hj,if_true]
      rfl
    simp only [f,hj,if_false,mul_one]
    simp only [eq_comm (a:=x j)]
    rw [← amp_orthogonal P r]
    exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)
  have he := Fintype.prod_sum f
  simp only [hu] at he
  have hp := @selective_product (Word p) _ _ D (blend m k b q (branch h T) a P r x y u v)
    (fun j => x j = y j) (fun j => inferInstanceAs (Decidable (x j = y j)))
  refine Eq.trans ?_ ((he.symm.trans hp).trans ?_)
  case refine_2 =>
    unfold integrated
    by_cases h' : ∀ j, j ∉ D → x j = y j
    · rw [if_pos h',if_pos h']
    rw [if_neg h',if_neg h']
  apply Finset.sum_congr rfl
  intro z _
  unfold f
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← map_prod,guarded_product]
  change tensor P r y z * conj (tensor P r x z) * kernel m k b q h T a z u v =
    conj (tensor P r x z) * (tensor P r y z * kernel m k b q h T a z u v)
  ring

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fine Rotate
section

/-! Both representations have the same rotation kernel for each occupied address. -/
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

namespace Precise
open PulseSparseBridge (rowChange)
open PulseSparseRotate (rotated amp)
open PulseCompact (gridBits)
open scoped ComplexConjugate
open PulseSparseRotate (tensor rowKernel_conjugate amp_orthogonal)
open PulseSparseBridge (digitBits column Gaussian)
open OriginalAlphabet.VacuumGrid (prepError)
set_option maxHeartbeats 900000
theorem rotated_kernel (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header (ticks c)) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (x y : Modes p (4*(2*c))) (u v : Source p 0 l) :
    let f := refBound hk hm hl b q c (padding b c N)
    let V := reference m k b q c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    rowKernel k f (rotated f W V) a y x v u =
      if compatible (b^2) k x y u v then integrated m k b q (branch h T) a P r x y u v else 0 := by
  intro f V W
  unfold W
  rw [rowKernel_conjugate]
  simp only [f,V,registered hk hm hl]
  by_cases he : agrees (b^2) k u v
  · simp only [he,and_true,compatible]
    rw [← blended]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single z]
    · rw [if_pos rfl]
    · intro w _ hw
      rw [if_neg hw,mul_zero]
    simp
  simp [he,compatible]

theorem live_at (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c))
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (j : Fin m) (i : Word p) (hj : PulseRoute.slots (sheet x) j = some i)
    (hj' : PulseRoute.slots (sheet y) j = some i) (t : Point c) :
    factor b q F a x y j t = query m k b q F a (fun _ => t) u v i := by
  rw [entry,input,input,live_line b a x f u hx j i hj,live_line b a y f v hy j i hj']
  rfl

theorem active (b q : ℕ) (F : Circuit (N+1)) (a : Header (ticks c))
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (j : Fin m) (i : Word p) (hj : PulseRoute.slots (sheet x) j = some i)
    (hj' : PulseRoute.slots (sheet y) j = some i)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :
    mixed b q F a x y (array P r x) (array P r y) j = blend m k b q F a P r x.z y.z u v i := by
  have he : values x j = x.z i := ((PulseSparse.opened_rep (sheet x)).value j i
    ((slots_iff _ _ _).mp hj).2).2
  have he' : values y j = y.z i := ((PulseSparse.opened_rep (sheet y)).value j i
    ((slots_iff _ _ _).mp hj').2).2
  unfold mixed blend array
  apply Finset.sum_congr rfl
  intro t _
  rw [live_at b q F a x y f u v hx hy j i hj hj',he,he']

end Precise

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
