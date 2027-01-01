import FourierSchur.PulseGeneration.BookLabels
import FourierSchur.PulseCircuits.FlexShift
import FourierSchur.PulseGeneration.RouteInsertRateDense
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.PulseCircuits.VacuaPlane

-- Digital Pulse Edge TM Book Reference Kernel
section

/-! The logical row transfer is diagonal in the joint grid state and compares the same mask and retained data as the emitted sparse window. -/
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

theorem diagonal (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (F : Circuit (N+1)) (a : Header c) (z w : Modes p (4*(2*c))) (t u : Source p 0 l)
    (hw : w ≠ z) :
    rowKernel k (refBound hk hm hl b q c N) (reference m k b q c F) (lift a) z w t u = 0 := by
  rw [canonical hk hm hl]
  split
  next he =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hw)
    have hq : i ∈ occupied (request k t) := by
      by_contra hi'
      exact hi (he.1 i hi')
    exact Finset.prod_eq_zero hq (isolated m k b q F a z w t u i hi)
  rfl

theorem symmetric (B k : ℕ) (u t : Source p 0 l) : agrees B k u t → agrees B k t u := by
  rintro ⟨h,e⟩
  rw [PulseSparseBridge.request_eq k h] at e
  exact ⟨h.symm,e.symm⟩

theorem registered (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) :
    rowKernel k (refBound hk hm hl b q c (padding b c N)) (reference m k b q c (branch h T))
        (lift a) z w t u =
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
  rw [diagonal hk hm hl _ _ _ _ _ _ _ _ he,if_neg (fun ht => he ht.1)]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Transfer Kernel
section

/-! Exact clocked physical matrix elements agree with the pre-existing ordered logical kernel. Only the input must have room to expand. -/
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

theorem match_sheets (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u t : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t)
    (he : x.z = y.z) (ha : PulseRoute.mask u = PulseRoute.mask t) : sheet x = sheet y := by
  unfold sheet
  simp only [hx,hy,he,same_asks f u t ha]

theorem evaluate (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet y) = false) :
    let E := fun (v : Bits s) (x : State p (4*(2*c)) m k) => startAt b q₀ (padding b c N) v z x
    let U := sparse s k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ⟪E v x,run U (E w y)⟫_ℂ =
      if v = w then rowKernel k (refBound hk hm f.le b q₀ c (padding b c N)) A (lift a) y.z x.z t u
      else 0 := by
  intro E U A
  unfold A
  rw [registered hk hm f.le]
  by_cases ht : blocked (sheet x) = false
  · refine (sparse_entry hk hb hq hc (hk.trans_le hm) i h T v w z a hz x y f u t hx hy ht).trans ?_
    split_ifs <;> tauto
  have hs : sheet x ≠ sheet y := fun h => ht ((congrArg blocked h).trans he)
  have hh : ¬ same b v w x y := fun h => hs ((same_iff _ _ _ _ _).mp h).1
  have hg : ¬ (x.z = y.z ∧ agrees (b^2) k u t) :=
    fun h => hs (match_sheets x y f u t hx hy h.1 h.2.1)
  refine (coefficient b q₀ (hk.trans_le hm) i (branch h T) v w z a hz x y).trans ?_
  rw [if_neg hh,if_neg hg,ite_self]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book First Kernel
section

/-! The query word and its coherent spectator are actual masked source bits. Both orientations recover the old kernel, including zero-length slices. -/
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

abbrev other (f : PulseSlot.Variable.Frame p 0 k l) (u : Source p 0 l) :=
  plain (source (f.fill u))

theorem other_iff (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l) :
    other f u = other f v ↔ v = u := by
  constructor
  · intro h
    exact (f.inj (ActiveKeys.plain_inj h)).symm
  rintro rfl
  rfl

theorem first (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (x y : Dense p l l₁ (2*c)) (hx : PulseSparseBridge.fits m x) (hy : PulseSparseBridge.fits m y)
    (he : (support y.1).card+k ≤ m) :
    let E := fun (u : Dense p l l₁ (2*c)) (hu : PulseSparseBridge.fits m u) =>
      startAt b q₀ (padding b c N) (other g u.2.2) z (PulseSlot.Variable.Flex.direct f g u hu)
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ⟪E x hx,run U (E y hy)⟫_ℂ =
      PulseSparseBridge.ordinary p l₁ k (refBound hk hm f.le b q₀ c (padding b c N)) A (lift a) y x := by
  intro E U A
  have ht := evaluate hk hb hq hc hm i h T (other g x.2.2) (other g y.2.2) z a hz
    (PulseSlot.Variable.Flex.direct f g x hx) (PulseSlot.Variable.Flex.direct f g y hy)
    f x.2.1 y.2.1 rfl rfl (no_overflow _ he)
  refine ht.trans ?_
  unfold PulseSparseBridge.ordinary
  by_cases h₁ : other g x.2.2 = other g y.2.2
  · rw [if_pos h₁,if_pos ((other_iff g _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff g _ _).mpr h₁)]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Second Kernel
section

/-! The reversed source uses the second word as the physical processor input, retaining the first word exactly. -/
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

theorem second (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    (x y : Dense p l l₁ (2*c)) (hx : PulseSparseBridge.fits m x) (hy : PulseSparseBridge.fits m y)
    (he : (support y.1).card+k ≤ m) :
    let E := fun (u : Dense p l l₁ (2*c)) (hu : PulseSparseBridge.fits m u) =>
      startAt b q₀ (padding b c N) (other f u.2.1) z (PulseSlot.Variable.Flex.reversed f g u hu)
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ⟪E x hx,run U (E y hy)⟫_ℂ =
      PulseSparseBridge.other p l k (refBound hk hm g.le b q₀ c (padding b c N)) A (lift a) y x := by
  intro E U A
  have ht := evaluate hk hb hq hc hm i h T (other f x.2.1) (other f y.2.1) z a hz
    (PulseSlot.Variable.Flex.reversed f g x hx) (PulseSlot.Variable.Flex.reversed f g y hy)
    g x.2.2 y.2.2 rfl rfl (no_overflow _ he)
  refine ht.trans ?_
  unfold PulseSparseBridge.other
  by_cases h₁ : other f x.2.1 = other f y.2.1
  · rw [if_pos h₁,if_pos ((other_iff f _ _).mp h₁)]
    rfl
  rw [if_neg h₁,if_neg (mt (other_iff f _ _).mpr h₁)]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Verified Rows
section

/-! The auxiliary scratch rotation preserves the original row-error theorem and all protected signals. -/
set_option autoImplicit false
set_option maxHeartbeats 485000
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

abbrev core (k b q c : ℕ) (F : Circuit (N+1))
    (h : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q c N) :=
  Binary.Order.logical (cellOrder k 1 b c) h (RowMove.Matrix.token coeff k 1 b q c F)

theorem streamed (hb : 2 ≤ b) (m : ℕ) (hw : totalWidth k 1 b (2*c) (ticks c) ≤ s)
    (U : Circuit s) (h : rowWidth m k b c ≤ N) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) (by simpa : 2*1 ≤ b) hb hw U h V)
    (hc : noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c)) (R:=PulseRoutePlace.DataRow 0 k m (b^2)) h V) :
    faithful (k:=k) (m:=m) (w:=0) (by simpa : 2*1 ≤ b) hb hw U (Nat.le_add_right _ _)
      (Reference.row m h V) ∧
    noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c)) (R:=PulseRoutePlace.DataRow 0 k m (b^2))
      (Nat.le_add_right _ _) (Reference.row m h V) := by
  constructor
  · intro x y hx hy he
    exact (Reference.stream_error h (Nat.add_sub_of_le h) m V
      (x.start b (PulseSlot.cap_letters 0) (by positivity))
      (y.start b (PulseSlot.cap_letters 0) (by positivity))).trans (hf x y hx hy he)
  intro i j hij
  exact (Reference.stream_entry h (Nat.add_sub_of_le h) m V i j).trans (hc i j hij)

theorem matched (hb : 2 ≤ b) (F : Circuit (N+1)) (m : ℕ)
    (h : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q₀ c N)
    (hw : totalWidth k 1 b (2*c) (ticks c) ≤ RowMove.Matrix.extent k 1 b q₀ c N) :
    faithful (k:=k) (m:=m) (w:=0) (by simpa : 2*1 ≤ b) hb hw (core k b q₀ c F h)
      (rowBound m k b q₀ c N) (reference m k b q₀ c F) ∧
    noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c)) (R:=PulseRoutePlace.DataRow 0 k m (b^2))
      (rowBound m k b q₀ c N) (reference m k b q₀ c F) := by
  exact streamed hb m hw (core k b q₀ c F h) (fit k k m 0 b q₀ c N) (localRun m k b q₀ c F)
    (RowMove.Matrix.slot (w:=0) coeff F h (by simpa : 2*2^0 ≤ b) hb k m hw (fit k k m 0 b q₀ c N))
    (off_diagonal m k b q₀ c F)

theorem matched_all (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k)
    (hb : 2 ≤ b) (F : Circuit (N+1))
    (h : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q₀ c N)
    (hw : totalWidth k 1 b (2*c) (ticks c) ≤ RowMove.Matrix.extent k 1 b q₀ c N) :
    faithful (k:=l) (m:=referenceSize k m) (w:=0) (by simpa : 2*1 ≤ b) hb hw
      (core k b q₀ c F h) (refBound hk hm hl b q₀ c N) (reference m k b q₀ c F) ∧
    noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c))
      (R:=PulseRoutePlace.DataRow 0 l (referenceSize k m) (b^2))
      (refBound hk hm hl b q₀ c N) (reference m k b q₀ c F) := by
  have hu := matched hb F m h hw
  exact port_eq (m:=m) (k:=l) (K:=k) (m':=referenceSize k m) (κ:=2*c) (τ:=ticks c)
    (shared hk hm hl).symm (by simpa : 2*1 ≤ b) hb hw (core k b q₀ c F h) (rowBound m k b q₀ c N)
    (reference m k b q₀ c F) hu.1 hu.2

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Storage
section

/-! Decoding the actual stored tape before opening any requested modes. -/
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

theorem decode_words {x y : Fin m → Word w} (h : ∀ i < m*w, words x i = words y i) : x = y := by
  funext i
  apply Encoding.inj
  funext j
  change code (x i) j = code (y i) j
  rw [SortedJoin.code_word,SortedJoin.code_word]
  have hj : j.val < w := j.isLt.trans_eq (SortedJoin.width_word _)
  rw [← GroupFlat.value x i hj,← GroupFlat.value y i hj]
  exact h _ (GroupFlat.offset i hj)

theorem decode_table {x y : Table p b m}
    (h : ∀ i < size m p b, imageBits x false i = imageBits y false i) : x = y := by
  have hx : (fun i => (x i).1) = (fun i => (y i).1) := by
    apply decode_words
    intro i hi
    have g := h i (by unfold size; omega)
    simp only [imageBits,glue,if_pos hi] at g
    exact g
  have hy : (fun i => (x i).2) = (fun i => (y i).2) := by
    apply decode_words
    intro i hi
    have g := h (m*(p+1)+i) (by unfold size; omega)
    simp only [imageBits,glue,if_neg (show ¬ m*(p+1)+i < m*(p+1) by omega),
      Nat.add_sub_cancel_left,if_pos hi] at g
    exact g
  exact funext fun i => Prod.ext (congrFun hx i) (congrFun hy i)

theorem decode_front {e f x y z w : ℕ → Bool}
    (h : GroupFlat.state s n d e x z = GroupFlat.state s n d f y w) :
    (∀ i < s, e i = f i) ∧ (∀ i < n, x i = y i) := by
  have ha := fun i => (GroupFlat.at_front s n d e x z i).symm.trans
    ((congrFun h _).trans (GroupFlat.at_front s n d f y w i))
  constructor
  · intro i hi
    simpa only [GroupFlat.front,if_pos hi] using ha ⟨i,by omega⟩
  intro i hi
  simpa only [GroupFlat.front, if_neg (show ¬ s+i < s by omega),GroupFlat.get,
    Nat.add_sub_cancel_left,if_pos hi] using ha ⟨s+i,by omega⟩

def savedBits (x : State p b m k) :=
  GroupFlat.state (Feed.ports k p) (half m p b) (Feed.work m k p b)
    (words (Feed.initial x.data.1)) (Feed.input (sheet x)) (fun _ => false)

theorem decode_saved (x y : State p b m k) (h : savedBits x = savedBits y) :
    x.data.1 = y.data.1 ∧ x.z = y.z := by
  have ha := decode_front h
  have he : x.data.1 = y.data.1 := ActiveKeys.plain_inj (funext (fun i => ha.1 _ i.isLt))
  refine ⟨he,?_⟩
  have hq : (sheet x).q = (sheet y).q := congrArg PulseSlot.Variable.Flex.asks he
  have ht : (stored (sheet x)).1 = (stored (sheet y)).1 := by
    apply decode_table
    intro i hi
    have g := ha.2 i (by unfold half; omega)
    simp only [Feed.input,glue,if_pos hi] at g
    exact g
  have hb : sheet x = sheet y := PulseSparse.stored_inj (Prod.ext ht (congrArg codeQ hq))
  exact congrArg PulseSparse.Frame.x hb

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Cell Bits
section

/-! Injectivity of the physical representation, with both the spectator and clock retained. -/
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

def initial (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k) :
    Bits (total s n m k p c d h) :=
  join (savedBits (prepared x)) (blank m k p d h v z)

theorem initial_eq (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k) :
    storedState d h v z x = ket (initial d h v z x) := by
  unfold storedState Feed.start Feed.basis
  rw [slot_ket]
  rfl

theorem capture (d h : ℕ) {v w : Bits s} {z t : Bits (n*span c)}
    {x y : State p (4*(2*c)) m k} (he : initial d h v z x = initial d h w t y) :
    v = w ∧ z = t ∧ x.data.1 = y.data.1 ∧ x.z = y.z := by
  have hf := (UniformDigitCoin.join_eq _ _ _ _).mp he
  have ht := decode_saved (prepared x) (prepared y) hf.1
  have hl := (UniformDigitCoin.join_eq _ _ _ _).mp hf.2
  have hk := (UniformDigitCoin.join_eq _ _ _ _).mp hl.1
  have hj := (UniformDigitCoin.join_eq _ _ _ _).mp hk.1
  have hi := (UniformDigitCoin.join_eq _ _ _ _).mp hj.1
  have hg := (UniformDigitCoin.join_eq _ _ _ _).mp hi.1
  have ha := (UniformDigitCoin.join_eq _ _ _ _).mp hg.1
  exact ⟨ha.1,ha.2,ht.1,funext fun i => pack_inj (congrFun ht.2 i)⟩

abbrev BasisMap (p l l₁ κ m N : ℕ) :=
  (x : Dense p l l₁ κ) → fits m x → Bits N

def distinct (E : BasisMap p l l₁ κ m N) : Prop :=
  ∀ i j hi hj, E i hi = E j hj → i = j

def primary (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    BasisMap p l l₁ (2*c) m (total (Feed.ports k p) n m k p c d h) :=
  fun i hi => initial d h (other g i.2.2) z (PulseSlot.Variable.Flex.direct f g i hi)

def alternate (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) :
    BasisMap p l l₁ (2*c) m (total (Feed.ports k p) n m k p c d h) :=
  fun i hi => initial d h (other f i.2.1) z (PulseSlot.Variable.Flex.reversed f g i hi)

theorem primary_inj (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : distinct (primary m d h z f g) := by
  intro i j hi hj he
  have hx := capture d h he
  exact Prod.ext hx.2.2.2 (Prod.ext (f.inj hx.2.2.1) ((other_iff g _ _).mp hx.1).symm)

theorem alternate_inj (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) : distinct (alternate m d h z f g) := by
  intro i j hi hj he
  have hx := capture d h he
  exact Prod.ext hx.2.2.2 (Prod.ext ((other_iff f _ _).mp hx.1).symm (g.inj hx.2.2.1))

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Coherence
section

/-! Exact transport of coherent errors on the admissible occupation subspace, with all leakage retained. -/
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

def bitsOf (E : BasisMap p l l₁ κ m N) (i : Dense p l l₁ κ) : Bits N :=
  if h : fits m i then E i h else zeros N

def encode (E : BasisMap p l l₁ κ m N) (x : Vec p l l₁ κ) : Space N :=
  ∑ i, x i • ket (bitsOf E i)

theorem encode_norm {E : BasisMap p l l₁ κ m N} (he : distinct E)
    {x : Vec p l l₁ κ} (hx : Small m x) : ‖encode E x‖^2 = ‖x‖^2 := by
  rw [encode,UniformDigit.pythagoras,EuclideanSpace.norm_sq_eq]
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul,show ‖ket (bitsOf E i)‖ = 1 from ExactThree.ket_norm _,mul_one]
  intro i j hij
  by_cases hi : x i = 0
  · simp [hi]
  by_cases hj : x j = 0
  · simp [hj]
  have hne : bitsOf E i ≠ bitsOf E j := by
    rw [bitsOf,bitsOf,dif_pos (hx i hi),dif_pos (hx j hj)]
    exact fun ha => hij (he i j _ _ ha)
  rw [inner_smul_left,inner_smul_right,show
    ⟪ket (bitsOf E i), ket (bitsOf E j)⟫_ℂ =
      ket (bitsOf E j) (bitsOf E i) from ExactThree.ket_inner _ _]
  simp [ket,EuclideanSpace.single,hne]

def evaluates (k : ℕ) (E : BasisMap p l l₁ κ m N) (U : Circuit N) (A : Kernel p l l₁ κ) : Prop :=
  ∀ i j hi hj, (support i.1).card+k ≤ m → ⟪ket (E j hj),run U (ket (E i hi))⟫_ℂ = A i j

theorem coherent {E : BasisMap p l l₁ κ m N} {U : Circuit N} {A : Kernel p l l₁ κ}
    (hc : evaluates k E U A) {x y : Vec p l l₁ κ}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    ⟪encode E y,run U (encode E x)⟫_ℂ = ⟪y,act A x⟫_ℂ := by
  rw [encode,encode,map_sum,sum_inner,PiLp.inner_apply]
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
  rw [map_smul,inner_smul_right,bitsOf,bitsOf,dif_pos (hy j hj),
    dif_pos (show fits m i from (Nat.le_add_right _ _).trans hu)]
  exact congrArg (x i * ·) (hc i j _ _ hu)

theorem physical_gap {E : BasisMap p l l₁ κ m N} {U : Circuit N} {A : Kernel p l l₁ κ}
    (he : distinct E) (hc : evaluates k E U A) {x y : Vec p l l₁ κ}
    (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    ‖run U (encode E x) - encode E y‖ = gap A x y := by
  have hu := hx.mono ((Nat.le_add_right _ _).trans hr)
  have hd : ‖run U (encode E x) - encode E y‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖ ^ 2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map,RCLike.re_to_complex,
      encode_norm he hy,encode_norm he hu,coherent hc hx hr hy]
  rw [gap,← hd,Real.sqrt_sq (norm_nonneg _)]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pair Error
section

/-! Exact full-space errors of both masked sparse queries for arbitrary work registers. -/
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

theorem primary_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    {x y : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := primary m (b^2) (trail m k b q₀ c d) z f g
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ‖run U (encode E x) - encode E y‖ =
      gap (PulseSparseBridge.ordinary p l₁ k (refBound hk hm f.le b q₀ c d) A (lift a)) x y := by
  intro d E U A
  refine physical_gap (primary_inj m (b^2) (trail m k b q₀ c d) z f g) ?_ hx hr hy
  intro u v hu hv he
  have hp := first hk hb hq hc hm i h T z a hz f g v u hv hu he
  dsimp only [startAt] at hp
  rw [initial_eq,initial_eq] at hp
  exact hp

theorem alternate_gap (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    {x y : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hy : Small m y) :
    let d := padding b c N
    let E := alternate m (b^2) (trail m k b q₀ c d) z f g
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ‖run U (encode E x) - encode E y‖ =
      gap (PulseSparseBridge.other p l k (refBound hk hm g.le b q₀ c d) A (lift a)) x y := by
  intro d E U A
  refine physical_gap (alternate_inj m (b^2) (trail m k b q₀ c d) z f g) ?_ hx hr hy
  intro u v hu hv he
  have hp := second hk hb hq hc hm i h T z a hz f g v u hv hu he
  dsimp only [startAt] at hp
  rw [initial_eq,initial_eq] at hp
  exact hp

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Calibrate
section

/-! NAND vacuum guards fit inside the binary precision chosen for a general recursive tensor circuit. -/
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

open Dispatch.Coordinate.Inline (Valid installed)
open PulseCompact.Program.Expanded (Calibrated)
variable {X₀ Y₀ Z₀ : ℝ}

theorem direct_valid (hb : 2 ≤ b) (c : ℕ) :
    Valid hb c (Deploy.table hb c) ((2:ℝ)^c)⁻¹ :=
  ⟨Deploy.room hb _,Deploy.solved hb _⟩

theorem guard_budget (hA : 0 < X₀) (hc : 2 ≤ Y₀) (hL : 1 ≤ Z₀) :
    4*((2:ℝ)^Arithmetic.digits X₀ Y₀ Z₀)⁻¹ ≤ Real.exp (-(X₀+1+Y₀+2)*Z₀) := by
  have hs := (Arithmetic.bits_control hA hc hL).2.2
  have he : 4 ≤ Real.exp (3*Z₀) := by linarith [Real.add_one_le_exp (3*Z₀)]
  apply (mul_le_mul he hs (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem silent_valid (hb : 2 ≤ b) (hA : 0 < X₀) (hc : 2 ≤ Y₀) (hL : 1 ≤ Z₀)
    (h : Idle.input b (Arithmetic.digits X₀ Y₀ Z₀) ≤ N)
    (T : Circuit N) (ht : Valid hb (Arithmetic.digits X₀ Y₀ Z₀) T
      ((2:ℝ)^Arithmetic.digits X₀ Y₀ Z₀)⁻¹) :
    Valid hb (Arithmetic.digits X₀ Y₀ Z₀) (Idle.silent h T)
      (Real.exp (-(X₀+1+Y₀+2)*Z₀)) := by
  obtain ⟨u,hu⟩ := Idle.valid hb h T ht
  exact ⟨u,fun x => (hu x).trans (guard_budget hA hc hL)⟩

theorem calibration (k g : ℕ) (hrb : 2*1 ≤ b) (hb : 2 ≤ b) (hk : 0 < k)
    (hq : 0 < q₀) (hA : 0 < X₀) (hc : 2 ≤ Y₀) (hL : 1 ≤ Z₀)
    (hu : 7*((X₀+2+4*Y₀+2)/Real.log 2 + 4) ≤ Z₀)
    (he : (b:ℝ) ≤ Real.exp (Y₀*Z₀)) (hq' : (q₀:ℝ) ≤ Real.exp (Y₀*Z₀))
    (h : Idle.input b (Arithmetic.digits X₀ Y₀ Z₀) ≤ N)
    (T : Circuit N) (ht : Valid hb (Arithmetic.digits X₀ Y₀ Z₀) T
      ((2:ℝ)^Arithmetic.digits X₀ Y₀ Z₀)⁻¹) :
    let d := Arithmetic.digits X₀ Y₀ Z₀
    ∃ e, Calibrated hrb hb (physical_room (cellOrder k 1 b d).symm e)
      (core k b q₀ d (branch h T) e) g q₀ d (Real.exp (-X₀*Z₀)) := by
  intro d
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (X₀+2+4*Y₀+2)/Real.log 2 := by positivity
  obtain ⟨_,_,hbd,_,hm,_⟩ := fractional hA hc hL (by linarith) hrb hb hq he hq'
  obtain ⟨e,hU⟩ := Dispatch.Coordinate.Inline.installed k g hrb hb hk (by decide) hq hA hc hL hu he hq'
    (silent_valid hb hA hc hL h T ht)
  exact ⟨e,hU,rfl,hq,hbd,hm⟩

open HaarFinalParam (degree power)
theorem depth_room {j L : ℕ} {A a : ℝ} (ha : (power j:ℝ) ≤ a) (hA : 0 < A)
    (hA' : Real.exp (A+1+4*(a+1)) ≤ L) :
    7*(((A+1)+2+4*(a+(HaarFinalParam.degree j:ℝ)+2)+2)/Real.log 2 + 4) ≤ L := by
  have hp : 96 ≤ (power j:ℝ) := by
    exact_mod_cast (show 96 ≤ power j by unfold power; omega)
  have hd : (HaarFinalParam.degree j:ℝ) ≤ 5+4*a := by
    unfold HaarFinalParam.degree
    push_cast
    linarith
  let t := A+1+4*(a+1)
  have ht : 380 ≤ t := by unfold t; linarith
  have h₀ : 90*t ≤ Real.exp t := by
    have he := Real.add_one_le_exp (t/2)
    have hf : (t/2+1)^2 ≤ Real.exp t := by
      calc (t/2+1)^2 ≤ (Real.exp (t/2))^2 := pow_le_pow_left₀ (by linarith) he _
           _ = _ := by rw [sq,← Real.exp_add,add_halves]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
  let u := (A+1)+2+4*(a+(HaarFinalParam.degree j:ℝ)+2)+2
  have hu : 0 ≤ u := by unfold u; linarith
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have he : u/Real.log 2 ≤ 2*u := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    linarith [mul_le_mul_of_nonneg_left hh hu]
  apply le_trans _ (h₀.trans hA')
  unfold t
  unfold u at he
  linarith

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Scheduled
section

/-! Calibration and averaged error at the prescribed capacity, depth and repeat count. -/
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

open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Calibrated estimate Represents)
open PulseGrid (clockDepth clock_bounds)
open HaarTail (capacity)
open HaarFinalParam (power)
open PulseSlot.Variable.Flex (size_pos)
variable {L' D' J' : ℕ} {A' C' a' : ℝ}
universe τ₀

theorem scheduled (hk : 0 < k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A') (hA' : Real.exp (A'+1+4*(a'+1)) ≤ L')
    (h : Idle.input (capacity 1 L' J') (clockDepth a' A' L' J') ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL J' (r:=1)) (clockDepth a' A' L' J') T
      ((2:ℝ)^clockDepth a' A' L' J')⁻¹) :
    let d := clockDepth a' A' L' J'
    let q := repeats L' (HaarFinalParam.degree J')
    let b := capacity 1 L' J'
    ∃ e, estimate.{τ₀} d hg hr (capacity_room 1 hL J') (capacity_two hL J')
      (physical_room (cellOrder k 1 b d).symm e) (core k b q d (branch h T) e) A' C' := by
  intro d q b
  let P := a'+(HaarFinalParam.degree J':ℝ)+2
  have h₁ : (1:ℝ) ≤ L' := by exact_mod_cast (by omega : 1 ≤ L')
  have h₂ : (0:ℝ) ≤ a' := (Nat.cast_nonneg (power J')).trans ha
  have h₃ : 2 ≤ P := by unfold P; linarith [Nat.cast_nonneg (α:=ℝ) (HaarFinalParam.degree J')]
  have h₄ : 0 < q := repeats_pos h₁ _
  have h₅ : (q:ℝ) ≤ Real.exp (P*L') := repeats_le h₁ (by unfold P; linarith)
  have he := capacity_exp hg hr hL ha hD
  have h₆ := depth_room ha hA hA'
  obtain ⟨e,hU⟩ := calibration k (2^p) (capacity_room 1 hL J') (capacity_two hL J') hk h₄
    (by linarith : 0 < A'+1) h₃ h₁ h₆ he h₅ h T ht
  exact ⟨e,PulseCompact.Program.Expanded.achieve (a:=a') (A:=A') hg hr hL ha hl hD hC hA hA'
    (physical_room (cellOrder k 1 b d).symm e) hU⟩

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Averages
section

/-! Average comparison at the true time for the physical sparse row implementation. -/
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

open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Calibrated estimate Represents)
open PulseGrid (clockDepth clock_bounds)
open HaarTail (capacity)
open HaarFinalParam (power)
open PulseSlot.Variable.Flex (size_pos)
variable {L' D' J' : ℕ} {A' C' a' : ℝ}
universe τ₀

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops PulseCoordinate
open PulseSparseSample (comparison atStep)
open PulseGrid (CoherentBound)
open PulseCompact (clockWord)
open HaarTail (groupedPulse)
open HaarFinalParam (cut)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
set_option maxHeartbeats 2300000

theorem averages (hk : 0 < k) (hm : k ≤ m) (hk₀ : l ≤ k) (hl₀ : l₁ ≤ k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (e : RowMove.Matrix.inside k 1 b c ≤ RowMove.Matrix.extent k 1 b q₀ c N)
    (ha : estimate.{τ₀} c hg hr hrb hb (physical_room (cellOrder k 1 b c).symm e)
      (core k b q₀ c F e) A' C')
    {ι' : Type τ₀} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : ι' → States l l₁ (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' J') (Real.exp (-(C'*cut L' J'*L'))))
    (hh : j ≤ HaarFinalParam.cap L' J') (hk' : l ≤ 2^p*1*1) (hl' : l₁ ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < j, |time i| ≤ HaarFinalParam.duration L' J')
    (sample : ℝ) (hs : Represents c sample (time j)) :
    let v := atStep dual dist x y time j
    let op := chosen 1 (chosen_count hg) dual (y j)
    let T := groupedPulse l l₁ op b (time j)
    let f := refBound hk hm hk₀ b q₀ c N
    let g := refBound hk hm hl₀ b q₀ c N
    let U := reference m k b q₀ c F
    CoherentBound (fun i z => comparison (m:=referenceSize k m) (B:=b^2) (κ:=2*c) (τ:=ticks c)
      (k:=l) (l:=l₁) p k f g U U dual (y j) (clockWord (ticks c) sample) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A'*L'))) := by
  intro v op T f g U
  have hw := physical_room (cellOrder k 1 b c).symm e
  have hf := matched_all hk hm hk₀ hb F e hw
  have hv := matched_all hk hm hl₀ hb F e hw
  exact PulseSlot.Playback.expanded_reference (size_pos k m) hk₀ hl₀ hg hr hrb hb hw
    (core k b q₀ c F e) ha f g U U hf.1 hf.2 hv.1 hv.2
    dual dist x y time hd hh hk' hl' hx ht sample hs

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Protocol
section

/-! Time error for the two row kernels with the concrete guarded recursive call. -/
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

open Dispatch.Coordinate.Inline (Valid)
open PulseCompact.Program.Expanded (Calibrated estimate Represents)
open PulseGrid (clockDepth clock_bounds)
open HaarTail (capacity)
open HaarFinalParam (power)
open PulseSlot.Variable.Flex (size_pos)
variable {L' D' J' : ℕ} {A' C' a' : ℝ}
universe τ₀

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops PulseCoordinate
open PulseSparseSample (comparison atStep)
open PulseGrid (CoherentBound)
open PulseCompact (clockWord)
open HaarTail (groupedPulse)
open HaarFinalParam (cut)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
set_option maxHeartbeats 2300000

theorem protocol (hk : 0 < k)
    (hg : 2^p = Moments.groupCount k (HaarFinalParam.bits L' J' D'))
    (hr : 1 = Moments.groupSize k (HaarFinalParam.bits L' J' D'))
    (hL : 240 ≤ L') (ha : (power J':ℝ) ≤ a')
    (hl : 80*(a'+1)+1 ≤ L') (hD : (D':ℝ) ≤ Real.exp (a'*L'))
    (hC : 128*(a'+1) ≤ C') (hA : 0 < A') (hA' : Real.exp (A'+1+4*(a'+1)) ≤ L')
    (h : Idle.input (capacity 1 L' J') (clockDepth a' A' L' J') ≤ N)
    (T : Circuit N) (ht : Valid (capacity_two hL J' (r:=1)) (clockDepth a' A' L' J') T
      ((2:ℝ)^clockDepth a' A' L' J')⁻¹)
    (hm : k ≤ m) (hk₀ : l ≤ k) (hl₀ : l₁ ≤ k)
    {ι' : Type τ₀} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : ι' → States l l₁ (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L' J') (Real.exp (-(C'*cut L' J'*L'))))
    (hh : j ≤ HaarFinalParam.cap L' J') (hk' : l ≤ 2^p*1*1) (hl' : l₁ ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht' : ∀ i < j, |time i| ≤ HaarFinalParam.duration L' J')
    (sample : ℝ) (hs : Represents (clockDepth a' A' L' J') sample (time j)) :
    let d := clockDepth a' A' L' J'
    let q := repeats L' (HaarFinalParam.degree J')
    let b := capacity 1 L' J'
    let v := atStep dual dist x y time j
    let op := chosen 1 (chosen_count hg) dual (y j)
    let P := groupedPulse l l₁ op b (time j)
    let f := refBound hk hm hk₀ b q d (padding b d N)
    let g := refBound hk hm hl₀ b q d (padding b d N)
    let U := reference m k b q d (branch h T)
    CoherentBound (fun i z => comparison (m:=referenceSize k m) (B:=b^2) (κ:=2*d) (τ:=ticks d)
      (k:=l) (l:=l₁) p k f g U U dual (y j) (clockWord (ticks d) sample) (v i z) (P (v i z)))
      ((2:ℝ)^p * Real.exp (-(A'*L'))) := by
  intro d q b v op P f g U
  obtain ⟨e,he⟩ := scheduled.{τ₀} hk hg hr hL ha hl hD hC hA hA' h T ht
  exact averages hk hm hk₀ hl₀ hg hr (capacity_room 1 hL J') (capacity_two hL J')
    (branch h T) e he dual dist x y time hd hh hk' hl' hx ht' sample hs

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Orientation
section

/-! Both branches use the retained physical clock at its original precision. -/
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

open PulseCompact (clockWord)
open PulseSparseRotate (coordinateStage)
open HaarDynamics (PulseChoice)
open PulseSlot (header)
open PulseCompact.Program.Expanded (Represents)

def layout (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) :
    BasisMap p l l₁ (2*c) m (total (Feed.ports k p) n m k p c d h) :=
  if y.1 then alternate m d h z f g else primary m d h z f g

theorem layout_inj (m d h : ℕ) (z : Bits (n*span c)) (f : PulseSlot.Variable.Frame p 0 k l)
    (g : PulseSlot.Variable.Frame p 0 k l₁) (y : PulseChoice) :
    distinct (layout m d h z f g y) := by
  unfold layout
  split
  · exact alternate_inj _ _ _ _ _ _
  exact primary_inj _ _ _ _ _ _

theorem oriented (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (z : Bits (n*span c)) (dual : Bool) (y : PulseChoice) (sample : ℝ)
    (hs : PulseCompact.clock c sample = sample)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code (header dual y (clockWord c sample)))
    (f : PulseSlot.Variable.Frame p 0 k l) (g : PulseSlot.Variable.Frame p 0 k l₁)
    {x w : Vec p l l₁ (2*c)} (hx : Small r x) (hr : r+k ≤ m) (hw : Small m w) :
    let d := padding b c N
    let E := layout m (b^2) (trail m k b q₀ c d) z f g y
    let U := sparse (Feed.ports k p) k p b q₀ c (hk.trans_le hm) i h T
    let A := reference m k b q₀ c (branch h T)
    ‖run U (encode E x) - encode E w‖ =
      gap (coordinateStage p k (refBound hk hm f.le b q₀ c d)
        (refBound hk hm g.le b q₀ c d) A A dual y (clockWord (ticks c) sample)) x w := by
  intro d E U A
  have hl := ClockLift.header_clock dual y c sample
  rw [hs] at hl
  unfold E layout coordinateStage
  split
  · rw [← hl]
    exact alternate_gap hk hb hq hc hm i h T z _ hz f g hx hr hw
  rw [← hl]
  exact primary_gap hk hb hq hc hm i h T z _ hz f g hx hr hw

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave
section

/-! Separating the coherent matrix payload from the opened keys, without imposing any conditions on its entries. -/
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

abbrev SlotMap (m c : ℕ) := Fin m → Word (4*(2*c))
def payload (D : SlotMap m c) := fun j => Connect.planes (D j)

theorem payload_inj : Function.Injective (payload (m:=m) (c:=c)) :=
  fun _ _ h => funext fun j => Connect.planes_inj (congrFun h j)

def sorted (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k)
    (D : SlotMap m c) :=
  Window.input h d (keys δ) (source δ.data.1) (withPort v z (payload D))

def sample (b q N : ℕ) (a : Header c) (δ : State p (4*(2*c)) m k) (D : SlotMap m c) :=
  Coherent.rows (Nat.le_refl k) b q N (keys δ) (source δ.data.1) (lift a) (payload D)

def rowEmbed (b q N : ℕ) (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (δ : State p (4*(2*c)) m k) (D : SlotMap m c) (J : Space (m*Dispatch.frame k m k 0 b q c N)) :=
  Coherent.flag k b q c N (keys δ) (source δ.data.1) (Coherent.carried v z a (payload D)) J

theorem measured (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (δ : State p (4*(2*c)) m k) (D : SlotMap m c) :
    let U := engine s k p b q c hm i F
    let E := inspectStage s k p b q c N hm i
    let x := sorted (b^2) (trail m k b q c N) v z δ D
    let t := sample b q N a δ D
    let T := rowEmbed b q N v z a δ D
    run E x = T t ∧ run E (run U x) = T (run (batch m k b q c F) t) := by
  exact Coherent.actual (w:=0) (p:=p+1) (g:=m) (k:=k) (K:=k) (c:=c)
    (s:=ClockLift.Active.offset s n m 1 c) (Nat.le_refl k) b q (fan s 1 c hm i) F (keys δ)
    (ActiveKeys.unique (PulseRoute.slots_unique (sheet δ))) (source δ.data.1)
    (Coherent.carried v z a (payload D)) (lift a) (payload D) (withPort v z (payload D))
    (Coherent.receipt hm i v z a hz (payload D))

def recorded (b : ℕ) (x : State p (4*(2*c)) m k) :=
  (PulseRoute.bank (b^2) (keys x) (source x.data.1)).1

theorem diagonal (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (D E : SlotMap m c) :
    let L := trail m k b q c N
    ⟪sorted (b^2) L v z x D,run (engine s k p b q c hm i F) (sorted (b^2) L w z y E)⟫_ℂ =
      if recorded b x = recorded b y then
        if v = w ∧ D = E then ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y E)⟫_ℂ
          else 0
      else 0 := by
  intro L
  rw [← (run (inspectStage s k p b q c N hm i)).inner_map_map,
      (measured b q hm i F v z a hz x D).1,(measured b q hm i F w z a hz y E).2]
  unfold rowEmbed recorded
  refine (flags k b q c N (keys x) (keys y) (source x.data.1) (source y.data.1)
    (Coherent.carried v z a (payload D)) (Coherent.carried w z a (payload E)) (sample b q N a x D)
    (run (batch m k b q c F) (sample b q N a y E))).trans ?_
  simp only [Coherent.carried_eq,payload_inj.eq_iff]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Rows
section

/-! Tensor factorization of each diagonal entry at arbitrary grid data. -/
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

abbrev Point (c : ℕ) := Word (4*(2*c))

def component (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (u : Point c) : Space (widthAt m k b q c N) :=
  ket (Dispatch.fields k b q N (keys x) (source x.data.1) (lift a) (fun _ => Connect.planes u) j)

def input (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c) :
    Line m k b c :=
  (PulseSparsePlace.signal (lift a) u,(line b a x j).2)

theorem restored_at (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (u : Point c) :
    restoredRow k k m 0 b q c N (component b q N a x j u) =
      ReachPad (fit k k m 0 b q c N) (ket (code (input b a x j u))) := by
  rw [restoredRow,component,Dispatch.fields,portBits,Dispatch.restored]
  rfl

theorem rows (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (D : SlotMap m c) :
    sample b q N a x D =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N)) (fun j => component b q N a x j (D j)) :=
  Dispatch.rows_applied (Nat.le_refl k) b q N (keys x)
    (ActiveKeys.unique (PulseRoute.slots_unique (sheet x))) (source x.data.1) (lift a) (payload D)

theorem parallel (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x : State p (4*(2*c)) m k) (D : SlotMap m c) :
    run (batch m k b q c F) (sample b q N a x D) =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N))
        (fun j => run (worker m k b q c F) (component b q N a x j (D j))) := by
  rw [rows]
  exact PulseAddress.Bank.run_bank (fun _ : Fin m => worker m k b q c F) _

def factor (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) (u : Point c) :=
  ⟪component b q N a x j u,run (worker m k b q c F) (component b q N a y j u)⟫_ℂ

theorem product (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (D : SlotMap m c) :
    ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y D)⟫_ℂ =
      ∏ j, factor b q F a x y j (D j) := by
  rw [parallel,rows]
  exact Dispatch.tensor_product _ _

theorem entry (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) (u : Point c) :
    factor b q F a x y j u = PulseSparseBridge.entry
      (fit k k m 0 b q c N) (localRun m k b q c F) (input b a y j u) (input b a x j u) := by
  unfold factor
  rw [← (restoredRow k k m 0 b q c N).inner_map_map,physical,restored_at,restored_at]
  rfl

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Product
section

/-! The product of row sums is the coherent coefficient, with the true retained spectator and clock registers. -/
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

abbrev Array (m c : ℕ) := Fin m → Point c → ℂ
def amplitudes (R : Array m c) (D : SlotMap m c) := ∏ j, R j (D j)

def superpose (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k)
    (R : Array m c) :=
  ∑ D, amplitudes R D • sorted d h v z x D

def mixed (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (R S : Array m c) (j : Fin m) :=
  ∑ u, (starRingEnd ℂ) (R j u) * (S j u * factor b q F a x y j u)

theorem distribute (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (R S : Array m c) :
    ∏ j, mixed b q F a x y R S j =
      ∑ D, (starRingEnd ℂ) (amplitudes R D) *
        (amplitudes S D * ⟪sample b q N a x D,run (batch m k b q c F) (sample b q N a y D)⟫_ℂ) := by
  unfold mixed
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,product,amplitudes,amplitudes,map_prod]

theorem coefficient (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (R S : Array m c) :
    let L := trail m k b q c N
    ⟪superpose (b^2) L v z x R,run (engine s k p b q c hm i F) (superpose (b^2) L w z y S)⟫_ℂ =
      if recorded b x = recorded b y ∧ v = w then ∏ j, mixed b q F a x y R S j else 0 := by
  intro L
  rw [superpose,superpose,map_sum,sum_inner,distribute]
  by_cases he : recorded b x = recorded b y ∧ v = w
  · rw [if_pos he]
    apply Finset.sum_congr rfl
    intro D _
    rw [inner_smul_left,inner_sum,Finset.sum_eq_single D]
    · rw [map_smul,inner_smul_right,diagonal b q hm i F v w z a hz x y D D,if_pos he.1,if_pos ⟨he.2,rfl⟩]
    · intro E _ hE
      rw [map_smul,inner_smul_right,diagonal b q hm i F v w z a hz x y D E,if_pos he.1,
        if_neg (fun h => hE h.2.symm),mul_zero]
    simp
  rw [if_neg he]
  apply Finset.sum_eq_zero
  intro D _
  rw [inner_smul_left,inner_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun E _ => ?_)
  rw [map_smul,inner_smul_right,diagonal b q hm i F v w z a hz x y D E]
  by_cases h₁ : recorded b x = recorded b y
  · rw [if_pos h₁,if_neg (fun h => he ⟨h₁,h.1⟩),mul_zero]
  rw [if_neg h₁,mul_zero]

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Park
section

/-! All unrequested rows are exact identities on every matrix word. -/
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
open FourierSchur.DigitalPulse.Edge.Series.Tests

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

theorem parked (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (ht : run D₁ (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (tensorCount c) ≤ N) (hf : Controls D₁ F)
    (hj : PulseRoute.slots (sheet x) j = none) :
    run (worker m k b q₀ c F) (component b q₀ N a x j u) = component b q₀ N a x j u := by
  let R := fun _ : Fin m => (((true,lift a),Connect.planes u) : Arithmetic.Input (2^0) (2*c) (ticks c))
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
    (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) (u : Point c)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hj : PulseRoute.slots (sheet x) j = none) :
    let v := component b q₀ (padding b c N) a x j u
    run (worker m k b q₀ c (branch h T)) v = v :=
  parked a x j u hk hb hq hc (Idle.trigger_blank h T)
    (((h.trans (Nat.le_add_right N N)).trans (Idle.fits _ _)).trans (Nat.le_add_right _ _))
    (Echo.Local.controls _) hj

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Quiet
section

/-! Integrating either Fourier branch over an idle slot recovers the Kronecker delta. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

theorem parked_equal (b q N : ℕ) (a : Header c) (x y : State p (4*(2*c)) m k)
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
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (he : keys x = keys y)
    (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) (u : Point c) :
    factor b q₀ (branch h T) a x y j u = 1 := by
  unfold factor
  rw [← parked_equal _ _ _ a x y he j hj,dormant h T a x j u hk hb hq hc hj,component,
    Dispatch.ket_product,if_pos rfl]

def values (x : State p (4*(2*c)) m k) (j : Fin m) := ((opened (sheet x)).2.1 j).2

def array (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x : State p (4*(2*c)) m k) :
    Array m c := fun j => amp P r (values x j)

theorem quiet (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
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

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Blend
section

/-! Factoring a coherent sum over all oscillator labels into the requested local amplitudes. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

def blend (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x y : Modes p (4*(2*c)))
    (u v : Source p 0 l) (j : Word p) : ℂ :=
  ∑ t, conj (amp P r (x j) t) * (amp P r (y j) t * query m k b q F a (fun _ => t) u v j)

def compatible (B k : ℕ) (x y : Modes p (4*(2*c))) (u v : Source p 0 l) : Prop :=
  (∀ j, j ∉ occupied (request k u) → x j = y j) ∧ agrees B k u v

def integrated (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) (x y : Modes p (4*(2*c)))
    (u v : Source p 0 l) : ℂ :=
  ∏ j ∈ occupied (request k u), blend m k b q F a P r x y u v j

theorem guarded_product {ι : Type} [Fintype ι] [DecidableEq ι] (D : Finset ι) (f : ι → ℂ) :
    ∏ j : ι, (if j ∈ D then f j else 1) = ∏ j ∈ D, f j := by
  rw [← Finset.prod_filter]
  simp

theorem selective_product {ι : Type} [Fintype ι] [DecidableEq ι] (D : Finset ι) (f : ι → ℂ)
    (Q : ι → Prop) [DecidablePred Q] :
    ∏ j : ι, (if j ∈ D then f j else if Q j then 1 else 0) =
      if ∀ j, j ∉ D → Q j then ∏ j ∈ D, f j else 0 := by
  split
  next h =>
    rw [← guarded_product D f]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ D
    · rw [if_pos hj,if_pos hj]
    rw [if_neg hj,if_pos (h j hj),if_neg hj]
  next h =>
    push Not at h
    obtain ⟨j,hj,hq⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj,if_neg hq])

theorem blended (m k b q : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header c) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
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

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Rotate
section

/-! The integrated coefficients are precisely the conjugated transfer kernel, even with a shared work area. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

theorem rotated_kernel (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header c) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (x y : Modes p (4*(2*c))) (u v : Source p 0 l) :
    let f := refBound hk hm hl b q c (padding b c N)
    let V := reference m k b q c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    rowKernel k f (rotated f W V) (lift a) y x v u =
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

theorem live_at (b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (j : Fin m) (i : Word p) (hj : PulseRoute.slots (sheet x) j = some i)
    (hj' : PulseRoute.slots (sheet y) j = some i) (t : Point c) :
    factor b q F a x y j t = query m k b q F a (fun _ => t) u v i := by
  rw [entry,input,input,live_line b a x f u hx j i hj,live_line b a y f v hy j i hj']
  rfl

theorem active (b q : ℕ) (F : Circuit (N+1)) (a : Header c)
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

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Tags
section

/-! Controls and visible keys on two different occupation words. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

def tags (x y : State p (4*(2*c)) m k) := labels x = labels y ∧ blocked (sheet x) = blocked (sheet y)

theorem stable {x y : State p (4*(2*c)) m k} (he : tags x y)
    (hq : (sheet x).q = (sheet y).q) :
    PulseRoute.slots (sheet x) = PulseRoute.slots (sheet y) := by
  have hg : PulseSparse.keys (opened (sheet x)).2.1 = PulseSparse.keys (opened (sheet y)).2.1 := he.1
  funext j
  have hj : ((opened (sheet x)).2.1 j).1 = ((opened (sheet y)).2.1 j).1 := congrFun hg j
  simp only [PulseRoute.slots,PulseSparse.selected,PulseSparse.hits,hq,hg,hj,he.2]
  rfl

theorem recorded_iff (b : ℕ) (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (he : tags x y) (hz : blocked (sheet x) = false) :
    recorded b x = recorded b y ↔ agrees (b^2) k u v := by
  have ha := active_project _ (PulseRoute.slots_unique (sheet x)) (b^2) f u v
  constructor
  · intro hr
    have hs := stable he (ask_eq b hr)
    have hg : keys x = keys y := congrArg ActiveKeys.list hs
    unfold recorded at hr
    rw [← hg,hx,hy] at hr
    have h₀ := ha.mp hr
    rw [read_saved _ _ f u hx hz,read_saved _ _ f u hx hz] at h₀
    exact h₀
  · intro h₀
    have hq : (sheet x).q = (sheet y).q := by
      change PulseSlot.Variable.Flex.asks x.data.1 = PulseSlot.Variable.Flex.asks y.data.1
      rw [hx,hy,same_asks f u v h₀.1]
    have hg : keys x = keys y := congrArg ActiveKeys.list (stable he hq)
    unfold recorded
    rw [← hg,hx,hy]
    apply ha.mpr
    rw [read_saved _ _ f u hx hz,read_saved _ _ f u hx hz]
    exact h₀

theorem visible_tags {x y : State p (4*(2*c)) m k}
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v) (hz : blocked (sheet y) = false)
    (he : compatible b k x.z y.z u v) :
    tags x y ∧ visible (sheet x) = visible (sheet y) := by
  have hq : (sheet x).q = (sheet y).q := by
    change PulseSlot.Variable.Flex.asks x.data.1 = PulseSlot.Variable.Flex.asks y.data.1
    rw [hx,hy,same_asks f u v he.2.1]
  have ho : ∀ i, i ∉ occupied (sheet y).q → (sheet y).x i = (sheet x).x i := by
    intro i hi
    rw [← hq] at hi
    change i ∉ occupied (PulseSlot.Variable.Flex.asks x.data.1) at hi
    rw [hx,requested] at hi
    exact (he.1 i hi).symm
  obtain ⟨h₀,h₁,_⟩ := PulseRoute.slots_stable hq.symm hz ho
  exact ⟨⟨PulseSparseBridge.opened_keys h₁.symm,h₀.trans hz.symm⟩,h₁.symm⟩

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Outside
section

/-! The physical amplitudes vanish on every incompatible pair of occupation words. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

open PulseSparse (selected selected_iff key key_inj opened_rep visible_ok mem_support)

theorem empty_slot (x : State p (4*(2*c)) m k) (j : Fin m) :
    PulseRoute.slots (sheet x) j = none ↔ selected (sheet x) j = false := by
  simp [PulseRoute.slots]

theorem passive_agree (x y : State p (4*(2*c)) m k) (ht : tags x y)
    (hv : ∀ j, PulseRoute.slots (sheet x) j = none → values x j = values y j)
    (i : Word p) (ho : i ∉ occupied (sheet x).q)
    (j : Fin m) (hj : ((opened (sheet x)).2.1 j).1 = key i) :
    x.z i = y.z i := by
  have hs : selected (sheet x) j = false := by
    by_contra he
    obtain ⟨_,w,hw,hw'⟩ := (selected_iff _ _).mp (Bool.eq_true_of_not_eq_false he)
    exact ho (key_inj (hw'.symm.trans hj) ▸ hw)
  have hj' : ((opened (sheet y)).2.1 j).1 = key i := (congrFun ht.1 j).symm.trans hj
  exact ((opened_rep (sheet x)).value j i hj).2.symm.trans
    ((hv j ((empty_slot x j).mpr hs)).trans ((opened_rep (sheet y)).value j i hj').2)

theorem outside (x y : State p (4*(2*c)) m k) (ht : tags x y)
    (hv : ∀ j, PulseRoute.slots (sheet x) j = none → values x j = values y j)
    (i : Word p) (ho : i ∉ occupied (sheet x).q) :
    x.z i = y.z i := by
  by_cases hx : x.z i = 0
  · by_cases hy : y.z i = 0
    · exact hx.trans hy.symm
    obtain ⟨j,hj⟩ := (opened_rep (sheet y)).hit i ((visible_ok _).1 ((mem_support _ _).mpr hy))
    exact passive_agree x y ht hv i ho j ((congrFun ht.1 j).trans (congrArg Prod.fst hj))
  obtain ⟨j,hj⟩ := (opened_rep (sheet x)).hit i ((visible_ok _).1 ((mem_support _ _).mpr hx))
  exact passive_agree x y ht hv i ho j (congrArg Prod.fst hj)

theorem needed (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u v : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (ht : tags x y) (hz : blocked (sheet y) = false) (hr : recorded b x = recorded b y)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (hne : ∏ j, mixed b q₀ (branch h T) a x y (array P r x) (array P r y) j ≠ 0) :
    compatible (b^2) k x.z y.z u v := by
  have hs : keys x = keys y := congrArg ActiveKeys.list (stable ht (ask_eq b hr))
  have hv (j) (hj : PulseRoute.slots (sheet x) j = none) : values x j = values y j := by
    by_contra hn
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      ((quiet hk hb hq hc h T a x y hs j hj P r).trans (if_neg (Ne.symm hn)))
  refine ⟨?_,(recorded_iff b x y f u v hx hy ht (ht.2.trans hz)).mp hr⟩
  intro i hi
  apply outside x y ht hv i
  change i ∉ occupied (PulseSlot.Variable.Flex.asks x.data.1)
  rw [hx,requested]
  exact hi

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Wave Aggregate
section

/-! The actual grouped pulse, in the changed basis, has the sparse rotated kernel including all inactive labels. -/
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

open PulseCompact (gridBits)
open PulseSparseRotate (amp amp_orthogonal)
open PulseSparseBridge (column digitBits)
open PulseSparsePlace (signal)

open PulseSparseRotate (tensor rotated rowKernel_conjugate)
open PulseSparseBridge (rowChange)
open scoped ComplexConjugate

theorem aggregate (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l)
    (u v : Source p 0 l) (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (hz : blocked (sheet y) = false) (P : Circuit (gridBits 1 1 (2*c))) (r : Bool)
    (he : compatible (b^2) k x.z y.z u v) :
    let F := branch h T
    (∏ j, mixed b q₀ F a x y (array P r x) (array P r y) j) =
      integrated m k b q₀ F a P r x.z y.z u v := by
  intro F
  obtain ⟨ht,hv⟩ := visible_tags f u v hx hy hz he
  have hr := (recorded_iff b x y f u v hx hy ht (ht.2.trans hz)).mpr he.2
  have hs := stable ht (ask_eq b hr)
  have hw : occupied (sheet x).q = occupied (request k u) := by
    change occupied (PulseSlot.Variable.Flex.asks x.data.1) = _
    rw [hx,requested]
  unfold integrated
  rw [← hw]
  apply product_slots (sheet x) (ht.2.trans hz)
  · intro j i hj
    exact active b q₀ F a x y f u v hx hy j i hj (by rw [← hs,hj]) P r
  intro j hj
  have hz' := PulseSparseBridge.passive_rows (ht.2.trans hz) hv
    (fun i hi => he.1 i (by rwa [← hw])) j ((empty_slot x j).mp hj)
  have ht' : values y j = values x j := congrArg Prod.snd hz'.symm
  exact (quiet hk hb hq hc h T a x y (congrArg ActiveKeys.list hs) j hj P r).trans (if_pos ht')

theorem transformed (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : k ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet y) = false)
    (P : Circuit (gridBits 1 1 (2*c))) (r : Bool) :
    let d := padding b c N
    let E := fun (v : Bits s) (x : State p (4*(2*c)) m k) =>
      superpose (b^2) (trail m k b q₀ c d) v z x (array P r x)
    let U := engine s k p b q₀ c (hk.trans_le hm) i (branch h T)
    let h₀ := refBound hk hm f.le b q₀ c d
    let V := reference m k b q₀ c (branch h T)
    let W := rowChange l (referenceSize k m) (b^2) (ticks c) P r
    (if tags x y then ⟪E v x,run U (E w y)⟫_ℂ else 0) =
      if v = w then rowKernel k h₀ (rotated h₀ W V) (lift a) y.z x.z t u else 0 := by
  intro d E U h₀ V W
  unfold E U W V h₀
  rw [coefficient b q₀ (hk.trans_le hm) i (branch h T) v w z a hz,rotated_kernel hk hm f.le b q₀ h T]
  by_cases hm' : compatible (b^2) k x.z y.z u t
  · have ht := (visible_tags f u t hx hy he hm').1
    have hr := (recorded_iff b x y f u t hx hy ht (ht.2.trans he)).mpr hm'.2
    rw [if_pos ht,if_pos hm',aggregate hk hb hq hc h T a x y f u t hx hy he P r hm']
    simp only [hr,true_and]
  rw [if_neg hm',ite_self]
  split
  next ht =>
    split
    next hr =>
      by_contra hne
      exact hm' (needed hk hb hq hc h T a x y f u t hx hy ht he hr.1 P r hne)
    rfl
  rfl

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Mirror
section

/-! A unitary change of local encoding that sends any unit vector to the negative of another. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge
open scoped ComplexConjugate InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mirror (a b : E) : E →ₗ[ℂ] E where
  toFun x := x - (⟪a+b,x⟫_ℂ / ⟪a+b,a⟫_ℂ) • (a+b)
  map_add' x y := by rw [inner_add_right,add_div,add_smul]; abel
  map_smul' z x := by
    simp only [RingHom.id_apply,inner_smul_right,smul_sub,smul_smul,mul_div_assoc]

theorem mirror_apply (a b x : E) :
    mirror a b x = x - (⟪a+b,x⟫_ℂ / ⟪a+b,a⟫_ℂ) • (a+b) := rfl

theorem unit_vector {a : E} (h : ‖a‖ = 1) : ⟪a,a⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,h]
  simp

theorem combined {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ⟪a+b,a+b⟫_ℂ = ⟪a+b,a⟫_ℂ + conj ⟪a+b,a⟫_ℂ := by
  rw [inner_conj_symm,inner_add_right]
  simp only [inner_add_right,inner_add_left,unit_vector ha,unit_vector hb]
  ring

theorem mirror_inner {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x y : E) :
    ⟪mirror a b x,mirror a b y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [mirror_apply,mirror_apply]
  by_cases hd : ⟪a+b,a⟫_ℂ = 0
  · simp [hd]
  have hc : conj ⟪a+b,a⟫_ℂ ≠ 0 := (map_ne_zero _).mpr hd
  rw [inner_sub_left,inner_sub_right,inner_smul_right,inner_smul_left,inner_sub_right,
    inner_smul_right,combined ha hb,map_div₀,inner_conj_symm]
  field_simp
  ring

theorem action {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : mirror a b a = -b := by
  rw [mirror_apply]
  by_cases hd : ⟪a+b,a⟫_ℂ = 0
  · have hu := combined ha hb
    rw [hd,map_zero,add_zero] at hu
    have h : a+b = 0 := inner_self_eq_zero.mp hu
    rw [h,smul_zero,sub_zero]
    exact eq_neg_of_add_eq_zero_left h
  rw [div_self hd,one_smul]
  abel

variable [FiniteDimensional ℂ E]

def turn {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : E ≃ₗᵢ[ℂ] E :=
  ((mirror a b).isometryOfInner (mirror_inner ha hb)).toLinearIsometryEquiv rfl

theorem turn_apply {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : E) :
    turn ha hb x = mirror a b x := rfl

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge

end
end

-- Digital Pulse Edge TM Book Mirror Bound
section

/-! Off-diagonal control of the local change of encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge
open scoped ComplexConjugate InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem denominator {a b : E} (ha : ‖a‖ = 1) (hd : ‖b-a‖ ≤ 1) :
    1 ≤ ‖⟪a+b,a⟫_ℂ‖ := by
  have hk : ‖⟪a+b,a⟫_ℂ - 2‖ ≤ 1 := by
    rw [show ⟪a+b,a⟫_ℂ - 2 = ⟪b-a,a⟫_ℂ by rw [inner_add_left,inner_sub_left,unit_vector ha]; ring]
    exact (norm_inner_le_norm _ _).trans (by rw [ha,mul_one];exact hd)
  have hn := norm_sub_norm_le (2:ℂ) ⟪a+b,a⟫_ℂ
  rw [norm_sub_rev,RCLike.norm_ofNat] at hn
  linarith

theorem residual {a b : E} (ha : ‖a‖ = 1) (hd : ‖b-a‖ ≤ 1) (x : E) :
    ‖⟪a,x⟫_ℂ - ⟪a+b,x⟫_ℂ / ⟪a+b,a⟫_ℂ‖ ≤ 2*‖b-a‖*‖x‖ := by
  have he := denominator ha hd
  have hn : ⟪a+b,a⟫_ℂ ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [sub_div' hn]
  have hi : ⟪a,x⟫_ℂ * ⟪a+b,a⟫_ℂ - ⟪a+b,x⟫_ℂ =
      ⟪b-a, ⟪a,x⟫_ℂ • a - x⟫_ℂ := by
    rw [inner_sub_right,inner_smul_right]
    simp only [inner_add_left,inner_sub_left,unit_vector ha]
    ring
  rw [hi,norm_div]
  refine (div_le_self (norm_nonneg _) he).trans ((norm_inner_le_norm _ _).trans ?_)
  have ht : ‖⟪a,x⟫_ℂ • a - x‖ ≤ 2 * ‖x‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,ha,mul_one,two_mul]
    exact add_le_add_left ((norm_inner_le_norm _ _).trans (by rw [ha, one_mul])) _
  exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring)

theorem diagonal {a : E} (ha : ‖a‖ = 1) (x : E) :
    mirror a a x = x - ⟪a,x⟫_ℂ • (a+a) := by
  rw [mirror_apply,inner_add_left,inner_add_left,unit_vector ha]
  have eq : (⟪a,x⟫_ℂ + ⟪a,x⟫_ℂ) / (1+1) = ⟪a,x⟫_ℂ := by ring
  rw [eq]

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge

end
end

-- Digital Pulse Edge TM Book Alignment
section

/-! Near-identity unitary alignment. The bound is independent of the dimension and of all other columns. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge
open scoped ComplexConjugate InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

theorem turn_distance {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : E) :
    ‖turn ha hb x - turn ha ha x‖ ≤ 5*‖b-a‖*‖x‖ := by
  by_cases hd : ‖b-a‖ ≤ 1
  · rw [turn_apply,turn_apply,diagonal ha,mirror_apply]
    have hi : x - (⟪a+b,x⟫_ℂ/⟪a+b,a⟫_ℂ) • (a+b) - (x - ⟪a,x⟫_ℂ • (a+a)) =
        ⟪a,x⟫_ℂ • (a-b) + (⟪a,x⟫_ℂ - ⟪a+b,x⟫_ℂ / ⟪a+b,a⟫_ℂ) • (a+b) := by
      rw [sub_smul,smul_sub]
      simp only [smul_add]
      abel
    rw [hi]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,norm_sub_rev a b]
    have hn : ‖⟪a,x⟫_ℂ‖ ≤ ‖x‖ := (norm_inner_le_norm _ _).trans (by rw [ha,one_mul])
    have ht : ‖a+b‖ ≤ 2 := (norm_add_le _ _).trans (by rw [ha,hb]; norm_num)
    exact (add_le_add (mul_le_mul_of_nonneg_right hn (norm_nonneg (b-a)))
      (mul_le_mul (residual ha hd x) ht (norm_nonneg _) (by positivity))).trans_eq (by ring)
  apply (norm_sub_le _ _).trans
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

def align {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :=
  (turn ha ha).symm.trans (turn ha hb)

theorem align_zero {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    align ha hb a = b := by
  have hc : (turn ha ha).symm a = -a := by
    apply (turn ha ha).symm_apply_eq.mpr
    rw [map_neg,turn_apply,action ha ha,neg_neg]
  rw [align,LinearIsometryEquiv.trans_apply,hc,map_neg,turn_apply,action ha hb,neg_neg]

theorem align_distance {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : E) :
    ‖align ha hb x - x‖ ≤ 5*‖b-a‖*‖x‖ := by
  have h := turn_distance ha hb ((turn ha ha).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] at h
  exact h

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Gauge

end
end

-- Digital Pulse Edge TM Book Axes
section

/-! The four centered transforms commute. The printed row-major order realizes the analytical Fourier convention. -/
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

theorem commute (hκ : 0 < κ) (i j : Axis 1 1) (x : Space (gridBits 1 1 κ)) :
    run (axisCircuit κ i) (run (axisCircuit κ j) x) =
      run (axisCircuit κ j) (run (axisCircuit κ i) x) := by
  by_cases h : i = j
  · rw [h]
  apply PiLp.ext
  intro z
  obtain ⟨z,rfl⟩ := PulseGrid.grid_surj 1 1 κ z
  rw [axis_at hκ,axis_at hκ]
  simp only [axis_at hκ,Function.update_of_ne h,Function.update_of_ne (Ne.symm h),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Function.update_comm h]
  ring

theorem permuted (hκ : 0 < κ) {l r : List (Axis 1 1)} (h : l.Perm r)
    (x : Space (gridBits 1 1 κ)) :
    run (gridSequence κ l) x = run (gridSequence κ r) x := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [gridSequence,gridSequence,run_append,run_append,ih]
  | swap i j t =>
    rw [gridSequence,gridSequence,gridSequence,gridSequence]
    simp only [run_append]
    exact commute hκ _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def shape (κ : ℕ) := GridPrinter.rename (index 1 1) κ
def transform (κ : ℕ) (u : Bool) : Circuit (dim 1 1 * κ) :=
  if u then GridPrinter.bank (dim 1 1) κ else []

theorem transform_run (hκ : 0 < κ) (u : Bool) (x : Space (gridBits 1 1 κ)) :
    run (transform κ u) (transport (shape κ) x) =
      transport (shape κ) (run (PulseSparsePlace.fourier κ u) x) := by
  cases u
  · rfl
  have hp : (GridPrinter.order (index 1 1)).Perm PulseSparsePlace.order := by
    apply List.perm_ext_iff_of_nodup (GridPrinter.order_nodup _)
      (Finset.nodup_toList _ ) |>.mpr
    intro i
    rw [← List.mem_toFinset,GridPrinter.order_full]
    simp [PulseSparsePlace.order]
  refine (GridPrinter.batch_run (index 1 1) (List.finRange _) x).trans ?_
  exact congrArg (transport (shape κ)) (permuted hκ hp x)

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Grid Axis
section

/-! The physical bit order of a vacuum-preparation array is the order of the sparse grid fields. -/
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

abbrev grid (κ : ℕ) := dim 1 1 * κ

theorem grid_width (κ : ℕ) : grid κ = bytes 1 κ :=
  (Dispatch.Coordinate.planeWidth 1 1 κ).trans (Nat.one_mul _)

theorem grid_axis (x : Word (4*κ)) (i : Fin (grid κ)) :
    digitBits x ((shape κ).symm i) =
    code (Connect.planes x) (Binary.Order.axes 1 κ (Fin.cast (grid_width κ) i)) := by
  obtain ⟨z,hz⟩ := PulseGrid.grid_surj 1 1 κ (digitBits x)
  have he : PulseSparsePlace.planes z = Connect.planes x := by
    apply Encoding.inj
    funext j
    obtain ⟨s,rfl⟩ := (PulseSparsePlace.lanes κ).surjective j
    exact (PulseSparsePlace.lane_read z s).trans (congrFun hz s)
  let j := Fin.cast (grid_width κ) i
  have hj : Hot.rows 1 (bytes 1 κ) ⟨0,j⟩ = finCongr (Dispatch.Coordinate.planeWidth 1 1 κ) i := by
    apply Fin.ext
    change j.val + bytes 1 κ * 0 = i.val
    simp [j]
  have ht := congrFun (Dispatch.Coordinate.plane z) (Hot.rows 1 (bytes 1 κ) ⟨0,j⟩)
  have hu : ClockLift.bundle (ClockLift.arrays (ClockLift.samples z)) (Hot.rows 1 (bytes 1 κ) ⟨0,j⟩) =
      ClockLift.arrays (ClockLift.samples z) 0 j :=
    congrFun (congrFun (Equiv.apply_symm_apply (GridTensorCore.read (Hot.rows 1 (bytes 1 κ)))
      (ClockLift.arrays (ClockLift.samples z))) 0) j
  have hh := ht.trans hu
  rw [hj] at hh
  rw [← he,← hz]
  exact hh

end Wave

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
