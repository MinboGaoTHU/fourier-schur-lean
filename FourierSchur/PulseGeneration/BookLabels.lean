import FourierSchur.PulseGeneration.BookGateUniform
import FourierSchur.PulseGeneration.RouteSwitchMass
import FourierSchur.PulseCircuits.FlexMask
import FourierSchur.PulseCircuits.FlexWidth
import FourierSchur.PulseCircuits.FlexLogical

-- Digital Pulse Edge TM Book Labels
section

/-! Read the retained sorted addresses from the physical gap between the two stores. Together with the planes these recover all modes. -/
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

namespace Clock

def labels (x : State p (4*(2*c)) m k) := PulseSparse.keys (opened (sheet x)).2.1
def retained (x : State p (4*(2*c)) m k) :=
  let t := glue (m*(p+1)) (words (labels x)) (glue (m*digits c) (fun _ => false)
    (fun _ => blocked (sheet x)))
  glue (size m p (digits c)) t (fun _ => false)

theorem labels_preserved (x : State p (4*(2*c)) m k) :
    PulseSparse.keys (opened (sheet (prepared x))).2.1 = labels x := by
  funext i
  rw [PulseSparse.keys,opened_eq]
  rfl

theorem left_eq (x : State p (4*(2*c)) m k) :
    left x = GroupFlat.state (Feed.ports k p) (Feed.half m p (digits c))
      (Feed.work m k p (digits c)) (fun _ => false) (fun _ => false) (retained x) := by
  unfold left scene
  simp only [labels_preserved,blocked_eq,spread_zeros]
  rfl

theorem label_eq {x y : State p (4*(2*c)) m k} (h : left x = left y) :
    labels x = labels y := by
  rw [left_eq,left_eq] at h
  apply Dispatch.equal_words
  intro i hi
  have hu : i < size m p (digits c) := by unfold size; omega
  have ht : i < Feed.half m p (digits c) := by unfold Feed.half; omega
  let j : Fin (Feed.half m p (digits c)+1) := ⟨i,by omega⟩
  have he := congrFun h (flatOut (Feed.ports k p+Feed.half m p (digits c))
    (Feed.half m p (digits c)) (Feed.work m k p (digits c)) j)
  rw [GroupFlat.at_end,GroupFlat.at_end] at he
  simp only [j,GroupFlat.get,if_pos ht,retained,glue,if_pos hi,if_pos hu] at he
  exact he

theorem recover {x y : State p (4*(2*c)) m k}
    (hl : left x = left y) (hm : matrix x = matrix y) (hq : (sheet x).q = (sheet y).q) :
    sheet x = sheet y := by
  have hk := label_eq hl
  have ht : (opened (sheet x)).2.1 = (opened (sheet y)).2.1 :=
    funext fun i => Prod.ext (congrFun hk i) (planes_inj (congrFun hm i))
  apply PulseSparse.stored_inj
  apply Prod.ext
  · have he (a : State p (4*(2*c)) m k) :
        PulseSparse.compress (opened (sheet a)).2.1 = (stored (sheet a)).1 :=
      congrArg Prod.fst (PulseSparse.recover (sheet a))
    rw [← he x,← he y,ht]
  exact congrArg codeQ hq

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Invariant
section

/-! Physical equality of the retained controls is exactly equality of the sparse frame, routing history and external bystanders. -/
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

namespace Clock

open PulseSlot.Variable.Physical.Masked.Link (mask_source group_eq)
theorem asked {x y : Initial p 0 k}
    (h : PulseRoute.mask (source x) = PulseRoute.mask (source y)) :
    PulseSlot.Variable.Flex.asks x = PulseSlot.Variable.Flex.asks y := by
  funext i
  have he := congrFun h i
  rw [mask_source,mask_source,group_eq] at he
  change (if x.1 i then some (PulseRoute.mask x.2 i) else none) =
    if y.1 i then some (PulseRoute.mask y.2 i) else none
  rw [he.1,he.2]

theorem ask_eq (b : ℕ) {x y : State p (4*(2*c)) m k}
    (h : (PulseRoute.bank (b^2) (keys x) (source x.data.1)).1 =
         (PulseRoute.bank (b^2) (keys y) (source y.data.1)).1) :
    (sheet x).q = (sheet y).q :=
  asked (funext fun i => by
    have hi := congrArg Prod.fst (congrFun (congrArg Prod.snd h) i)
    exact hi)

theorem left_ref (x : State p (4*(2*c)) m k) (y : State p (4*(2*c)) m k)
    (h : sheet x = sheet y) : left x = left y := by
  rw [left_eq,left_eq]
  unfold retained labels
  rw [h]

theorem same_iff (b : ℕ) (v w : Bits s) (x y : State p (4*(2*c)) m k) :
    same b v w x y ↔ sheet x = sheet y ∧
      (PulseRoute.bank (b^2) (keys x) (source x.data.1)).1 =
      (PulseRoute.bank (b^2) (keys y) (source y.data.1)).1 ∧ v = w := by
  constructor
  · rintro ⟨hl,hp,hv,hm⟩
    exact ⟨recover hl hm (ask_eq b hp),hp,hv⟩
  rintro ⟨h,hp,hv⟩
  exact ⟨left_ref x y h,hp,hv,by unfold matrix;rw [h]⟩

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Projection
section

/-! Erase masked and spare coordinates from the overlap test and recover exactly the original-alphabet routing condition. -/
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

theorem active_project (a : Requests p m) (ha : PulseRoute.Unique a) (B : ℕ)
    (e : PulseSlot.Variable.Frame p 0 k l) (x y : Source p 0 l) :
    (PulseRoute.bank B (ActiveKeys.list a) (source (e.fill x))).1 =
      (PulseRoute.bank B (ActiveKeys.list a) (source (e.fill y))).1 ↔
      mask x = mask y ∧ spill B a x = spill B a y := by
  rw [header_iff _ _ ha]
  let q := PulseSlot.Variable.slots a
  have h : (PulseRoute.bank B q (separate (e.fill x)).2).1 =
      (PulseRoute.bank B q (separate (e.fill y)).2).1 ↔
      mask x = mask y ∧ spill B a x = spill B a y := by
    rw [header_eq,masks,spills e x y ha]
  have h₁ := congrArg Prod.fst (kept e x y)
  have h₂ := congrArg Prod.snd (kept e x y)
  exact ⟨fun u => h.mp u.1,fun t => ⟨h.mpr t,h₁,h₂⟩⟩

theorem project (b : ℕ) (v w : Bits s) (x y : State p (4*(2*c)) m k)
    (e : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = e.fill u) (hy : y.data.1 = e.fill t) :
    same b v w x y ↔
      x.z = y.z ∧ v = w ∧ mask u = mask t ∧
        spill (b^2) (PulseRoute.slots (sheet x)) u = spill (b^2) (PulseRoute.slots (sheet x)) t := by
  rw [same_iff]
  have h := active_project _ (PulseRoute.slots_unique (sheet x)) (b^2) e u t
  constructor
  · rintro ⟨hs,hb,hv⟩
    have he : keys x = keys y := by unfold keys;rw [hs]
    rw [← he,hx,hy] at hb
    exact ⟨congrArg PulseSparse.Frame.x hs,hv,h.mp hb⟩
  rintro ⟨hz,hv,hm,ht⟩
  have hs : sheet x = sheet y := by
    unfold sheet
    simp only [hx,hy,hz,same_asks e u t hm]
  have he : keys x = keys y := by unfold keys;rw [hs]
  refine ⟨hs,?_,hv⟩
  rw [← he,hx,hy]
  exact h.mpr ⟨hm,ht⟩

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Recursive
section

/-! An actual matrix solver is plugged into the emitted cell. The trace also counts its backwards calls. -/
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

abbrev device (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (T : Circuit N) :=
  pulse s k p b q c hm i (trigger T)

theorem installed (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (T : Circuit N) :
    let U := device s k p b q c hm i T
    Trace (trigger T) U (m*q) ∧ Trace (dagger (trigger T)) (dagger U) (m*q) :=
  calls _ _ _ _ _ _ hm i _

variable {B₁ Q₁ J₁ : ℕ → ℕ}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
include hs hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf

theorem device_issued :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (J₁ z+J₁ z)
    let U₁ := fun z => device (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (F₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) :=
  pulse_issued hs hn hm hk hp hb hq hc (fadd hj hj) hm₁ hq₁ hi (Echo.Local.uniform_trigger hf)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fees
section

/-! An exact gate count decomposed into the NAND tables, retained clocks, routing, and m*q controlled calls. -/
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

def ordinary (m k p b q c : ℕ) :=
  Dispatch.charge k m k (p+1) 0 b q c + 2*(m*(span c+digits c)) +
    2*(Feed.circuit m k p (digits c)).length

theorem engine_length (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    (engine s k p b q c hm i F).length =
      Dispatch.charge k m k (p+1) 0 b q c + 2*(m*(span c+digits c)) + m*q*F.length := by
  unfold engine Coherent.stage Dispatch.charge
  rw [Window.count_gates,ClockLift.Cell.price,fan,ClockLift.board,ClockLift.length,Fan.cost]
  simp only [List.length_nil,Nat.zero_add,Nat.mul_add,Dispatch.face,digits,pow_zero]
  omega

theorem pulse_length (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    (pulse s k p b q c hm i F).length = ordinary m k p b q c + m*q*F.length := by
  rw [pulse,gates,engine_length,ordinary]
  omega

theorem device_length (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (T : Circuit N) :
    let V := device s k p b q c hm i T
    let x := ordinary m k p b q c
    let y := m*q*T.length
    V.length = x + m*q*(trigger T).length ∧
      x+16*y ≤ V.length ∧ V.length ≤ x+30*y ∧ (dagger V).length = V.length := by
  intro V x y
  have he : V.length = x + m*q*(trigger T).length := pulse_length _ _ _ _ _ _ hm i _
  refine ⟨he,?_,?_,dagger_cost V⟩
  · rw [he,Nat.mul_left_comm 16]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Echo.Local.trigger_bound T).1) _
  · rw [he,Nat.mul_left_comm 30]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Echo.Local.trigger_bound T).2) _

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Budget
section

/-! One polynomial in record width bounds the non-recursive part of the sparse step. -/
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

open Dispatch.Coordinate.Inline.Rates
open PulseGrid (loadAllowance shiftAllowance)
variable {R₁ : ℕ}

def toll {X : Type} [CommSemiring X] (R : X) :=
  routing R + 2*(R+R) + 2*Feed.toll R

def ledger : Polynomial ℕ := toll Polynomial.X
theorem ledger_eval (R : ℕ) : ledger.eval R = toll R := by
  unfold ledger toll Feed.toll routing scratchRate signals localCost indexRate Dispatch.Coordinate.Inline.Rates.lookup
    Dispatch.Coordinate.Inline.Rates.scan sorter loadAllowance PulseGrid.wordAllowance shiftAllowance
  simp [signals]

theorem ordinary_le (hm : 0 < m) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁) (h₂ : widthN (k+m*b^2) ≤ R₁)
    (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁) (hd : digits c ≤ R₁) (hs : span c ≤ R₁) :
    ordinary m k p b q₀ c ≤ (k+m*b^2)*toll R₁ := by
  have hw : m+k ≤ k+m*b^2 := by
    have ht₀ := Nat.le_mul_of_pos_right m (pow_pos (by omega : 0 < b) 2)
    omega
  have hn : 0 < k+m*b^2 := by omega
  have h₃ := Feed.charge hn hw ((width_mono hw).trans h₂) (by omega : p+1 ≤ R₁) hd
  have h₄ := (Dispatch.Ma.routeBounded k m k (p+1) (by simpa : 2*2^0 ≤ b) hq hc).trans
    (Dispatch.Coordinate.Inline.Rates.route hm (by omega) (by omega) h₁ h₂ hp (by omega) ht)
  have h₅ := Nat.mul_le_mul (by omega : m ≤ k+m*b^2) (Nat.add_le_add hs hd)
  refine (Nat.add_le_add (Nat.add_le_add h₄ (Nat.mul_le_mul_left 2 h₅))
    (Nat.mul_le_mul_left 2 h₃)).trans_eq ?_
  unfold toll
  ring

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Explicit
section

/-! A complete binary gate-list printer using the supplied in-place matrix expansion. No external circuit is passed. -/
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

abbrev built (s k p q c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (i : Fin n) :=
  device s k p b q c hm i (Deploy.table hb c)

variable {B₁ Q₁ : ℕ → ℕ}
variable {I₁ : ∀ z, Fin (N₀ z)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val))
include hs hn hm hk hp hb hq hc hm₁ hq₁ hi

theorem built_issued (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let T := fun z => Deploy.wires (hb₁ z) (C z)
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (T z+T z)
    let U₁ := fun z => built (S₀ z) (K z) (P z) (Q₁ z) (C z) (hb₁ z) (hm₁ z) (I₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by
  obtain ⟨ht,hu,_⟩ := Deploy.raw_uniform hb₁ hb hc
  exact device_issued hs hn hm hk hp hb hq hc ht hm₁ hq₁ hi hu

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Rows
section

/-! Physical decomposition into fixed-width cells with both the word and the matrix taken from the expanded table. -/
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

abbrev widthAt (m k b q c N : ℕ) := Dispatch.frame k m k 0 b q c N

def component (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) :
    Space (widthAt m k b q c N) :=
  ket (Dispatch.fields k b q N (keys x) (source x.data.1) (lift a) (matrix x) j)

theorem decompose (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) :
    sample b q N a x =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N)) (component b q N a x) :=
  Dispatch.rows_applied (Nat.le_refl k) b q N (keys x)
    (ActiveKeys.unique (PulseRoute.slots_unique (sheet x))) (source x.data.1) (lift a) (matrix x)

def worker (m k b q c : ℕ) (F : Circuit (N+1)) : Circuit (widthAt m k b q c N) :=
  Dispatch.physicalRow k k m 0 b q c F

theorem parallel (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x : State p (4*(2*c)) m k) :
    run (batch m k b q c F) (sample b q N a x) =
      GridTensorCore.state (Hot.rows m (widthAt m k b q c N))
        (fun j => run (worker m k b q c F) (component b q N a x j)) := by
  rw [decompose]
  exact PulseAddress.Bank.run_bank (fun _ : Fin m => worker m k b q c F) _

def factor (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) :=
  ⟪component b q N a x j,run (worker m k b q c F) (component b q N a y j)⟫_ℂ

theorem product (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k) :
    ⟪sample b q N a x,run (batch m k b q c F) (sample b q N a y)⟫_ℂ =
      ∏ j, factor b q F a x y j := by
  rw [parallel,decompose]
  exact Dispatch.tensor_product _ _

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle
section

/-! A reversible prefix-zero test. The diagnostic bit is the second temporary wire of the compiled NAND expression. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

def check (n : ℕ) := someOf n (fun i => bit i)
theorem safe (h : n ≤ N) : Good N (check n) :=
  Good.someOf (fun _ hi => atom (hi.trans_le h)) (fun _ _ => rfl)

abbrev bytes (n N : ℕ) := flatWidth N 0 (check n).cost
theorem cost (n : ℕ) : (check n).cost = 1+5*n+1 := rfl
abbrev fits (n N : ℕ) : N ≤ bytes n N := Nat.le_add_right _ _
theorem room (n N : ℕ) : N+1+1 ≤ bytes n N := by
  unfold bytes flatWidth scratchSize
  omega

def detect (h : n ≤ N) : Circuit (bytes n N) := gate (safe h)
def flag (n : ℕ) (b : Bool) : Space N →ₗᵢ[ℂ] Space (bytes n N) :=
  (ReachPad (room n N)).comp ((slot (flat (N+1) 1) (fun _ => b)).comp
    (slot (flat N 1) (zeros _)))

theorem enabled (h : n ≤ N) (x : Bits n) :
    (check n).test (Packed.read (fun i : Fin N => if hi : i.val < n then x ⟨i,hi⟩ else false)) = true ↔
      x ≠ zeros n := by
  rw [check,some_test]
  constructor
  · rintro ⟨i,hi,he⟩ rfl
    have hi' : i < N := hi.trans_le h
    simp [bit,Packed.read,hi',zeros] at he
  intro hx
  by_contra he
  push Not at he
  refine hx (funext fun i => ?_)
  have ht := he i.val i.isLt
  have hi' := i.isLt.trans_le h
  simpa [bit,Packed.read,hi',i.isLt,zeros] using ht

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Action
section

/-! Exact action of the comparator, with the physical position of its flag verified. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

theorem flag_ket (n : ℕ) (b : Bool) (x : Bits N) :
    flag n b (ket x) = ket (join x (label (check n).cost b)) := by
  change ReachPad (room n N) (slot (flat (N+1) 1) (fun _ => b) (slot (flat N 1) (zeros 1) (ket x))) = _
  rw [slot_ket,slot_ket,ReachPad_ket]
  congr 1
  apply bits_ext
  · intro i
    rw [join_left,dif_pos (show (NandCompiler.left N (1+scratchSize 0 (check n).cost) i).val < N+1+1 from (i.isLt.trans_le (by omega)))]
    change join (join x (zeros 1)) (fun _ : Fin 1 => b) (NandCompiler.left (N+1) 1 (NandCompiler.left N 1 i)) = x i
    rw [join_left,join_left]
  intro j
  rw [join_right]
  change (if h : N+j.val < N+1+1 then _ else _) = _
  by_cases hj : j.val = 1
  · have he : j = tailBit (check n).cost := Fin.ext hj
    rw [he,Series.Tests.label,Function.update_self,dif_pos (by unfold tailBit; simp)]
    change join (join x (zeros 1)) (fun _ : Fin 1 => b) (right (N+1) 1 0) = b
    rw [join_right]
  rw [Series.Tests.label,Function.update_of_ne (fun he => hj (congrArg Fin.val he))]
  split
  · have he : j = 0 := Fin.ext (by change j.val = 0; omega)
    subst j
    change join (join x (zeros 1)) (fun _ : Fin 1 => b) (NandCompiler.left (N+1) 1 (right N 1 0)) = false
    rw [join_left,join_right]
    rfl
  rfl

theorem run_detect (h : n ≤ N) (x : Bits n) :
    run (detect h) (ReachPad (h.trans (fits n N)) (ket x)) =
      flag n (decide (x ≠ zeros n)) (ReachPad h (ket x)) := by
  rw [← ReachPad_comp h (fits n N),ReachPad_ket,detect]
  unfold fits
  rw [ReachPad_add,NandCompiler.clean_ket,gate_blank _ (Packed.read _) _ (fun i => (Packed.read_index _ i).symm),flag_ket]
  have he := enabled h x
  rw [Bool.eq_iff_iff.mpr (he.trans (decide_eq_true_iff).symm)]

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Gate
section

/-! A single existing controlled row call makes the extended program exactly inert on the all-zero input. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

def insert (n : ℕ) (F : Circuit (N+1)) :=
  widen (room n N) (Guard.embedded (flat N 1) F)

def around (h : n ≤ N) (F : Circuit (N+1)) : Circuit (bytes n N) :=
  detect h ++ insert n F ++ dagger (detect h)

theorem toggle (hf : Controls D₁ F) (v : Bits 1) (x : Space N) :
    run F (slot (flat N 1) v x) =
      slot (flat N 1) v (if v 0 then run D₁ x else x) := by
  apply (Model.split (flat N 1)).injective
  apply PiLp.ext
  intro u
  rw [hf,ShuffleLift.slot_block,ShuffleLift.slot_block]
  by_cases he : u = v
  · subst u; simp
  · simp [he]

theorem selected (hf : Controls D₁ F) (n : ℕ) (x : Space N) (b : Bool) :
    run (insert n F) (flag n b x) =
      flag n b (if b then run D₁ x else x) := by
  change run (widen _ _) (ReachPad (room n N)
    (slot (flat (N+1) 1) (fun _ => b) (slot (flat N 1) (zeros _) x))) =
      ReachPad (room n N) (slot (flat (N+1) 1) (fun _ => b)
        (slot (flat N 1) (zeros _) (if b then run D₁ x else x)))
  rw [widen_run,toggle (Guard.embed_controls (flat N 1) hf),slot_run]
  cases b <;> rfl

theorem blank (h : n ≤ N) (hf : Controls D₁ F) :
    run (around h F) (ket (zeros _)) = ket (zeros _) := by
  rw [← Echo.pad_zero (h.trans (fits n N)),around,run_append,run_append,run_dagger,
    LinearIsometryEquiv.symm_apply_eq,run_detect,selected hf]
  simp

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Linear
section

/-! Separating the zero ray from the joint input preserves coherent references, including arbitrary superpositions of lengths. -/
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

namespace Idle
open FourierSchur.DigitalPulse.Edge.Series.Tests

open NandCompiler (separate)
open SmallUniform (widen widen_run widen_length)

open PulseSparsePlace (Controls)
variable {F : Circuit (N+1)} {D₁ : Circuit N}

def tail (x : Space n) := x - x (zeros n) • ket (zeros n)

theorem tail_zero (x : Space n) : tail x (zeros n) = 0 := by
  simp [tail,ket]

theorem positive (h : n ≤ N) (x : Space n) (hx : x (zeros n) = 0) :
    run (detect h) (ReachPad (h.trans (fits n N)) x) =
      flag n true (ReachPad h x) := by
  conv_lhs => rw [← NandCompiler.expand x]
  conv_rhs => rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,run_detect]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = zeros n
  · rw [hi,hx,zero_smul,zero_smul]
  simp [hi]

theorem positive_error (h : n ≤ N) (hf : Controls D₁ F) (x y : Space n)
    (hx : x (zeros n) = 0) (hy : y (zeros n) = 0) :
    let u := h.trans (fits n N)
    ‖run (around h F) (ReachPad u x) - ReachPad u y‖ =
      ‖run D₁ (ReachPad h x) - ReachPad h y‖ := by
  intro u
  unfold u around
  rw [run_append,run_append,run_dagger,← (run (detect h)).norm_map (_ - _),
    map_sub,LinearIsometryEquiv.apply_symm_apply,positive h x hx,positive h y hy,selected hf,
    if_pos rfl,← map_sub,LinearIsometry.norm_map]

theorem error (h : n ≤ N) (hf : Controls D₁ F) (x y : Space n)
    (he : x (zeros n) = y (zeros n)) (hx : ‖x‖ = 1) {δ : ℝ}
    (ha : ‖run D₁ (ReachPad h x) - ReachPad h y‖ ≤ δ)
    (hb : ‖run D₁ (ket (zeros N)) - ket (zeros N)‖ ≤ δ) :
    let u := h.trans (fits n N)
    ‖run (around h F) (ReachPad u x) - ReachPad u y‖ ≤ 2*δ := by
  intro u
  have h₀ := positive_error h hf (tail x) (tail y) (tail_zero x) (tail_zero y)
  dsimp only at h₀
  have hz : ‖x (zeros n)‖ ≤ 1 := by
    rw [← ExactThree.ket_inner]
    exact (norm_inner_le_norm _ _).trans_eq (by simp [hx,ExactThree.ket])
  unfold tail at h₀
  simp only [map_sub,map_smul,Echo.pad_zero,blank h hf,← he] at h₀
  rw [sub_sub_sub_cancel_right] at h₀
  refine h₀.trans_le ?_
  rw [sub_sub_sub_comm,← smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,two_mul]
  exact add_le_add ha ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hb)

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Ray
section

/-! The target preserves the amplitude of the all-zero address of the full tensor register. -/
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

namespace Idle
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

theorem vacuum (hb : 2 ≤ b) (x : TensorCall.Input l b p j) :
    exactInput hb x (zeros _) = exactOutput hb x (zeros _) := by
  let _ : NeZero b := ⟨by omega⟩
  have ht : target j (0 : Block b p) = 1 := by
    rw [target,Echo.zero_decode,smul_zero,NormedSpace.exp_zero]
  let e := GridFlagAux.turn (flat (BitCircuit.width (Block b p)) (TensorCall.InputWidth l b))
  have hz : ket (zeros (BitCircuit.width (Block b p) + TensorCall.InputWidth l b)) =
      slot e (code (0 : Block b p)) (ket (zeros _)) := by
    rw [slot_ket,Echo.zero_matrix,GridFlagAux.pack_zero]
  have hx : TensorCall.transform (target j) x.val (0 : Block b p) = x.val 0 := by
    funext k
    rw [TensorCall.transform,ht,HighestWeight.tensor_one]
  rw [← ExactThree.ket_inner,← ExactThree.ket_inner]
  change ⟪ket (zeros _),exactInput hb x⟫_ℂ = ⟪ket (zeros _),exactOutput hb x⟫_ℂ
  rw [hz,exactInput,exactOutput,TensorCall.physical,TensorCall.physical,inner_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [PulseSlot.slot_cross,PulseSlot.slot_cross]
  split
  next he =>
    have h : (0 : Block b p) = i := Encoding.inj he
    subst i
    rw [hx]
  rfl

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Exact
section

/-! From any tensor solver to one fixing the zero register exactly. The error increases by at most a factor four. -/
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

namespace Idle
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

def silent (h : n ≤ N) (T : Circuit N) :=
  around (h.trans (Nat.le_add_right N N)) (trigger T)

theorem exact_zero (h : n ≤ N) (T : Circuit N) :
    run (silent h T) (ket (zeros _)) = ket (zeros _) := blank _ (Echo.Local.controls T)

theorem exact_back (h : n ≤ N) (T : Circuit N) :
    run (dagger (silent h T)) (ket (zeros _)) = ket (zeros _) := by
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq,exact_zero]

theorem silent_length (h : n ≤ N) (T : Circuit N) :
    let e := h.trans (Nat.le_add_right N N)
    (silent h T).length = 2*(detect e).length + (trigger T).length ∧
      (silent h T).length ≤ 2*(12*(1+5*n+1)+1) + 30*T.length := by
  intro e
  have ht : (silent h T).length = 2*(detect e).length + (trigger T).length := by
    simp only [silent,around,insert,List.length_append,dagger_cost,widen_length,Guard.embed_length]
    omega
  exact ⟨ht,ht.trans_le (Nat.add_le_add (Nat.mul_le_mul_left 2 (gate_cost (safe e)).2)
    (Echo.Local.trigger_bound T).2)⟩

theorem certified (hb : 2 ≤ b) {e : Fin n ≃ Fin (Guard.widthAt b j)} {h : n ≤ N} {T : Circuit N}
    (hs : Guard.Solves hb (physical_room e.symm h) (Binary.Order.logical e h T) ε) :
    let h' := (h.trans (Nat.le_add_right N N)).trans (fits n (N+N))
    Guard.Solves hb (physical_room e.symm h') (Binary.Order.logical e h' (silent h T)) (4*ε) := by
  intro h' x
  let u := h.trans (Nat.le_add_right N N)
  have hu := Echo.physical_solves hs
  have hd := (interpreted e u (Echo.twin T) (exactInput hb x) (exactOutput hb x)).symm.trans_le (hu x)
  obtain ⟨y,hy,hz⟩ := Echo.vacuum_io hb (b^2) (j+3) j
  have ha := (interpreted e u (Echo.twin T) (exactInput hb y) (exactOutput hb y)).symm.trans_le (hu y)
  rw [hy,hz,Echo.transport_zero,defect,Echo.pad_zero] at ha
  have he : transport e.symm (exactInput hb x) (zeros _) =
      transport e.symm (exactOutput hb x) (zeros _) := vacuum hb x
  have hx : ‖transport e.symm (exactInput hb x)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map,(TensorCall.exact_norm hb x).1]
  refine (interpreted e h' _ _ _).trans_le ?_
  exact (error u (Echo.Local.controls T) _ _ he hx hd ha).trans_eq (by ring)

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Printer
section

/-! The all-zero bypass and its exact conjugate are generated directly from length, width and the original gate printer. -/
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

namespace Idle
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

theorem location (i : Fin (N+1)) :
    (Guard.flagAt (flat N 1) (.inl i)).val = Guard.offset 0 N (N+1) i.val := by
  obtain ⟨u,rfl⟩ := (flat N 1).surjective i
  cases u with
  | inl j =>
    have he : Guard.flagAt (flat N 1) (.inl (flat N 1 (.inl j))) =
        flat (N+1) 1 (.inl (flat N 1 (.inl j))) := by
      simp [Guard.flagAt,promote,nest,flat]
    rw [he,Guard.offset,if_pos (show (flat N 1 (.inl j)).val < N from j.isLt),Nat.zero_add]
    rfl
  | inr j =>
    have he : Guard.flagAt (flat N 1) (.inl (flat N 1 (.inr j))) =
        flat (N+1) 1 (.inr j) := by
      simp [Guard.flagAt,promote,nest,flat,Control.last]
    rw [he,Fin.eq_zero j,Guard.offset,
      if_neg (show ¬ (flat N 1 (.inr 0)).val < N from Nat.lt_irrefl _)]
    rfl

theorem print_test {α : Type} [EffectiveLibraryBits.Data α] {A : α → ℕ}
    (ha : Fast A) : Printable (fun z => check (A z)) :=
  Printable.someOf (F:=fun _ i => bit i) ha (fun hi => print_bit hi)

variable {T₁ : ∀ z, Circuit (J z)}
theorem compiled (hn : Fast K) (hw : Fast J) (h : ∀ z, K z ≤ J z)
    (ht : Generation.Uniform parameters _ T₁) :
    let W₁ := fun z => bytes (K z) (J z+J z)
    let U₁ := fun z => silent (h z) (T₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by
  let u := fun z => (h z).trans (Nat.le_add_right (J z) (J z))
  have h₁ := fadd hw hw
  obtain ⟨hw',hd,hi⟩ := gate_uniform h₁ (print_test hn) (print_test (hn.comp TMPair.unpair.fst))
    (fun z => safe (u z))
  have h₂ := fadd h₁ (fast_const 1)
  have h₃ := fadd h₂ (fast_const 1)
  have h₄ := Echo.Local.uniform_trigger ht
  have h₅ := (fast_const 0).pair (h₁.pair h₂)
  have he := SmallUniform.uniform_place (a:=fun _ => 1) (u:=fun z => J z+J z+1+1) h₄
    (fun z => Guard.flagAt (flat (J z+J z) 1)) (fun z => (0,J z+J z,J z+J z+1))
    Guard.shift Guard.shift_fast (fun _ => location)
    ((TMPlaceCore.fast_unsigned.comp h₃).apply (u:=Prod.fst) (SmallUniform.binary_k _))
    (h₅.apply (u:=Prod.fst) (SmallUniform.binary_k _))
  have hf := SmallUniform.widen_uniform he hw' (fun _ => room _ _)
  have ho := TMAdjoint.uniform_append (TMAdjoint.uniform_append hd hf) hi
  exact ⟨hw',ho,TMAdjoint.uniform_dagger ho⟩

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Machine
section

/-! Empty rows force a zero matrix independently of the grid digits. Repetitions then act as the identity exactly. -/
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

namespace Idle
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

theorem zero_matrix (b f : ℕ) (z : ℤ) (x : Arithmetic.Input r κ τ) (hx : x.1.1 = true) :
    Arithmetic.output b f z x = 0 := by
  apply Prod.ext <;> funext i j <;>
    simp [Arithmetic.output,Arithmetic.table,ShearGatesWords.pack,ModularProduct.bits,Arithmetic.value,hx]

theorem powers (q : ℕ) (T : Circuit N) (ht : run T (ket (zeros N)) = ket (zeros N)) :
    run (copies T q) (ket (zeros N)) = ket (zeros N) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [copies_succ,run_append,ih,ht]

theorem joins (b w : ℕ) :
    tagged (Binary.matrix (0 : Block b w)) (letterState b (ket (zeros _))) =
      ket (zeros (outSize b w)) := by
  rw [← tensor_apply,Echo.zero_matrix,tagged,slot_ket,GridFlagAux.pack_zero,tensorState,
    Echo.transport_zero]

theorem ready (q : ℕ) (P : Circuit h) (T : Circuit N) (ht : run T (ket (zeros N)) = ket (zeros N))
    (hi : inSize r κ τ b ≤ h) (ho : Binary.source r κ τ + outSize b w ≤ h)
    (hw : outSize b w ≤ N) (x : Arithmetic.Input r κ τ)
    (hp : ∀ v : Space (letters b),
      run P (ReachPad hi (tagged (Binary.inlet x) v)) =
        ReachPad ho (tagged (Binary.inlet x)
          (tagged (Binary.matrix (0 : Block b w)) v))) :
    let C := Guard.machine (Binary.source r κ τ) q P T
    let e := hi.trans (Nat.le_max_left h (Binary.source r κ τ+N))
    let u := payloadState r κ τ b (tagged (code x) (ket (zeros _)))
    run C (ReachPad e u) = ReachPad e u := by
  intro C e u
  have he : run P (ReachPad hi u) =
      ReachPad ho (tagged (Binary.inlet x) (ket (zeros _))) := by
    rw [show u = _ from payload_apply x (ket (zeros (letters b))),hp,joins]
  have hd := Guard.active_error q T u u _ _ _ hi ho hw he he
  rw [Echo.pad_zero,powers _ _ ht,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at hd
  exact hd

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Cell
section

/-! The row guard, physical matrix loader and its inverse restore a dormant packet exactly. -/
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

namespace Idle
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

theorem machine (q : ℕ) (P : Circuit h) (T : Circuit N) (ht : run T (ket (zeros N)) = ket (zeros N))
    (hi : inSize r κ τ b ≤ h) (ho : Binary.source r κ τ + outSize b w ≤ h)
    (hw : outSize b w ≤ N) (x : Arithmetic.Input r κ τ)
    (hp : ∀ v : Space (letters b),
      run P (ReachPad hi (tagged (Binary.inlet x) v)) =
        ReachPad ho (tagged (Binary.inlet x)
          (tagged (Binary.matrix (0 : Block b w)) v))) (hk : 0 < k) (hf : Controls T F)
    (d : Digit (k+b^2)) :
    let C := Guard.device k b (Binary.source r κ τ) q P F
    let e := Guard.port k b (hi.trans (Nat.le_max_left h (Binary.source r κ τ+N)))
    let u := tagged (off d) (payloadState r κ τ b (tagged (code x) (ket (zeros _))))
    run C (ReachPad e u) = ReachPad e u := by
  intro C e u
  rw [← sub_eq_zero,← norm_eq_zero]
  unfold C e u
  rw [Guard.device_error hk b _ q P (hi.trans (Nat.le_max_left _ _)) hf,ready q P T ht hi ho hw x hp]
  simp

theorem base (q : ℕ) {f : ℕ} {z : ℤ} {P : Circuit h} {T : Circuit N}
    (ht : run T (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (f+τ+3) ≤ N) (hp : Computes r b κ τ f z P)
    (x : Arithmetic.Input r κ τ) (hx : x.1.1 = true) (hk : 0 < k) (hf : Controls T F)
    (d : Digit (k+b^2)) :
    let C := Guard.device k b (Binary.source r κ τ) q P F
    let e := enclosing k b (Binary.Order.payloadOrder r κ τ b)
    let u := tagged (off d) (tagged (code x) (ket (zeros (letters b))))
    ∃ h, run (Binary.Order.logical e h C) (ReachPad (physical_room e.symm h) u) =
      ReachPad (physical_room e.symm h) u := by
  intro C e u
  obtain ⟨hi,ho,hu⟩ := hp
  have hu' := hu x
  rw [zero_matrix b f z x hx] at hu'
  let v := hi.trans (Nat.le_max_left h (Binary.source r κ τ+N))
  refine ⟨Guard.port k b v,?_⟩
  rw [← sub_eq_zero,← norm_eq_zero]
  change ‖defect _ _ _ _‖ = 0
  rw [interpreted]
  unfold e enclosing u
  rw [RowMove.tagged_order,defect]
  have he := machine q P T ht hi ho hw x hu' hk hf d
  change ‖run C _ - _‖ = 0
  exact norm_eq_zero.mpr (sub_eq_zero.mpr he)

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Slice
section

/-! A zero-length prepared slice is an arbitrary scalar multiple of one packet, including overflow-label zero amplitudes. -/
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

namespace Idle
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

theorem ray (hb : 2 ≤ b) (v : Tableaux.Word 0 b → ℂ) :
    TensorCall.fixedSrc hb (0 : Fin (b^2+1)) v =
      (∑ z, v z) • ket (zeros _) := by
  unfold TensorCall.fixedSrc
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  erw [Echo.zero_word hb (b^2) i]

theorem source_ray (hr : 2*r ≤ b) (hb : 2 ≤ b) (x : Slice k d r κ τ) (hx : x.n = 0) :
    ∃ z : ℂ, x.target hr hb =
      z • tagged (off (0 : Digit (k+b^2))) (tagged (code x.control) (ket (zeros (letters b)))) := by
  rcases x with ⟨n,hn,hd,a,v,i⟩
  change n = 0 at hx
  subst n
  cases i with
  | some j =>
    refine ⟨0,?_⟩
    simp [Slice.target,PulseCompact.packetPart]
  | none =>
    simp only [Slice.target,PulseCompact.packetPart,dif_pos (Nat.zero_le _),PulseCompact.inlet,
      LinearMap.coe_mk,AddHom.coe_mk]
    erw [ray]
    simp only [tagged,map_smul]
    exact ⟨_,rfl⟩

theorem token_clear (hr : 0 < r) (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hk : 0 < k)
    (hq : 0 < q₀) (hc : 0 < c) (ht : run D₁ (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (tensorCount c) ≤ N) (hf : Controls D₁ F)
    (x : Slice k d r (2*c) (ticks c)) (hx : x.actual) (he : x.n = 0) :
    let e := cellOrder k r b c
    let U := RowMove.Matrix.token coeff k r b q₀ c F
    ∃ h : RowMove.Matrix.inside k r b c ≤ RowMove.Matrix.extent k r b q₀ c N,
      ‖defect (Binary.Order.logical e h U) (physical_room e.symm h)
        (x.target hrb hb) (x.target hrb hb)‖ = 0 := by
  intro e U
  obtain ⟨z,hz⟩ := source_ray hrb hb x he
  have hv : x.control.1.1 = true := hx.trans (by simp [he])
  have hp := (at_request coeff hr hrb hq hc).1
  obtain ⟨h,hd⟩ := base q₀ ht hw hp x.control hv hk hf (0 : Digit (k+b^2))
  refine ⟨h,?_⟩
  rw [hz,defect,map_smul,map_smul]
  exact norm_eq_zero.mpr (sub_eq_zero.mpr (congrArg (z • ·) hd))

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle Worker
section

/-! The guarded physical worker leaves every unrequested row unchanged. This covers nonzero spectator matrices, not just vacuum. -/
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

namespace Idle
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

theorem parked (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (ht : run D₁ (ket (zeros N)) = ket (zeros N))
    (hw : outSize b (tensorCount c) ≤ N) (hf : Controls D₁ F)
    (hj : PulseRoute.slots (sheet x) j = none) :
    run (worker m k b q₀ c F) (component b q₀ N a x j) = component b q₀ N a x j := by
  let R := fun i : Fin m => (((true,lift a),matrix x i) : Arithmetic.Input (2^0) (2*c) (ticks c))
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
      component b q₀ N a x j := by
    unfold t
    rw [RowMove.Matrix.input_eq,GroupRows.line,Dispatch.basic_start,
      GroupRows.assigned_src b (Nat.le_refl k) _ (keys x)
        (ActiveKeys.unique (PulseRoute.slots_unique (sheet x))),transport_ket,ReachPad_ket]
    rfl
  obtain ⟨h,h₀⟩ := token_clear (by decide : 0 < 2^0) (by simpa : 2*2^0 ≤ b) hb hk hq hc ht hw hf t ha he
  have h₁ := RowMove.Matrix.loaded coeff F h (PulseSlot.cap_letters 0) (by positivity)
    (by simpa : 2*2^0 ≤ b) hb t t ha ha rfl
  dsimp only at h₁
  rw [hi] at h₁
  exact sub_eq_zero.mp (norm_eq_zero.mp (h₁.trans h₀))

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Idle API
section

/-! Specializing the reversible zero-address bypass to the physical R_b interface. -/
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

namespace Idle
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

open Dispatch.Coordinate.Inline (Valid)

abbrev input (b c : ℕ) := outSize b (tensorCount c)

theorem input_fast (hb : Fast K) (hc : Fast C) :
    Fast (fun z => input (K z) (C z)) :=
  Printer.bits_fast hb (Deploy.fraction_fast hc)

theorem valid (hb : 2 ≤ b) (h : input b c ≤ N) (T : Circuit N)
    (ht : Valid hb c T ε) : Valid hb c (silent h T) (4*ε) := by
  obtain ⟨u,hu⟩ := ht
  exact ⟨(h.trans (Nat.le_add_right N N)).trans (fits _ _),certified hb hu⟩

theorem trigger_blank (h : n ≤ N) (T : Circuit N) :
    run (Echo.twin (silent h T)) (ket (zeros _)) = ket (zeros _) := by
  let Z := silent h T
  let u := bytes n (N+N)
  have hf : run Z (ket (zeros u)) = ket (zeros u) := exact_zero h T
  have hr : run (dagger Z) (ket (zeros u)) = ket (zeros u) := exact_back h T
  change run (Echo.twin Z) (ket (zeros (u+u))) = ket (zeros _)
  rw [← GridFlagAux.pack_zero (flat u u),← slot_ket,Echo.twin,run_append]
  have hs : run (beside u (dagger Z)) (slot (flat u u) (zeros u) (ket (zeros u))) =
      slot (flat u u) (zeros u) (ket (zeros u)) := by
    have hv : slot (flat u u) (zeros u) (ket (zeros u)) =
        slot (GridFlagAux.turn (flat u u)) (zeros u) (ket (zeros u)) := by
      rw [slot_ket,slot_ket,GridFlagAux.pack_zero,GridFlagAux.pack_zero]
    rw [hv,beside,slot_run,hr]
  rw [hs,slot_run,hf]

theorem dormant (h : input b c ≤ N) (T : Circuit N)
    (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m)
    (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hj : PulseRoute.slots (sheet x) j = none) :
    let W := silent h T
    let v := component b q₀ (bytes (input b c) (N+N)+bytes (input b c) (N+N)) a x j
    run (worker m k b q₀ c (trigger W)) v = v :=
  parked a x j hk hb hq hc (trigger_blank h T)
    (((h.trans (Nat.le_add_right N N)).trans (fits _ _)).trans (Nat.le_add_right _ _))
    (Echo.Local.controls _) hj

end Idle

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse
section

/-! Uniform placement of the actual sparse engine, after making its vacuum branch exact. -/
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

abbrev adapted (b c N : ℕ) := Idle.bytes (Idle.input b c) (N+N)
abbrev padding (b c N : ℕ) := adapted b c N + adapted b c N

def sparse (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N) :=
  device s k p b q c hm i (Idle.silent h T)

def direct (s k p q c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (i : Fin n) :=
  sparse s k p b q c hm i (Deploy.room hb c) (Deploy.table hb c)

variable {B₁ Q₁ J₁ : ℕ → ℕ}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
include hs hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf

theorem sparse_printed (h : ∀ z, Idle.input (B₁ z) (C z) ≤ J₁ z) :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z)
      (padding (B₁ z) (C z) (J₁ z))
    let U₁ := fun z => sparse (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (h z) (F₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by
  obtain ⟨ht,hu,_⟩ := Idle.compiled (Idle.input_fast hb hc) hj h hf
  exact device_issued hs hn hm hk hp hb hq hc ht hm₁ hq₁ hi hu

omit hj hf in
theorem direct_printed (hb₁ : ∀ z, 2 ≤ B₁ z) :
    let T := fun z => Deploy.wires (hb₁ z) (C z)
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z)
      (padding (B₁ z) (C z) (T z))
    let U₁ := fun z => direct (S₀ z) (K z) (P z) (Q₁ z) (C z) (hb₁ z) (hm₁ z) (I₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by
  obtain ⟨ht,hu,_⟩ := Deploy.raw_uniform hb₁ hb hc
  exact sparse_printed hs hn hm hk hp hb hq hc ht hm₁ hq₁ hi hu
    (fun z => Deploy.room (hb₁ z) (C z))

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Pay
section

/-! The zero-address test is paid per *logical* tensor input, independently of the solver's scratch width. -/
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

open Binary.Order (letters_width outSize tensorCount)
variable {R₁ : ℕ}

def allowance {X : Type} [CommSemiring X] (R : X) :=
  60*(12*(2+5*(2*(7*R+8)+R+R))+1)

theorem ticket (hb : 2 ≤ b) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (hc : ticks c ≤ R₁) :
    60*(12*(1+5*Idle.input b c+1)+1) ≤ b^2*allowance R₁ := by
  have hc' : c ≤ R₁ := by unfold ticks at hc; omega
  have hd : tensorCount c ≤ 7*R₁+8 := by unfold tensorCount Arithmetic.work ticks; omega
  have he : Nat.clog 2 (b^2+1) ≤ R₁ := (Nat.clog_mono_right 2 (by omega)).trans h₁
  have hf : Nat.clog 2 b ≤ R₁ :=
    (Nat.clog_mono_right 2 (show b ≤ b^2+1 by nlinarith)).trans he
  have ht : 1 ≤ b^2 := by nlinarith
  have hu : Idle.input b c ≤ b^2*(2*(7*R₁+8)+R₁+R₁) := by
    unfold Idle.input outSize Binary.result
    rw [letters_width]
    have h₀ := he.trans (Nat.le_mul_of_pos_left _ ht)
    refine (Nat.add_le_add (Nat.mul_le_mul_left (2*(b*b)) hd)
      (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ hf))).trans_eq ?_
    ring
  calc
    _ ≤ 60*(12*(b^2+5*(b^2*(2*(7*R₁+8)+R₁+R₁))+b^2)+b^2) := by gcongr
    _ = _ := by unfold allowance; ring

theorem accounting (s : ℕ) (hm : 1 ≤ m) (i : Fin n) (hb : 2 ≤ b)
    (hq : 0 < q₀) (hc : 0 < c) (h₁ : Nat.clog 2 (k+b^2+1) ≤ R₁)
    (h₂ : widthN (k+m*b^2) ≤ R₁) (hp : p+2 ≤ R₁) (ht : ticks c ≤ R₁)
    (hd : digits c ≤ R₁) (hs : span c ≤ R₁)
    (h : Idle.input b c ≤ N) (T : Circuit N) :
    let V := sparse s k p b q₀ c hm i h T
    let U := trigger (Idle.silent h T)
    Trace U V (m*q₀) ∧ Trace (dagger U) (dagger V) (m*q₀) ∧
      V.length ≤ (k+m*b^2)*ledger.eval R₁ + m*q₀*(b^2*allowance R₁ + 900*T.length) ∧
      (dagger V).length = V.length := by
  intro V U
  obtain ⟨he,hg⟩ := installed s k p b q₀ c hm i (Idle.silent h T)
  refine ⟨he,hg,?_,dagger_cost _⟩
  have hl : U.length ≤ b^2*allowance R₁ + 900*T.length := by
    apply (Echo.Local.trigger_bound _).2.trans
    refine (Nat.mul_le_mul_left 30 (Idle.silent_length h T).2).trans ?_
    refine le_trans ?_ (Nat.add_le_add_right (ticket hb h₁ ht) (900*T.length))
    exact le_of_eq (by ring)
  rw [show V.length = ordinary m k p b q₀ c + m*q₀*U.length from pulse_length _ _ _ _ _ _ hm i _,
    ledger_eval]
  exact Nat.add_le_add (ordinary_le hm hb hq hc h₁ h₂ hp ht hd hs) (Nat.mul_le_mul_left _ hl)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Port
section

/-! Reading a marked group gives precisely the address-based logical packet in the paper, with real occupation and retained clock fields. -/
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

abbrev Line (m k b c : ℕ) := RowBits (widthN (k+m)) (b^2) (2*c) (ticks c)

def line (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) : Line m k b c :=
  Dispatch.entry b (keys x) (source x.data.1) (lift a) (matrix x) j

theorem read_back (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) :
    line b a x j = PulseSparsePlace.read j (PulseSlot.Variable.Flex.wired (b^2) (lift a) (sheet x) x.data.2 x.data.1) := by
  unfold line Dispatch.entry keys
  rw [rows_eq _ (slots_unique _)]
  rfl

theorem live_line (b : ℕ) (a : Header c) (x : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u : Source p 0 l) (hx : x.data.1 = f.fill u)
    (j : Fin m) (t : Word p) (hj : PulseRoute.slots (sheet x) j = some t) :
    line b a x j = PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) (lift a) x.z u t := by
  rw [read_back,hx]
  exact PulseSlot.Variable.Flex.read_cell (b^2) (lift a) (sheet x) x.data.2 f u j t hj

theorem restored (b q N : ℕ) (a : Header c) (x : State p (4*(2*c)) m k) (j : Fin m) :
    restoredRow k k m 0 b q c N (component b q N a x j) =
      ReachPad (fit k k m 0 b q c N) (ket (code (line b a x j))) := by
  rw [restoredRow,component,Dispatch.fields,portBits,Dispatch.restored]
  rfl

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Factor
section

/-! The clean coefficient of an actually executed physical cell is exactly its coefficient in the domain-level row convention. -/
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

abbrev localRun (m k b q c : ℕ) (F : Circuit (N+1)) := Dispatch.logicalRow k k m 0 b q c F

theorem physical (b q : ℕ) (F : Circuit (N+1)) (x : Space (widthAt m k b q c N)) :
    restoredRow k k m 0 b q c N (run (worker m k b q c F) x) =
      run (localRun m k b q c F) (restoredRow k k m 0 b q c N x) := by
  unfold restoredRow worker Dispatch.physicalRow localRun Dispatch.logicalRow RowMove.Matrix.through
    Binary.Order.logical Binary.Order.ordered
  rw [run_relabel]

theorem entry (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (j : Fin m) :
    factor b q F a x y j = PulseSparseBridge.entry
      (fit k k m 0 b q c N) (localRun m k b q c F) (line b a y j) (line b a x j) := by
  unfold factor
  rw [← (restoredRow k k m 0 b q c N).inner_map_map,physical,restored,restored]
  rfl

def query (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c) (z : Modes p (4*(2*c)))
    (x y : Source p 0 l) (t : Word p) :=
  let V := PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) (lift a) z
  PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F) (V y t) (V x t)

theorem queried (b q : ℕ) (F : Circuit (N+1)) (a : Header c) (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (he : sheet x = sheet y) (j : Fin m) (t : Word p)
    (hj : PulseRoute.slots (sheet x) j = some t) :
    factor b q F a x y j = query m k b q F a x.z u v t := by
  have hk := hj
  rw [he] at hk
  have hz : y.z = x.z := congrArg PulseSparse.Frame.x he.symm
  rw [entry,live_line b a x f u hx j t hj,live_line b a y f v hy j t hk,hz]
  rfl

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Reduction
section

/-! The stable sparse expansion visits each occupied address exactly once and pays unit coefficients on all dormant rows. -/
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

open PulseSparse (occupied)
theorem product_slots (z : PulseSparse.Frame p b m k) (hz : blocked z = false)
    (f : Fin m → ℂ) (g : Word p → ℂ)
    (ha : ∀ j t, PulseRoute.slots z j = some t → f j = g t)
    (hn : ∀ j, PulseRoute.slots z j = none → f j = 1) :
    ∏ j, f j = ∏ t ∈ occupied z.q, g t := by
  let J := Finset.univ.filter (fun j => PulseRoute.slots z j ≠ none)
  have hJ : ∏ j, f j = ∏ j ∈ J, f j := by
    symm
    exact Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => hn i (by simpa [J] using hi))
  rw [hJ]
  symm
  let r := fun t ht => (slots_complete z hz t ht).exists.choose
  have hr (t) (ht : t ∈ occupied z.q) : PulseRoute.slots z (r t ht) = some t :=
    (slots_complete z hz t ht).exists.choose_spec
  refine Finset.prod_bij r ?_ ?_ ?_ ?_
  · intro t ht
    simp [J,hr]
  · intro t ht s hs he
    exact Option.some.inj ((hr t ht).symm.trans (he.symm ▸ hr s hs))
  · intro i hi
    have he : PulseRoute.slots z i ≠ none := (Finset.mem_filter.mp hi).2
    obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp he
    obtain ⟨hu,hv⟩ := (slots_iff z i t).mp ht
    obtain ⟨_,s,hs,hw⟩ := (PulseSparse.selected_iff z i).mp hu
    have hst : s = t := PulseSparse.key_inj (hw.symm.trans hv)
    subst s
    exact ⟨t,hs,slots_unique z _ _ _ (hr t hs) ht⟩
  · intro t ht
    exact (ha _ _ (hr t ht)).symm

theorem equal_parked (b q N : ℕ) (a : Header c) (x y : State p (4*(2*c)) m k)
    (he : sheet x = sheet y) (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) :
    component b q N a x j = component b q N a y j := by
  have hk : keys x = keys y := by unfold keys;rw [he]
  have hm : matrix x = matrix y := by unfold matrix;rw [he]
  have h₀ : keys x j = none := by unfold keys ActiveKeys.list; rw [hj]; rfl
  unfold component
  rw [← hk,← hm]
  apply congrArg ket
  apply (Dispatch.fields_iff _ _ _ _ _ _ _ _ _ _).mpr
  have ha (u : PulseRoute.Source (p+1) 0 k) :
      (PulseRoute.bank (b^2) (keys x) u).2 j = (0,fun _ => 0) :=
    Prod.ext (PulseRoute.length_zero _ _ _ h₀) (funext (PulseRoute.bank_none _ _ _ h₀))
  rw [ha,ha]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Rows
section

/-! Every non-bypassed physical row contributes its exact clean logical coefficient. All other factors are one. -/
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

def branch (h : Idle.input b c ≤ N) (T : Circuit N) := trigger (Idle.silent h T)

theorem drop_parked (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k) (he : sheet x = sheet y)
    (j : Fin m) (hj : PulseRoute.slots (sheet x) j = none) :
    factor b q₀ (branch h T) a x y j = 1 := by
  have hh := Idle.dormant h T a x j hk hb hq hc hj
  unfold factor branch
  rw [← equal_parked _ _ _ a x y he j hj,hh,component,Dispatch.ket_product,if_pos rfl]

theorem factors (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (h : Idle.input b c ≤ N) (T : Circuit N) (a : Header c)
    (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u v : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill v)
    (he : sheet x = sheet y) (hz : blocked (sheet x) = false) :
    let w := padding b c N
    let F := branch h T
    ⟪sample b q₀ w a x,run (batch m k b q₀ c F) (sample b q₀ w a y)⟫_ℂ =
      ∏ t ∈ occupied (request k u), query m k b q₀ F a x.z u v t := by
  intro w F
  have hs : occupied (sheet x).q = occupied (request k u) := by
    change occupied (PulseSlot.Variable.Flex.asks x.data.1) = _
    rw [hx,requested]
  rw [product,← hs]
  exact product_slots (sheet x) hz _ _ (queried b q₀ F a x y f u v hx hy he)
    (drop_parked hk hb hq hc h T a x y he)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Control
section

/-! The only retained controls are the dormant matrix coordinate, spectator register, group mask, and saved overflowing letters. -/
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

open PulseSparseBridge (saved saved_eq)
open PulseRoute (mask spill)

def agrees (B k : ℕ) (u t : Source p 0 l) :=
  mask u = mask t ∧ PulseSparseBridge.saved B (request k u) u = PulseSparseBridge.saved B (request k u) t

theorem read_saved (B : ℕ) (x : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u : Source p 0 l) (hx : x.data.1 = f.fill u)
    (hz : blocked (sheet x) = false) (t : Source p 0 l) :
    spill B (PulseRoute.slots (sheet x)) t = PulseSparseBridge.saved B (request k u) t := by
  have hs : occupied (sheet x).q = occupied (request k u) := by
    change occupied (PulseSlot.Variable.Flex.asks x.data.1) = _
    rw [hx,requested]
  rw [PulseSparseBridge.saved_eq _ _ hz]
  funext i
  unfold PulseSparseBridge.saved
  rw [hs]

theorem project_saved (b : ℕ) (v w : Bits s) (x y : State p (4*(2*c)) m k)
    (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t)
    (hz : blocked (sheet x) = false) :
    same b v w x y ↔ x.z = y.z ∧ v = w ∧ agrees (b^2) k u t := by
  rw [project b v w x y f u t hx hy,read_saved _ x f u hx hz,read_saved _ x f u hx hz]
  rfl

theorem coefficient (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) :
    ⟪startAt b q N v z x,run (pulse s k p b q c hm i F) (startAt b q N w z y)⟫_ℂ =
      if same b v w x y then
        ⟪sample b q N a x,run (batch m k b q c F) (sample b q N a y)⟫_ℂ else 0 := by
  rw [← (run (reveal s k p b q c N hm i)).inner_map_map]
  have ht := (acted b q hm i F v z a hz x).1
  have hr := (acted b q hm i F w z a hz y).2
  exact (congrArg₂ (fun X Y => inner ℂ X Y) ht hr).trans (gram _ _ _ _ _ _ _ _ _ _ _)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sparse Product
section

/-! Full sparse clean kernel on a variable-length masked word, with an explicit proof of identity in the overflow branch. -/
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

def kernel (m k b q : ℕ) (h : Idle.input b c ≤ N) (T : Circuit N)
    (a : Header c) (z : Modes p (4*(2*c))) (u t : Source p 0 l) : ℂ :=
  ∏ r ∈ occupied (request k u), query m k b q (branch h T) a z u t r

theorem sparse_entry (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x y : State p (4*(2*c)) m k) (f : PulseSlot.Variable.Frame p 0 k l) (u t : Source p 0 l)
    (hx : x.data.1 = f.fill u) (hy : y.data.1 = f.fill t) (he : blocked (sheet x) = false) :
    let E := fun (v : Bits s) (z : Bits (n*span c)) (x : State p (4*(2*c)) m k) => startAt b q₀ (padding b c N) v z x
    let U := sparse s k p b q₀ c hm i h T
    ⟪E v z x,run U (E w z y)⟫_ℂ =
      if x.z = y.z ∧ v = w ∧ agrees (b^2) k u t then kernel m k b q₀ h T a x.z u t else 0 := by
  intro E U
  have ht := coefficient b q₀ hm i (branch h T) v w z a hz x y
  have hw := project_saved b v w x y f u t hx hy he
  refine ht.trans ?_
  by_cases hs : same b v w x y
  · rw [if_pos hs, if_pos (hw.mp hs)]
    have hg := ((same_iff b v w x y).mp hs).1
    exact factors hk hb hq hc h T a x y f u t hx hy hg he
  rw [if_neg hs,if_neg (mt hw.mpr hs)]

theorem bypass (hk : 0 < k) (hb : 2 ≤ b) (hq : 0 < q₀) (hc : 0 < c)
    (hm : 1 ≤ m) (i : Fin n) (h : Idle.input b c ≤ N) (T : Circuit N)
    (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x : State p (4*(2*c)) m k) (he : blocked (sheet x) = true) :
    let E := startAt b q₀ (padding b c N) v z x
    run (sparse s k p b q₀ c hm i h T) E = E := by
  intro E
  let w := padding b c N
  have hs : run (batch m k b q₀ c (branch h T)) (sample b q₀ w a x) = sample b q₀ w a x := by
    rw [parallel,decompose]
    apply congrArg (GridTensorCore.state _)
    exact funext fun j => Idle.dormant h T a x j hk hb hq hc (PulseRoute.slots_bypass _ he j)
  obtain ⟨h₀,h₁⟩ := acted b q₀ hm i (branch h T) v z a hz x
  rw [hs] at h₁
  exact (run (reveal s k p b q₀ c w hm i)).injective (h₁.trans h₀.symm)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Rotation
section

/-! Reference-only permutation visiting a fresh scratch block at each logical address. This permutation is not charged to the parallel hardware. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

theorem scripted (e : Equiv.Perm (Fin n)) :
    ∃ U : Circuit n, ∀ x : Bits n, run U (ket x) = ket (x ∘ e) := by
  refine e.swap_induction_on ?_ ?_
  · exact ⟨[],fun _ => rfl⟩
  intro p a b _ h
  obtain ⟨V,hv⟩ := h
  refine ⟨BinaryQFT.switchWires a b ++ V,fun x => ?_⟩
  rw [run_append,SmallUniform.switch_basis,hv]
  rfl

def roll (d w : ℕ) : Equiv.Perm (Fin (d+w)) :=
  ((finCongr (Nat.add_comm w d)).symm.trans (flat w d).symm).trans (GridFlagAux.turn (flat d w))

theorem rolled (x : Bits d) (y : Bits w) :
    join x y ∘ roll d w = tailBits (Nat.add_comm w d) y x := by
  have h : join x y ∘ ((flat w d).symm.trans (GridFlagAux.turn (flat d w))) = join y x := by
    apply bits_ext
    · intro i
      change join x y (GridFlagAux.turn (flat d w) ((flat w d).symm (flat w d (.inl i)))) = _
      rw [Equiv.symm_apply_apply,join_left]
      exact join_right x y i
    intro i
    change join x y (GridFlagAux.turn (flat d w) ((flat w d).symm (flat w d (.inr i)))) = _
    rw [Equiv.symm_apply_apply,join_right]
    exact join_left x y i
  exact congrArg (fun z => z ∘ (finCongr (Nat.add_comm w d)).symm) h

def spin (d w : ℕ) := Classical.choose (scripted (roll d w))
theorem spin_ket (x : Bits d) (y : Bits w) :
    run (spin d w) (ket (join x y)) = ket (tailBits (Nat.add_comm w d) y x) := by
  rw [spin,(Classical.choose_spec (scripted (roll d w))),rolled]

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Workspace
section

/-! Reserve adjacent scratch blocks and rotate after every logical row. The next row then sees the next untouched block. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

def layout (n d w : ℕ) : Layout (n+(d+w)) (n+d) w :=
  (flat (n+d) w).trans (finCongr (Nat.add_assoc n d w))

theorem packing (x : Bits n) (a : Bits d) (s : Bits w) :
    slot (layout n d w) s (ket (join x a)) = ket (join x (join a s)) := by
  rw [slot_ket]
  have h : Control.pack (layout n d w) s (join x a) =
      tailBits (Nat.add_assoc n d w) (join x a) s := by
    funext i
    obtain ⟨i,rfl⟩ := (layout n d w).surjective i
    cases i with
    | inl j =>
      rw [pack_left]
      exact (tail_left _ _ _ j).symm
    | inr j =>
      rw [pack_right]
      exact (tail_right _ _ _ j).symm
  rw [h,tail_pair rfl _ x a s]
  rfl

theorem moved (x : Bits n) (a : Bits d) (s : Bits w) :
    run (beside n (spin d w)) (ket (join x (join a s))) =
      ket (join x (tailBits (Nat.add_comm w d) s a)) := by
  have ht (v : Bits (d+w)) : ket (join x v) =
      slot (GridFlagAux.turn (flat n (d+w))) x (ket v) := by
    rw [slot_ket,GridFlagAux.pack_turn]; rfl
  rw [ht,ht,beside,slot_run,spin_ket]

def fresh (w : ℕ) (U : Circuit (n+d)) :=
  place (layout n d w) U ++ beside n (spin d w)

theorem element (U : Circuit (n+d)) (x y : Bits n) (a b : Bits d) (s t : Bits w) :
    run (fresh w U) (ket (join x (join a s))) (join y (tailBits (Nat.add_comm w d) t b)) =
      if t = s then run U (ket (join x a)) (join y b) else 0 := by
  rw [← ExactThree.ket_inner]
  change ⟪ket (join y _), _⟫_ℂ = _
  rw [fresh,run_append,← moved y b t,LinearIsometryEquiv.inner_map_map,
    ← packing,← packing,slot_run,PulseSlot.slot_cross]
  split
  · exact ExactThree.ket_inner _ _
  rfl

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Transfer
section

/-! Explicit scratch length for the ordered logical transfer. Its zero-initialized coefficient agrees with the original recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

noncomputable def chain (h : n+d = N) (U : Circuit N) : List (Bits n × Bits n) → Bits d → ℂ
  | [],s => if zeros d = s then 1 else 0
  | (x,y)::ts,s => ∑ t, run U (ket (tailBits h x s)) (tailBits h y t) * chain h U ts t

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

abbrev size (S R : Type) [Encoding S] [Encoding R] := BitCircuit.width (S × R)

def wires (v : (S × R) × (S × R)) : Bits (size S R) × Bits (size S R) :=
  (code v.1,code v.2)

theorem chain_exact (h : size S R ≤ N) (U : Circuit N) (xs : List ((S × R) × (S × R))) :
    ∀ s, transfer h U xs s (zeros _) =
      chain (Nat.add_sub_of_le h) U (xs.map wires) s := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons v xs ih =>
    rcases v with ⟨x,y⟩
    intro s
    rw [transfer,List.map_cons]
    simp only [chain,wires,ih]

theorem follows (h : size S R ≤ N) (u : size S R + d = N)
    (U : Circuit N) (xs : List ((S × R) × (S × R))) :
    transfer h U xs (zeros _) (zeros _) = chain u U (xs.map wires) (zeros _) := by
  have ht : d = N-size S R := Nat.add_left_cancel (u.trans (Nat.add_sub_of_le h).symm)
  subst d
  exact chain_exact h U _ _

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Tail
section

/-! The unspent prefix stays blank under one move. Projecting the final scratch to zero forces each used scratch block to be zero. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

def clear (r : ℕ) (s : Bits N) := ∀ i : Fin N, i.val < r → s i = false

theorem first (k : ℕ) (a : Bits d) (z : Bits w) (hc : clear ((k+1)*d) (join a z)) :
    a = zeros d := by
  funext i
  have hv : (NandCompiler.left d w i).val < (k+1)*d := by
    change i.val < (k+1)*d
    rw [Nat.succ_mul]
    omega
  exact (join_left _ _ _).symm.trans (hc _ hv)

theorem next (k : ℕ) (a b : Bits d) (z : Bits w) (hk : k*d ≤ w)
    (hc : clear ((k+1)*d) (join a z)) :
    clear (k*d) (tailBits (Nat.add_comm w d) z b) := by
  intro i hi
  let j : Fin w := ⟨i.val,hi.trans_le hk⟩
  have hv : (NandCompiler.right d w j).val < (k+1)*d := by
    change d+i.val < (k+1)*d
    rw [Nat.succ_mul]
    omega
  exact (tail_left _ _ _ j).trans ((join_right _ _ j).symm.trans (hc _ hv))

theorem zero_join (a : Bits d) (z : Bits w) :
    zeros (d+w) = join a z ↔ a = zeros d ∧ z = zeros w := by
  rw [← GridFlagAux.pack_zero (flat d w)]
  change join (zeros d) (zeros w) = join a z ↔ _
  rw [UniformDigitCoin.join_eq]
  simp only [eq_comm]

theorem zero_tail (h : d+w=N) (a : Bits d) (z : Bits w) :
    zeros N = tailBits h a z ↔ a = zeros d ∧ z = zeros w := by
  subst N
  exact zero_join a z

theorem endpoint (U : Circuit (n+d)) (x y : Bits n) (z : Bits w) :
    run (fresh w U) (ket (join x (join (zeros d) z))) (join y (zeros _)) =
      if z = zeros w then run U (ket (join x (zeros d))) (join y (zeros d)) else 0 := by
  have he := (zero_tail (Nat.add_comm w d) (zeros w) (zeros d)).mpr ⟨rfl,rfl⟩
  rw [he,element]
  simp only [eq_comm]

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Chain
section

/-! Induction over the address list collapses the full dirty-scratch sum to a product of clean coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

def single (U : Circuit (n+d)) (p : Bits n × Bits n) :=
  run U (ket (join p.1 (zeros d))) (join p.2 (zeros d))

theorem step (U : Circuit (n+d)) (x y : Bits n) (k : ℕ) (hk : k*d ≤ w)
    (a : Bits d) (z : Bits w) (hc : clear ((k+1)*d) (join a z))
    (f : Bits (d+w) → ℂ) (u : ℂ) (hf : ∀ t, clear (k*d) t → f t = if zeros _ = t then u else 0) :
    ∑ t, run (fresh w U) (ket (join x (join a z))) (join y t) * f t =
      if zeros _ = join a z then single U (x,y) * u else 0 := by
  rw [Finset.sum_eq_single (zeros (d+w))]
  · have ha := first k a z hc
    subst a
    rw [hf (zeros (d+w)) (fun _ _ => rfl),if_pos rfl,endpoint]
    simp [zero_join,single,ite_mul]
  · intro t _ ht
    obtain ⟨v,b,rfl⟩ := tail_surj (Nat.add_comm w d) t
    rw [element]
    by_cases he : v = z
    · subst v
      rw [hf _ (next k a b z hk hc),if_neg (Ne.symm ht),mul_zero]
    rw [if_neg he,zero_mul]
  · intro hh
    exact (hh (Finset.mem_univ _)).elim

theorem split_chain (U : Circuit (n+d)) (xs : List (Bits n × Bits n)) (h : xs.length*d ≤ w) :
    ∀ s, clear (xs.length*d) s →
      chain (d:=d+w) rfl (fresh w U) xs s =
        if zeros _ = s then (xs.map (single U)).prod else 0 := by
  induction xs with
  | nil => intro s _; rfl
  | cons v xs ih =>
    rcases v with ⟨x,y⟩
    intro s hs
    obtain ⟨a,z,rfl⟩ := UniformDigitCoin.join_surj (n:=d) (a:=w) s
    have hk : xs.length*d ≤ w := (Nat.mul_le_mul_right d (Nat.le_succ _)).trans h
    simp only [chain,List.map_cons,List.prod_cons]
    exact step U x y xs.length hk a z hs _ _ (ih hk)

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Reference
section

/-! The reference scratch rotation preserves all clean row errors and all clean matrix coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

open PulseSparseBridge (coeff defect_square)
open PulseCompact (defect)

theorem clean_entry (U : Circuit (n+d)) (x y : Bits n) :
    coeff (Nat.le_add_right n d) U (ket x) (ket y) = single U (x,y) := by
  rw [coeff,ReachPad_add,NandCompiler.clean_ket,NandCompiler.clean_ket]
  exact ExactThree.ket_inner _ _

theorem clean_rotate (w : ℕ) (U : Circuit (n+d)) (x y : Bits n) :
    coeff (Nat.le_add_right n (d+w)) (fresh w U) (ket x) (ket y) =
      coeff (Nat.le_add_right n d) U (ket x) (ket y) := by
  rw [clean_entry,clean_entry,single,single]
  simp only
  conv_lhs => enter [1,2,1,2]; rw [(zero_join (zeros d) (zeros w)).mpr ⟨rfl,rfl⟩]
  rw [endpoint,if_pos rfl]

theorem all_rotate (w : ℕ) (U : Circuit (n+d)) (x y : Space n) :
    coeff (Nat.le_add_right n (d+w)) (fresh w U) x y = coeff (Nat.le_add_right n d) U x y := by
  rw [← NandCompiler.expand x,← NandCompiler.expand y]
  unfold coeff
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  have hc := clean_rotate w U
  unfold coeff at hc
  simp only [hc]

theorem error_rotate (w : ℕ) (U : Circuit (n+d)) (x y : Space n) :
    ‖defect (fresh w U) (Nat.le_add_right n (d+w)) x y‖ =
      ‖defect U (Nat.le_add_right n d) x y‖ := by
  have he : ‖defect (fresh w U) (Nat.le_add_right n (d+w)) x y‖^2 =
      ‖defect U (Nat.le_add_right n d) x y‖^2 := by
    rw [defect_square,defect_square,all_rotate]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Reference List
section

/-! A bounded-length list of logical address pairs has exactly the clean coefficient product of the uniform parallel circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

open Model Control
open GridFlagAux (turn)
open PulseSparsePlace (tailBits tail_pair tail_left tail_right tail_surj)
open NandCompiler (ket zeros join join_left join_right bits_ext)
open ShuffleLift (slot slot_ket slot_run)
open scoped InnerProductSpace Classical
variable {m n k d w N : ℕ}

open PulseCompact (beside)

open BitCircuit (Encoding code)
open PulseSparseBridge (transfer entry)
variable {S R : Type} [Encoding S] [Encoding R]

open PulseSparseBridge (coeff defect_square)
open PulseCompact (defect)

def stream (h : n+d=N) (m : ℕ) (U : Circuit N) : Circuit (n+(d+m*d)) :=
  fresh (m*d) (show Circuit (n+d) from h.symm ▸ U)

theorem stream_error (h : n ≤ N) (u : n+d=N) (m : ℕ) (U : Circuit N) (x y : Space n) :
    ‖defect (stream u m U) (Nat.le_add_right n (d+m*d)) x y‖ =
      ‖defect U h x y‖ := by
  subst N
  exact error_rotate _ U x y

theorem stream_entry (h : size S R ≤ N) (u : size S R+d=N) (m : ℕ) (U : Circuit N)
    (x y : S × R) :
    PulseSparseBridge.entry (Nat.le_add_right (size S R) (d+m*d)) (stream u m U) x y = PulseSparseBridge.entry h U x y := by
  subst N
  exact clean_rotate _ U _ _

theorem stream_product (h : size S R ≤ N) (u : size S R+d=N) (m : ℕ) (U : Circuit N)
    (xs : List ((S × R) × (S × R))) (hl : xs.length ≤ m) :
    transfer (Nat.le_add_right (size S R) (d+m*d)) (stream u m U) xs (zeros _) (zeros _) =
      (xs.map (fun i => PulseSparseBridge.entry h U i.1 i.2)).prod := by
  subst N
  have hk : (xs.map wires).length*d ≤ m*d := by simpa using Nat.mul_le_mul_right d hl
  rw [follows _ (rfl : size S R + (d+m*d) = _)]
  change chain _ (fresh (m*d) U) _ _ = _
  rw [split_chain U _ hk (zeros (d+m*d)) (fun _ _ => rfl),if_pos rfl,List.map_map]
  congr 2
  exact funext fun i => (clean_entry U (code i.1) (code i.2)).symm

abbrev amount (m n N : ℕ) := (N-n)+m*(N-n)
abbrev row (m : ℕ) (h : n ≤ N) (U : Circuit N) :=
  stream (Nat.add_sub_of_le h) m U

theorem clean (m : ℕ) (h : size S R ≤ N) (U : Circuit N) (xs : List ((S × R) × (S × R)))
    (hl : xs.length ≤ m) :
    transfer (Nat.le_add_right (size S R) (amount m (size S R) N)) (row m h U)
      xs (zeros _) (zeros _) = (xs.map (fun i => PulseSparseBridge.entry h U i.1 i.2)).prod :=
  stream_product h (Nat.add_sub_of_le h) m U xs hl

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Reference

end
end

-- Digital Pulse Edge TM Book Bridge Size
section

/-! A single logical reference width works for all legal masks. The clean row coefficients remain unchanged. -/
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

open Reference (amount)

abbrev rowWidth (m k b c : ℕ) := PulseSparsePlace.rowWidth k m (b^2) (2*c) (ticks c)
abbrev auxWidth (m k b q c N : ℕ) :=
  rowWidth m k b c + amount m (rowWidth m k b c) (widthAt m k b q c N)

abbrev rowBound (m k b q c N : ℕ) : rowWidth m k b c ≤ auxWidth m k b q c N :=
  Nat.le_add_right _ _

abbrev refBound (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q c N : ℕ) :
    PulseSparsePlace.rowWidth l (referenceSize k m) (b^2) (2*c) (ticks c) ≤ auxWidth m k b q c N :=
  row_bound (shared hk hm hl).symm (rowBound m k b q c N)

def reference (m k b q c : ℕ) (F : Circuit (N+1)) : Circuit (auxWidth m k b q c N) :=
  Reference.row m (fit k k m 0 b q c N) (localRun m k b q c F)

theorem off_diagonal (m k b q c : ℕ) (F : Circuit (N+1)) :
    PulseSlot.noCross (S:=PulseSlot.Signals 1 (2*c) (ticks c))
      (R:=PulseRoutePlace.DataRow 0 k m (b^2)) (fit k k m 0 b q c N)
      (localRun m k b q c F) :=
  RowMove.Matrix.isolated coeff F k (2^widthN (k+m)) (2^(0+1)) 1 b q c (fit k k m 0 b q c N)

theorem reference_clean (m k b q c : ℕ) (F : Circuit (N+1))
    (ts : List (Line m k b c × Line m k b c)) (hl : ts.length ≤ m) :
    PulseSparseBridge.transfer (rowBound m k b q c N) (reference m k b q c F) ts (zeros _) (zeros _) =
      (ts.map (fun i => PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F)
        i.1 i.2)).prod :=
  Reference.clean m (fit k k m 0 b q c N) _ ts hl

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Canonical
section

/-! Resolving the chronological address traversal as the physical product over occupied keys. -/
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

def atom (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) (i : Word p) :=
  let V := PulseSlot.Variable.Flex.port (widthN (k+m)) (b^2) (lift a)
  PulseSparseBridge.entry (fit k k m 0 b q c N) (localRun m k b q c F) (V z t i) (V w u i)

theorem canonical (hk : 0 < k) (hm : k ≤ m) (hl : l ≤ k) (b q : ℕ)
    (F : Circuit (N+1)) (a : Header c) (z w : Modes p (4*(2*c))) (t u : Source p 0 l) :
    rowKernel k (refBound hk hm hl b q c N) (reference m k b q c F) (lift a) z w t u =
      if Compatible (b^2) (request k t) z w t u then
        ∏ i ∈ occupied (request k t), atom m k b q F a z w t u i else 0 := by
  let s := addresses (request k t)
  have hs : s.toFinset = occupied (request k t) := by
    ext i
    simp [s,addresses]
  have hn : s.Nodup := by simp [s,addresses]
  have ht : s.length ≤ m := by
    rw [← List.toFinset_card_of_nodup hn,hs]
    exact (PulseSparse.occupied_le _).trans hm
  have hc := as_reference (shared hk hm hl).symm (b^2) (lift a) z w t u s
    (rowBound m k b q c N) (refBound hk hm hl b q c N) (reference m k b q c F)
  rw [rowKernel]
  split
  · rw [← hc,reference_clean _ _ _ _ _ _ _ (by
      rw [PulseSlot.Variable.Flex.stream,List.length_map];exact ht)]
    rw [PulseSlot.Variable.Flex.stream,List.map_map]
    change (s.map (atom m k b q F a z w t u)).prod = _
    rw [← List.prod_toFinset _ hn,hs]
  rfl

theorem isolated (m k b q : ℕ) (F : Circuit (N+1)) (a : Header c)
    (z w : Modes p (4*(2*c))) (t u : Source p 0 l) (i : Word p) (h : z i ≠ w i) :
    atom m k b q F a z w t u i = 0 := by
  apply off_diagonal m k b q c F
  intro he
  apply h
  exact (PulseSparsePlace.recover_signal (lift a) (z i)).symm.trans
    ((congrArg PulseSparsePlace.recover he).trans (PulseSparsePlace.recover_signal _ _))

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
