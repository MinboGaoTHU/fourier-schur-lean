import Reference.PulseGeneration.RouteInsertRateDense
import Reference.AlphabetCircuits.RestoreDense
import Reference.PulseGeneration.RouteSwitchMass
import Reference.AlphabetCircuits.ActiveKeysPulse

-- Digital Pulse Edge TM Book Gate Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint forward and inverse binary generation, circuit price and coherent action on the actual Flex state. -/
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

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

variable (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
include hm hk hp hb

theorem load_uniform :
    Generation.Uniform parameters _ (fun z => load (M z) (K z) (P z) (W z)) := by sorry

theorem erase_uniform :
    Generation.Uniform parameters _ (fun z => erase (M z) (K z) (P z) (W z)) := by sorry

theorem generated :
    let R₀ := fun z => room (M z) (K z) (P z) (W z)
    let U₀ := fun z => circuit (M z) (K z) (P z) (W z)
    Fast R₀ ∧ Generation.Uniform parameters R₀ U₀ ∧
    Generation.Uniform parameters R₀ (fun z => dagger (U₀ z)) ∧
    ∀ z, let m := M z
    let k := K z
    let p := P z
    let b := W z
    (U₀ z).length ≤ 2*(12*work m k p b+(half m p b+1)) ∧
    ∀ (I : Type) [Fintype I] (e : I → State p b m k) (c : I → ℂ),
      let x := ∑ i, c i • start (e i)
      let y := ∑ i, c i • finishState (e i)
      run (U₀ z) x = y ∧ run (dagger (U₀ z)) y = x := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Single Turing-machine printer for sparse setup and compacting inverse at arbitrary binary dimensions. -/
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

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

namespace Binary
def key (m k p b : ℕ) := Nat.pair m (Nat.pair k (Nat.pair p b))
def parse (z : ℕ) :=
  let u := z.unpair
  let t := u.2.unpair
  let v := t.2.unpair
  (u.1,t.1,v.1,v.2)
def width (z : ℕ) := room (parse z).1 (parse z).2.1 (parse z).2.2.1 (parse z).2.2.2
def program (z : ℕ) : Circuit (width z) :=
  circuit (parse z).1 (parse z).2.1 (parse z).2.2.1 (parse z).2.2.2

theorem printed :
    Fast width ∧ Generation.Uniform parameters width program ∧
      Generation.Uniform parameters width (fun z => dagger (program z)) := by sorry

theorem identifies (m k p b : ℕ) : width (key m k p b) = room m k p b ∧
    HEq (program (key m k p b)) (circuit m k p b) := by sorry

end Binary

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit cubic logarithmic factor for every ordinary gate of sparse expansion, selection and cleanup. -/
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

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

open Dispatch.Coordinate.Inline.Rates (sorter stable query lookup)
open PulseRoute (widthN)
def toll {β : Type} [CommSemiring β] (R : β) :=
  2*(12*((4+3*sorter R+3*(1+15*R)) + (2+4*R) + (lookup R+3*(8*R))) + ((2*R+2)+2*R))

theorem charge {R₀ : ℕ} (hn : 0 < n) (hm : m+k ≤ n) (hw : widthN (m+k) ≤ R₀)
    (hp : p+1 ≤ R₀) (hb : b ≤ R₀) :
    (circuit m k p b).length ≤ n * toll R₀ := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relabel a printed circuit by exchanging two disjoint, independently offset register fields. -/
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

def exchange (h : t+r ≤ s) (h₁ : s+r ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨Interlock.address s t r i.val,by unfold Interlock.address;split_ifs <;> omega⟩
  invFun i := ⟨Interlock.address s t r i.val,by unfold Interlock.address;split_ifs <;> omega⟩
  left_inv i := Fin.ext (Interlock.restore h i.val)
  right_inv i := Fin.ext (Interlock.restore h i.val)

theorem uniform (hs : Fast S₀) (ht : Fast T₀) (hr : Fast R₀) (hn : Fast N₀)
    (h : ∀ z, T₀ z+R₀ z ≤ S₀ z) (hu : ∀ z, S₀ z+R₀ z ≤ N₀ z)
    {D : ∀ z, Circuit (N₀ z)} (hc : Generation.Uniform parameters N₀ D) :
    Generation.Uniform parameters N₀ (fun z => relabel (exchange (h z) (hu z)) (D z)) := by sorry

theorem exchange_word {f : Bits r → Bits s} {g : Bits r → Bits n}
    (hf : Writes t f) (hg : Writes u g) (ht : t+r ≤ s) (hu : u+r ≤ n) (x y : Bits r) :
    let W := exchange (show t+r ≤ s+u by omega) (show s+u+r ≤ s+n by omega)
    transport W (ket (join (f x) (g y))) = ket (join (f y) (g x)) := by sorry

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Contiguous fields in a partially filled register, including fields of width zero. -/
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

def spread (x : Bits r) (i : ℕ) := if h : i < r then x ⟨i,h⟩ else false

def Holds (a : ℕ) (f : Bits r → ℕ → Bool) : Prop :=
  (∀ x (j : Fin r), f x (a+j.val) = x j) ∧
  (∀ x y i, i < a ∨ a+r ≤ i → f x i = f y i)
variable {f₀ : Bits r → ℕ → Bool} {y₀ : ℕ → Bool}

theorem Holds.writes (h : Holds a f₀) (s : ℕ) :
    Writes a (fun x (i : Fin s) => f₀ x i.val) := by sorry

theorem located (r : ℕ) : Holds 0 (@spread r) := by sorry

theorem Holds.prepend (h : Holds a f₀) (n : ℕ) (y₀ : ℕ → Bool) :
    Holds (n+a) (fun x => glue n y₀ (f₀ x)) := by sorry

theorem Holds.append (h : Holds a f₀) (hn : a+r ≤ n) (y₀ : ℕ → Bool) :
    Holds a (fun x => glue n (f₀ x) y₀) := by sorry

theorem Holds.cut (h : Holds a f₀) (hn : a+r ≤ n) :
    Holds a (fun x => GroupFlat.get n (f₀ x)) := by sorry

theorem spread_words (u : Fin m → Word w) :
    spread (r:=m*w) (fun i => words u i.val) = words u := by sorry

theorem spread_zeros (r : ℕ) : spread (zeros r) = (fun _ => false) := by sorry

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse output has the live word, oscillator samples and lane tags in three disjoint physical intervals. -/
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

def tableAt (m k p b : ℕ) := Feed.ports k p + half m p b + 1
def samplesAt (m k p b : ℕ) := tableAt m k p b + m*(p+1)
def slotsAt (m k p b : ℕ) := tableAt m k p b + size m p b

def scene (α : State p b m k) (x : Bits (Feed.ports k p)) (y : Bits (m*b))
    (z : Bits (m*(p+2))) : Bits (Feed.room m k p b) :=
  let e := sheet α
  let f := words (PulseSparse.keys (opened e).2.1)
  let t := glue (m*(p+1)) f (glue (m*b) (spread y) (fun _ => blocked e))
  GroupFlat.state (Feed.ports k p) (half m p b) (Feed.work m k p b) (spread x) (fun _ => false)
    (glue (size m p b) t (spread z))

def samples (e : PulseSparse.Frame p b m k) : Bits (m*b) :=
  fun i => words (fun j => ((opened e).2.1 j).2) i.val
def slots (e : PulseSparse.Frame p b m k) : Bits (m*(p+2)) :=
  fun i => words (Select.tag e) i.val
def first (α : State p b m k) := plain (source α.data.1)

theorem scene_eq (α : State p b m k) :
    Feed.finishState α = ket (scene α (first α) (samples (sheet α)) (slots (sheet α))) := by sorry

theorem room (m k p b : ℕ) :
    Feed.ports k p ≤ Feed.room m k p b ∧ samplesAt m k p b + m*b ≤ Feed.room m k p b ∧
      slotsAt m k p b + m*(p+2) ≤ Feed.room m k p b := by sorry

theorem writes_first (α : State p b m k) (y : Bits (m*b)) (z : Bits (m*(p+2))) :
    Writes 0 (fun x => scene α x y z) := by sorry

theorem writes_samples (α : State p b m k) (x : Bits (Feed.ports k p)) (z : Bits (m*(p+2))) :
    Writes (samplesAt m k p b) (fun y => scene α x y z) := by sorry

theorem writes_slots (α : State p b m k) (x : Bits (Feed.ports k p)) (y : Bits (m*b)) :
    Writes (slotsAt m k p b) (fun z => scene α x y z) := by sorry

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Letters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Connect selected keys and the retained letters to the actual two-pass routing array. -/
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

def addressAt (k p : ℕ) := Feed.ports k p + k
abbrev bank (k m p d n : ℕ) := Unpack.bank k m (p+1) 0 d n
def load (k m p d n : ℕ) (x : Bits (Feed.ports k p)) (z : Bits (m*(p+2))) :
    Bits (bank k m p d n) :=
  fun i => glue (addressAt k p) (spread x) (spread z) i.val

theorem load_room (k m p d n : ℕ) :
    Feed.ports k p ≤ bank k m p d n ∧ addressAt k p + m*(p+2) ≤ bank k m p d n := by sorry

theorem load_first (k m p d n : ℕ) (z : Bits (m*(p+2))) :
    Writes 0 (fun x => load k m p d n x z) := by sorry

theorem load_slots (k m p d n : ℕ) (x : Bits (Feed.ports k p)) :
    Writes (addressAt k p) (fun z => load k m p d n x z) := by sorry

theorem load_blank (k m p d n : ℕ) :
    load k m p d n (zeros _) (zeros _) = zeros _ := by sorry

theorem load_state (d n : ℕ) (α : State p b m k) :
    load k m p d n (first α) (slots (sheet α)) =
      Unpack.state d n (ActiveKeys.list (PulseRoute.slots (sheet α))) (source α.data.1) := by sorry

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Encode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse occupations are stored in the physical fanout matrix digit order. The re-encoding preserves vacuum exactly. -/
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

def planes (z : Word (4*κ)) : Planes 1 κ :=
  (fields (PulseSparse.unfuse z) false,fields (PulseSparse.unfuse z) true)
def pack (z : Word (4*κ)) : Word (bytes 1 κ) := bitsWord (code (planes z))

theorem code_pair {A B : Type} [Encoding A] [Encoding B] {x : A} {y : B}
    (hx : code x = zeros _) (hy : code y = zeros _) :
    code (x,y) = zeros _ := by sorry

theorem field_zero (κ : ℕ) :
    code (fun _ _ : Fin 1 => PulseSparsePlace.digit (0 : Word κ)) = zeros _ := by sorry

theorem planes_zero (κ : ℕ) : code (planes (κ:=κ) 0) = zeros _ := by sorry

theorem pack_bit (z : Word (4*κ)) (j : Fin (bytes 1 κ)) :
    (pack z).val.testBit j.val = code (planes z) j := by sorry

theorem pack_zero (κ : ℕ) : pack (κ:=κ) 0 = 0 := by sorry

theorem planes_inj : Function.Injective (planes (κ:=κ)) := by sorry

theorem pack_inj : Function.Injective (pack (κ:=κ)) := by sorry

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Matched
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The digit order does not affect sorting, selection, row placement, overflow or recovery. -/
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

def adjusted (x : Modes p (4*κ)) : Modes p (bytes 1 κ) := fun a => pack (x a)

theorem support_eq (x : Modes p (4*κ)) : support (adjusted x) = support x := by sorry

def prepared (β : State p (4*κ) m k) : State p (bytes 1 κ) m k :=
  ⟨adjusted β.z,β.data,by rw [support_eq]; exact β.bound⟩

theorem blocked_eq (β : State p (4*κ) m k) :
    blocked (sheet (prepared β)) = blocked (sheet β) := by sorry

theorem visible_eq (β : State p (4*κ) m k) :
    visible (sheet (prepared β)) = visible (sheet β) := by sorry

theorem row_eq (x : Modes p (4*κ)) (D : Finset (Word p)) (i : Fin m) :
    PulseSparse.rows m (adjusted x) D i = ((PulseSparse.rows m x D i).1, pack (PulseSparse.rows m x D i).2) := by sorry

theorem opened_eq (β : State p (4*κ) m k) (i : Fin m) :
    let z := (opened (sheet β)).2.1 i
    (opened (sheet (prepared β))).2.1 i = (z.1,pack z.2) := by sorry

theorem selected_eq (β : State p (4*κ) m k) (i : Fin m) :
    PulseSparse.selected (sheet (prepared β)) i = PulseSparse.selected (sheet β) i := by sorry

theorem slots_eq (β : State p (4*κ) m k) :
    PulseRoute.slots (sheet (prepared β)) = PulseRoute.slots (sheet β) := by sorry

theorem tag_eq (β : State p (4*κ) m k) :
    slots (sheet (prepared β)) = slots (sheet β) := by sorry

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Ordered
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Order the four physical words exactly as the processor reads them, without computing a noncanonical finite-type enumeration. -/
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

namespace Clock
open DigitalPulse.Edge.Binary.Order (axes)

def pack (z : Word (4*κ)) : Word (bytes 1 κ) := bitsWord (code (planes z) ∘ DigitalPulse.Edge.Binary.Order.axes 1 κ)

theorem pack_bit (z : Word (4*κ)) (j : Fin (bytes 1 κ)) :
    (pack z).val.testBit j.val = code (planes z) (DigitalPulse.Edge.Binary.Order.axes 1 κ j) := by sorry

theorem pack_zero (κ : ℕ) : pack (κ:=κ) 0 = 0 := by sorry

theorem pack_inj : Function.Injective (pack (κ:=κ)) := by sorry

theorem logical (x : Word (4*κ)) (j : Fin (bytes 1 κ)) :
    (pack x).val.testBit j.val = (Connect.pack x).val.testBit (DigitalPulse.Edge.Binary.Order.axes 1 κ j).val := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordered digits of the retained-clock interface transport the complete sparse table, preserving its masks and its dormant rows. -/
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

namespace Clock
def adjusted (x : Modes p (4*κ)) : Modes p (bytes 1 κ) := fun a => pack (x a)

theorem support_eq (x : Modes p (4*κ)) : support (adjusted x) = support x := by sorry

def prepared (β : State p (4*κ) m k) : State p (bytes 1 κ) m k :=
  ⟨adjusted β.z,β.data,by rw [support_eq]; exact β.bound⟩

theorem blocked_eq (β : State p (4*κ) m k) :
    blocked (sheet (prepared β)) = blocked (sheet β) := by sorry

theorem visible_eq (β : State p (4*κ) m k) :
    visible (sheet (prepared β)) = visible (sheet β) := by sorry

theorem row_eq (x : Modes p (4*κ)) (D : Finset (Word p)) (i : Fin m) :
    PulseSparse.rows m (adjusted x) D i = ((PulseSparse.rows m x D i).1, pack (PulseSparse.rows m x D i).2) := by sorry

theorem opened_eq (β : State p (4*κ) m k) (i : Fin m) :
    let z := (opened (sheet β)).2.1 i
    (opened (sheet (prepared β))).2.1 i = (z.1,pack z.2) := by sorry

theorem selected_eq (β : State p (4*κ) m k) (i : Fin m) :
    PulseSparse.selected (sheet (prepared β)) i = PulseSparse.selected (sheet β) i := by sorry

theorem slots_eq (β : State p (4*κ) m k) :
    PulseRoute.slots (sheet (prepared β)) = PulseRoute.slots (sheet β) := by sorry

theorem tag_eq (β : State p (4*κ) m k) :
    slots (sheet (prepared β)) = slots (sheet β) := by sorry

def matrix (β : State p (4*κ) m k) (i : Fin m) : Planes 1 κ :=
  planes ((opened (sheet β)).2.1 i).2

theorem ordered (β : State p (4*κ) m k) :
    samples (sheet (prepared β)) = ClockLift.bundle (ClockLift.arrays (matrix β)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Plate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The right register contains the actual retained clock, the exact sampled oscillator inputs and the batched query tape. -/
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

namespace Clock

abbrev digits (c : ℕ) := bytes 1 (2*c)
abbrev start (s n c : ℕ) := s+n*span c
abbrev top (s n m c : ℕ) := ClockLift.Active.offset s n m 1 c + m*ClockLift.Cell.head 1 c
abbrev width (s n m k p c d h : ℕ) := top s n m c + bank k m p d h

def clock (v : Bits s) (z : Bits (n*span c)) (t : Bits (m*digits c)) :
    Bits (top s n m c) :=
  let a := join (join v z) t
  let b := join a (zeros (m*(span c+digits c)))
  join (join b (zeros 1)) (zeros (m*ClockLift.Cell.head 1 c))

def plate (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (x : Bits (Feed.ports k p)) (t : Bits (m*digits c)) (y : Bits (m*(p+2))) :
    Bits (width s n m k p c d h) :=
  join (clock v z t) (load k m p d h x y)

theorem top_room (s n m c : ℕ) : start s n c + m*digits c ≤ top s n m c := by sorry

theorem clock_ket (v : Bits s) (z : Bits (n*span c)) (B : Fin m → Planes 1 (2*c)) :
    Coherent.withPort v z B = ket (clock v z (ClockLift.bundle (ClockLift.arrays B))) := by sorry

theorem programmed (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (x : Bits (Feed.ports k p)) (y : Bits (m*(p+2))) :
    Writes (start s n c) (fun t => plate d h v z x t y) := by sorry

theorem lettering (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (t : Bits (m*digits c)) (y : Bits (m*(p+2))) :
    Writes (top s n m c) (fun x : Bits (Feed.ports k p) => plate d h v z x t y) := by sorry

theorem addressing (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (x : Bits (Feed.ports k p)) (t : Bits (m*digits c)) :
    Writes (top s n m c + addressAt k p)
      (fun y : Bits (m*(p+2)) => plate d h v z x t y) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Three explicit exchanges move masked data, planes and request tags into the printed processor and restore all three ports. -/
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

namespace Clock

abbrev leftRoom (m k p c : ℕ) := Feed.room m k p (digits c)
abbrev total (s n m k p c d h : ℕ) := leftRoom m k p c + width s n m k p c d h

def moveAt {t u r : ℕ} (ht : t+r ≤ s) (hu : u+r ≤ n) :=
  exchange (show t+r ≤ s+u by omega) (show s+u+r ≤ s+n by omega)

def sendWord (s n m k p c d h : ℕ) : Equiv.Perm (Fin (total s n m k p c d h)) :=
  moveAt ((Nat.zero_add _).trans_le (room m k p (digits c)).1)
    (Nat.add_le_add_left (load_room k m p d h).1 (top s n m c))

def sendPlane (s n m k p c d h : ℕ) : Equiv.Perm (Fin (total s n m k p c d h)) :=
  moveAt (room m k p (digits c)).2.1
    ((top_room s n m c).trans (Nat.le_add_right _ (bank k m p d h)))

def sendKeys (s n m k p c d h : ℕ) : Equiv.Perm (Fin (total s n m k p c d h)) :=
  moveAt (room m k p (digits c)).2.2
    ((Nat.add_assoc (top s n m c) (addressAt k p) _).trans_le
      (Nat.add_le_add_left (load_room k m p d h).2 _))

def turn (s n m k p c d h : ℕ) : Space (total s n m k p c d h) ≃ₗᵢ[ℂ]
    Space (total s n m k p c d h) :=
  ((transport (sendKeys s n m k p c d h)).trans
    (transport (sendPlane s n m k p c d h))).trans (transport (sendWord s n m k p c d h))

def left (δ : State p (4*(2*c)) m k) :=
  scene (prepared δ) (zeros _) (zeros _) (zeros _)
def blank (m k p d h : ℕ) (v : Bits s) (z : Bits (n*span c)) :=
  plate (m:=m) (k:=k) (p:=p) d h v z (zeros _) (zeros _) (zeros _)

theorem turn_ket (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (δ : State p (4*(2*c)) m k) (x : Bits (Feed.ports k p)) (t : Bits (m*digits c))
    (y : Bits (m*(p+2))) :
    turn s n m k p c d h (ket (join (left δ) (plate d h v z x t y))) =
      ket (join (scene (prepared δ) x t y) (blank m k p d h v z)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugating the two-pass processor by the actual sparse setup. Its input is the compressed table and a masked word. -/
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

namespace Clock

def route (s n m k p c d h : ℕ) (U : Circuit (width s n m k p c d h)) :
    Circuit (total s n m k p c d h) :=
  relabel (sendWord s n m k p c d h)
    (relabel (sendPlane s n m k p c d h)
      (relabel (sendKeys s n m k p c d h) (beside (leftRoom m k p c) U)))

def setup (s n m k p c d h : ℕ) : Circuit (total s n m k p c d h) :=
  place (flat _ (width s n m k p c d h)) (Feed.circuit m k p (digits c))

def sweep (s n m k p c d h : ℕ) (U : Circuit (width s n m k p c d h)) :=
  let V := setup s n m k p c d h
  V ++ route s n m k p c d h U ++ dagger V

def storedState (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k) :=
  slot (flat (leftRoom m k p c) (width s n m k p c d h)) (blank m k p d h v z)
    (Feed.start (prepared δ))

def placed (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k) :=
  Tape.attach (withPort v z (matrix δ))
    (ket (Unpack.state d h (ActiveKeys.list (PulseRoute.slots (sheet δ))) (source δ.data.1)))

def link (s n m k p c d h : ℕ) (x : Bits (leftRoom m k p c))
    (y : Space (width s n m k p c d h)) :=
  turn s n m k p c d h (tagged x y)

theorem paired (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k) :
    run (setup s n m k p c d h) (storedState d h v z δ) =
      link s n m k p c d h (left δ) (placed d h v z δ) := by sorry

theorem process (U : Circuit (width s n m k p c d h)) (x : Bits (leftRoom m k p c))
    (y : Space (width s n m k p c d h)) :
    run (route s n m k p c d h U) (link s n m k p c d h x y) =
      link s n m k p c d h x (run U y) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two arbitrary superpositions undergo the printed stable sort, grouped processor and inverse compaction. -/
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

namespace Clock

def stage (s n m k p c d h : ℕ) (U : Circuit (width s n m k p c d h)) :=
  Unpack.print (top s n m c) (Unpack.fits k m (p+1) 0 d h) U

def restore (s n m k p c d h : ℕ) :=
  transport (Window.along (top s n m c) (Unpack.wires (Unpack.fits k m (p+1) 0 d h)))

def sorted (d h : ℕ) (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k) :=
  Window.input h d (ActiveKeys.list (PulseRoute.slots (sheet δ))) (source δ.data.1)
    (withPort v z (matrix δ))

def held (s n m k p c d h : ℕ) (x : Bits (leftRoom m k p c))
    (y : Space (width s n m k p c d h)) :=
  link s n m k p c d h x (restore s n m k p c d h y)

def execute (s n m k p c d h : ℕ) (U : Circuit (width s n m k p c d h)) :=
  sweep s n m k p c d h (stage s n m k p c d h U)
def inspect (s n m k p c d h : ℕ) (V : Circuit (width s n m k p c d h)) :=
  setup s n m k p c d h ++ route s n m k p c d h (stage s n m k p c d h V)

theorem verified (U V : Circuit (width s n m k p c d h))
    (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k) :
    let X := storedState d h v z δ
    let Y := sorted d h v z δ
    let C := execute s n m k p c d h U
    let E := inspect s n m k p c d h V
    let F := held s n m k p c d h (left δ)
    run E X = F (run V Y) ∧ run E (run C X) = F (run V (run U Y)) := by sorry

theorem distance_eq (U : Circuit (width s n m k p c d h))
    (v : ι → Bits s) (z : Bits (n*span c)) (x : ι → State p (4*(2*c)) m k) (f g : ι → ℂ) :
    distance (execute s n m k p c d h U) (fun i => storedState d h (v i) z (x i)) f g =
      distance (beside (leftRoom m k p c) U)
        (fun i => tagged (left (x i)) (sorted d h (v i) z (x i))) f g := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Offsets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary offsets of every interval, including zero-length fields and large masked words. -/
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

variable {H₀ D₀ : ℕ → ℕ}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hc : Fast C) (hd : Fast D₀) (hh : Fast H₀)

namespace Clock

include hc in theorem digits_fast : Fast (fun z => digits (C z)) := by
  simp only [digits,Fan.bytes_eq,one_pow,one_mul]
  exact fmul (fast_const 4) (fmul (fast_const 2) hc)

include hs hn hc in theorem start_fast :
    Fast (fun z => start (S₀ z) (N₀ z) (C z)) :=
  fadd hs (fmul hn (Port.span_fast hc))

include hs hn hm hc in theorem top_fast :
    Fast (fun z => top (S₀ z) (N₀ z) (M z) (C z)) :=
  fadd (fadd (fadd (fadd (start_fast hs hn hc) (fmul hm (digits_fast hc)))
    (fmul hm (fadd (Port.span_fast hc) (digits_fast hc)))) (fast_const 1))
    (fmul hm (ClockLift.Cell.head_fast (fast_const 1) hc))

include hk hm hp hd hh in theorem bank_fast :
    Fast (fun z => bank (K z) (M z) (P z) (D₀ z) (H₀ z)) :=
  fadd (GroupFlat.room_fast hk hm (fadd hp (fast_const 1)) (fast_const 0) hd) hh

include hm hk hp hc in theorem left_fast :
    Fast (fun z => leftRoom (M z) (K z) (P z) (C z)) :=
  Feed.room_fast hm hk hp (digits_fast hc)

include hm hk hp hc in theorem tableAt_fast :
    Fast (fun z => tableAt (M z) (K z) (P z) (digits (C z))) :=
  fadd (fadd (Feed.ports_fast hk hp) (Feed.half_fast hm hp (digits_fast hc))) (fast_const 1)

include hm hk hp hc in theorem samplesAt_fast :
    Fast (fun z => samplesAt (M z) (K z) (P z) (digits (C z))) :=
  fadd (tableAt_fast hm hk hp hc) (prefix_fast hm hp)

include hm hk hp hc in theorem slotsAt_fast :
    Fast (fun z => slotsAt (M z) (K z) (P z) (digits (C z))) :=
  fadd (tableAt_fast hm hk hp hc) (size_fast hm hp (digits_fast hc))

include hs hn hm hk hp hc hd hh
theorem width_fast :
    Fast (fun z => width (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z)) := by sorry

theorem total_fast :
    Fast (fun z => total (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform printer for the entire sparse wrapper around any printed grouped stage. -/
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

variable {H₀ D₀ : ℕ → ℕ}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hc : Fast C) (hd : Fast D₀) (hh : Fast H₀)

variable {D : ∀ z, Circuit (Clock.width (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z))}
include hs hn hm hk hp hc hd hh

namespace Clock

theorem setup_uniform :
    Generation.Uniform parameters _ (fun z => setup (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z)) := by sorry

theorem stage_uniform (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => stage (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (D z)) := by sorry

theorem route_uniform (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => route (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (D z)) := by sorry

theorem generated (hD : Generation.Uniform parameters _ D) :
    let A := fun z => total (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z)
    let U := fun z => execute (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (D z)
    Fast A ∧ Generation.Uniform parameters A U ∧
      Generation.Uniform parameters A (fun z => dagger (U z)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Prices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No additional recursive calls from routing. A cubic logarithmic factor covers both directions and the complete sparse overhead. -/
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

namespace Clock

theorem gates (U : Circuit (width s n m k p c d h)) :
    (execute s n m k p c d h U).length =
      U.length + 2*(Feed.circuit m k p (digits c)).length := by sorry

theorem inverted_gates (U : Circuit (width s n m k p c d h)) :
    (dagger (execute s n m k p c d h U)).length =
      (dagger U).length + 2*(Feed.circuit m k p (digits c)).length := by sorry

theorem charged {R₁ L₁ : ℕ} (hn : 0 < L₁) (hm : m+k ≤ L₁) (hw : PulseRoute.widthN (m+k) ≤ R₁)
    (hp : p+1 ≤ R₁) (hb : digits c ≤ R₁) (U : Circuit (width s n m k p c d h)) :
    let V := execute s n m k p c d h U
    V.length ≤ U.length + 2*(L₁ * Feed.toll R₁) ∧
    (dagger V).length ≤ (dagger U).length + 2*(L₁ * Feed.toll R₁) := by sorry

open Guard (Trace)
theorem tracked {U : Circuit (width s n m k p c d h)} {F : Circuit N} (hU : Trace F U j) :
    Trace F (execute s n m k p c d h U) j := by sorry

theorem backwards {U : Circuit (width s n m k p c d h)} {F : Circuit N} (hU : Trace F U j) :
    Trace (dagger F) (dagger (execute s n m k p c d h U)) j := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual row processor with its matrix circuit F, retained clock index, selected sparse requests, stable grouping and compaction. -/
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

namespace Clock

abbrev trail (m k b q c N : ℕ) := m*spanAt k m k 0 b q c N
abbrev extent (s n m k p b q c N : ℕ) := total s n m k p c (b^2) (trail m k b q c N)

def engine (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    Circuit (width s n m k p c (b^2) (trail m k b q c N)) :=
  Coherent.stage k k (p+1) 0 b q c (fan s 1 c hm i) F

def pulse (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    Circuit (extent s n m k p b q c N) :=
  execute s n m k p c (b^2) (trail m k b q c N) (engine s k p b q c hm i F)

def startAt (b q N : ℕ) (v : Bits s) (z : Bits (n*span c)) (δ : State p (4*(2*c)) m k) :=
  storedState (b^2) (trail m k b q c N) v z δ

theorem calls (s k p b q c : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    Trace F (pulse s k p b q c hm i F) (m*q) ∧
    Trace (dagger F) (dagger (pulse s k p b q c hm i F)) (m*q) := by sorry

theorem expense {R₁ L₁ : ℕ} (hn : 0 < L₁) (hl : m+k ≤ L₁) (hw : widthN (m+k) ≤ R₁)
    (hp : p+1 ≤ R₁) (hb : digits c ≤ R₁) (s b q : ℕ)
    (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    let U := engine s k p b q c hm i F
    let V := pulse s k p b q c hm i F
    V.length ≤ U.length + 2*(L₁ * Feed.toll R₁) ∧
    (dagger V).length ≤ (dagger U).length + 2*(L₁ * Feed.toll R₁) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pulse TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full forward and inverse printers at arbitrary binary dimensions and retained time index. The only circuit argument is the row matrix engine. -/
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

namespace Clock

variable {B₁ Q₁ J₁ : ℕ → ℕ}
variable {I₁ : ∀ z, Fin (N₀ z)} {F₁ : ∀ z, Circuit (J₁ z+1)}
variable (hs : Fast S₀) (hn : Fast N₀) (hm : Fast M) (hk : Fast K) (hp : Fast P)
variable (hb : Fast B₁) (hq : Fast Q₁) (hc : Fast C) (hj : Fast J₁)
variable (hm₁ : ∀ z, 1 ≤ M z) (hq₁ : ∀ z, 1 ≤ Q₁ z)
variable (hi : Fast (fun z => (I₁ z).val)) (hf : Generation.Uniform parameters _ F₁)
include hs hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf

theorem engine_issued :
    Generation.Uniform parameters _ (fun z =>
      engine (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (F₁ z)) := by sorry

theorem pulse_issued :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (J₁ z)
    let U₁ := fun z => pulse (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (F₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The real pulse is exposed to the simultaneous row multiplication on every actual masked sparse branch, without fixing a request tape. -/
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

def keys (δ : State p (4*(2*c)) m k) :=
  ActiveKeys.list (PulseRoute.slots (sheet δ))

def sample (b q N : ℕ) (a : Header c) (δ : State p (4*(2*c)) m k) :=
  Coherent.rows (Nat.le_refl k) b q N (keys δ) (source δ.data.1) (lift a) (matrix δ)

def batch (m k b q c : ℕ) (F : Circuit (N+1)) :=
  RowMove.Matrix.batch coeff m k (2^widthN (k+m)) (2^(0+1)) 1 b q c F

def embed (b q N : ℕ) (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (δ : State p (4*(2*c)) m k) (J : Space (m*Dispatch.frame k m k 0 b q c N)) :=
  held s n m k p c (b^2) (trail m k b q c N) (left δ)
    (Coherent.flag k b q c N (keys δ) (source δ.data.1)
      (Coherent.carried v z a (matrix δ)) J)

def reveal (s k p b q c N : ℕ) (hm : 1 ≤ m) (i : Fin n) :=
  inspect s n m k p c (b^2) (trail m k b q c N)
    (Coherent.observe k k (p+1) 0 b q c N (fan s 1 c hm i))

def inspectStage (s k p b q c N : ℕ) (hm : 1 ≤ m) (i : Fin n) :
    Circuit (width s n m k p c (b^2) (trail m k b q c N)) :=
  Coherent.observe k k (p+1) 0 b q c N (fan s 1 c hm i)

def rowEmbed (b q N : ℕ) (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (δ : State p (4*(2*c)) m k) (J : Space (m*Dispatch.frame k m k 0 b q c N)) :=
  Coherent.flag k b q c N (keys δ) (source δ.data.1) (Coherent.carried v z a (matrix δ)) J

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Measured
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual matrix and retained-clock action inside the sparse sorting window. -/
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
theorem measured (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (δ : State p (4*(2*c)) m k) :
    let U := engine s k p b q c hm i F
    let E := inspectStage s k p b q c N hm i
    let x := sorted (b^2) (trail m k b q c N) v z δ
    let t := sample b q N a δ
    let T := rowEmbed b q N v z a δ
    run E x = T t ∧ run E (run U x) = T (run (batch m k b q c F) t) := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Acted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Restore and re-expose the actual sparse pulse, on every simultaneous superposition of words, clock data and elementary oscillator states. -/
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
theorem acted (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v : Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (δ : State p (4*(2*c)) m k) :
    let U := pulse s k p b q c hm i F
    let E := reveal s k p b q c N hm i
    let x := startAt b q N v z δ
    let t := sample b q N a δ
    let T := embed b q N v z a δ
    run E x = T t ∧ run E (run U x) = T (run (batch m k b q c F) t) := by sorry

theorem joint (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v : ι → Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x : ι → State p (4*(2*c)) m k) (f g : ι → ℂ) :
    let T := fun j => embed b q N (v j) z a (x j)
    let J := fun j => sample b q N a (x j)
    let B := batch m k b q c F
    distance (pulse s k p b q c hm i F) (fun j => startAt b q N (v j) z (x j)) f g =
      ‖(∑ j, f j • T j (run B (J j))) - ∑ j, g j • T j (J j)‖ := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Dynamic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact orthogonality with changing sparse request tables. Both header and request equality are proved from the physical addresses. -/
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

open PulseRoute (Source)
open Window (fixed)
theorem fixed_query {x y : Source p w k} {a b : Requests p m}
    (h : fixed d a x = fixed d b y) : a = b := by sorry

theorem same_fixed (B : ℕ) (a b : Requests p m) (x y : Source p w k) :
    fixed B a x = fixed B b y ↔ (PulseRoute.bank B a x).1 = (PulseRoute.bank B b y).1 := by sorry

theorem flags (K b q c N : ℕ) (a e : Requests p m) (x y : Source p w k) (u v : Bits s)
    (V W : Space (m * Dispatch.frame k m K w b q c N)) :
    ⟪Coherent.flag K b q c N a x u V,Coherent.flag K b q c N e y v W⟫_ℂ =
      if (PulseRoute.bank (b^2) a x).1 = (PulseRoute.bank (b^2) e y).1 then
        if u = v then ⟪V,W⟫_ℂ else 0 else 0 := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inner products of the live sparse branches retain exactly the table keys, blocked bit, spare word, sampled field and grouping header. -/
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

def same (b : ℕ) (v w : Bits s) (x y : State p (4*(2*c)) m k) : Prop :=
  left x = left y ∧
    (PulseRoute.bank (b^2) (keys x) (source x.data.1)).1 =
      (PulseRoute.bank (b^2) (keys y) (source y.data.1)).1 ∧
    v = w ∧ matrix x = matrix y

theorem inner_held (d h : ℕ) (x y : Bits (leftRoom m k p c))
    (V W : Space (width s n m k p c d h)) :
    ⟪held s n m k p c d h x V,held s n m k p c d h y W⟫_ℂ =
      if x = y then ⟪V,W⟫_ℂ else 0 := by sorry

theorem ite_chain (A B D : Prop) [Decidable A] [Decidable B] [Decidable D] [Decidable (A ∧ B ∧ D)]
    (x : ℂ) : (if A then if B then if D then x else 0 else 0 else 0) =
      if A ∧ B ∧ D then x else 0 := by sorry

theorem gram (b q N : ℕ) (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (x y : State p (4*(2*c)) m k) (V W : Space (m*Dispatch.frame k m k 0 b q c N)) :
    ⟪embed b q N v z a x V,embed b q N w z a y W⟫_ℂ =
      if same b v w x y then ⟪V,W⟫_ℂ else 0 := by sorry

omit [Fintype ι] in
theorem exact_compare (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v : ι → Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x : ι → State p (4*(2*c)) m k) :
    let U := pulse s k p b q c hm i F
    let E := fun j => startAt b q N (v j) z (x j)
    let B := batch m k b q c F
    let J := fun j => sample b q N a (x j)
    ∀ r t, ⟪E t,run U (E r)⟫_ℂ =
      if same b (v t) (v r) (x t) (x r) then ⟪J t,run B (J r)⟫_ℂ else 0 := by sorry

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
