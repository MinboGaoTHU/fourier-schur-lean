import FourierSchur.PulseGeneration.RouteInsertRateDense
import FourierSchur.AlphabetCircuits.RestoreDense
import FourierSchur.PulseGeneration.RouteSwitchMass
import FourierSchur.AlphabetCircuits.ActiveKeysPulse

-- Digital Pulse Edge TM Book Gate Uniform
section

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
    Generation.Uniform parameters _ (fun z => load (M z) (K z) (P z) (W z)) := by
  have h := TMPair.unpair.fst
  exact GroupFlat.uniform (ports_fast hk hp) (half_fast hm hp hb)
    (effort_fast hm hk hp hb) (work_fast hm hk hp hb)
    (R:=fun z => opening (M z) (K z) (P z) (W z))
    (O:=fun z => openBits (M z) (K z) (P z) (W z))
    (opening_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (opened_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (fun z => (opening_valid _ _ _ _).1) (fun z => (opening_valid _ _ _ _).2)
    (fun z => Nat.le_add_right _ _)

theorem erase_uniform :
    Generation.Uniform parameters _ (fun z => erase (M z) (K z) (P z) (W z)) := by
  have h := TMPair.unpair.fst
  exact GroupFlat.uniform (ports_fast hk hp) (half_fast hm hp hb)
    (releaseCost_fast hm hp hb) (work_fast hm hk hp hb)
    (R:=fun z => closing (M z) (K z) (P z) (W z))
    (O:=fun z => closeBits (M z) (K z) (P z) (W z))
    (closing_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (closed_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (fun z => (closing_valid _ _ _ _).1) (fun z => (closing_valid _ _ _ _).2)
    (fun z => Nat.le_add_left _ _)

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
      run (U₀ z) x = y ∧ run (dagger (U₀ z)) y = x := by
  have ha := load_uniform hm hk hp hb
  have ht := GroupFlat.swapped_uniform (ports_fast hk hp) (half_fast hm hp hb)
    (work_fast hm hk hp hb) (erase_uniform hm hk hp hb)
  have hc := TMAdjoint.uniform_append ha ht
  refine ⟨room_fast hm hk hp hb,hc,TMAdjoint.uniform_dagger hc,?_⟩
  intro z m k p b
  exact ⟨gates m k p b, fun _ _ e c => coherent e c⟩

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Binary
section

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
      Generation.Uniform parameters width (fun z => dagger (program z)) := by
  have ht := TMPair.unpair.comp TMPair.unpair.snd
  have hv := TMPair.unpair.comp ht.snd
  have h := generated (M:=fun z => (parse z).1) (K:=fun z => (parse z).2.1)
    (P:=fun z => (parse z).2.2.1) (W:=fun z => (parse z).2.2.2)
    TMPair.unpair.fst ht.fst hv.fst hv.snd
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem identifies (m k p b : ℕ) : width (key m k p b) = room m k p b ∧
    HEq (program (key m k p b)) (circuit m k p b) := by
  have h : parse (key m k p b) = (m,k,p,b) := by simp only [parse,key,Nat.unpair_pair]
  suffices ∀ v : ℕ × ℕ × ℕ × ℕ, v = (m,k,p,b) →
      room v.1 v.2.1 v.2.2.1 v.2.2.2 = room m k p b ∧
      HEq (circuit v.1 v.2.1 v.2.2.1 v.2.2.2) (circuit m k p b) from this _ h
  rintro _ rfl
  exact ⟨rfl,HEq.rfl⟩

end Binary

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Charge
section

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
    (circuit m k p b).length ≤ n * toll R₀ := by
  have h₁ := stable (k:=p+1) (b:=b) hn hm hw (by omega)
  have h₂ := stable (k:=p+1) (b:=b) hn (by omega : m ≤ n)
    ((Nat.clog_mono_right 2 (by omega : m+1 ≤ m+k+1)).trans hw) (by
      have ht : widthN m ≤ widthN (m+k) := Nat.clog_mono_right 2 (by omega)
      omega)
  have h₃ : ∀ u ≤ R₀, ∀ v ≤ n, chunk p b u*v ≤ n*(1+15*R₀) := by
    intro u hu v hv
    rw [mul_comm n]
    exact Nat.mul_le_mul (by unfold chunk stride; omega) hv
  have h₄ : updateCost m p b ≤ n*(1+15*R₀) := by
    have h : 1+7*(p+1) ≤ (1+7*(p+1))*m ∨ m = 0 := by
      by_cases he : m = 0
      · exact Or.inr he
      exact Or.inl (Nat.le_mul_of_pos_right _ (by omega))
    rcases h with h|h
    · have t := h₃ _ hp m (by omega)
      rw [chunk,add_mul] at t
      unfold updateCost
      omega
    · rw [updateCost,h,Nat.mul_zero]
      exact le_trans (by omega : _ ≤ 1+15*R₀) (Nat.le_mul_of_pos_left _ hn)
  have h₅ := h₃ _ hp _ hm
  have h₆ := h₃ _ hb m (by omega)
  have h₇ : size m p b + 1 ≤ n*(2*R₀+2) := by
    have hu := Nat.mul_le_mul (show m ≤ n by omega) hp
    have hv := Nat.mul_le_mul (show m ≤ n by omega) hb
    unfold size
    rw [mul_add n,← mul_assoc n,mul_comm n 2,mul_assoc]
    omega

  have hc : fee k p ≤ n*(2+4*R₀) := by
    rw [fee,mul_add n,mul_comm n (4*R₀)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hn) (Nat.mul_le_mul (by omega) (by omega))
  have ht : Select.step m p ≤ n*(8*R₀) := by
    rw [Select.step,mul_comm n]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hq : Select.charge k m p ≤ n*lookup R₀ := by
    apply le_trans (Nat.le_add_right _ (4*(p+1)*m))
    exact query (k:=k) (m:=m) (p:=p+1) (b:=p+1) hn (by omega)
      (by rw [Nat.add_comm k m]; exact hw) (by omega) hp (by omega)
  have hy : m*(p+2) ≤ n*(2*R₀) := Nat.mul_le_mul (by omega) (by omega)
  have he : n * toll R₀ =
      2*(12*((4*n+3*(n*sorter R₀)+3*(n*(1+15*R₀))) + n*(2+4*R₀)
        + (n*lookup R₀ + 3*(n*(8*R₀)))) + n*(2*R₀+2) + n*(2*R₀)) := by
    unfold toll; ring
  refine (gates _ _ _ _).trans ?_
  rw [he]
  unfold work effort issueCost expandCost enterCost releaseCost finishCost Select.time half
  omega

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Exchange
section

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
    Generation.Uniform parameters N₀ (fun z => relabel (exchange (h z) (hu z)) (D z)) :=
  ClockLift.Stripe.uniform (fun z => exchange (h z) (hu z))
    (fun z => Interlock.address (S₀ z) (T₀ z) (R₀ z)) (Interlock.cross_fast hs ht hr)
    (fun _ _ => rfl) hn hc

theorem exchange_word {f : Bits r → Bits s} {g : Bits r → Bits n}
    (hf : Writes t f) (hg : Writes u g) (ht : t+r ≤ s) (hu : u+r ≤ n) (x y : Bits r) :
    let W := exchange (show t+r ≤ s+u by omega) (show s+u+r ≤ s+n by omega)
    transport W (ket (join (f x) (g y))) = ket (join (f y) (g x)) := by
  intro W
  rw [transport_ket]
  refine congrArg ket (bits_ext ?_ ?_)
  · intro i
    rw [Function.comp_apply,join_left]
    by_cases hi : t ≤ i.val ∧ i.val < t+r
    · let j : Fin r := ⟨i.val-t,by omega⟩
      let z : Fin n := ⟨u+j.val,by omega⟩
      have he : i.val = t+j.val := (Nat.add_sub_of_le hi.1).symm
      have hw : W.symm (left s n i) = right s n z := by
        apply Fin.ext
        change Interlock.address (s+u) t r i.val = s+(u+j.val)
        rw [he,Interlock.moved (by omega),Nat.add_assoc]
      rw [hw,join_right,hf.1 y i j he,hg.1 y z j rfl]
    have hw : W.symm (left s n i) = left s n i := by
      apply Fin.ext
      change Interlock.address (s+u) t r i.val = i.val
      unfold Interlock.address;split_ifs <;> omega
    rw [hw,join_left,hf.2 x y i (by omega)]
  intro i
  rw [Function.comp_apply,join_right]
  by_cases hi : u ≤ i.val ∧ i.val < u+r
  · let j : Fin r := ⟨i.val-u,by omega⟩
    let z : Fin s := ⟨t+j.val,by omega⟩
    have he : i.val = u+j.val := (Nat.add_sub_of_le hi.1).symm
    have hw : W.symm (right s n i) = left s n z := by
      apply Fin.ext
      change Interlock.address (s+u) t r (s+i.val) = t+j.val
      rw [he,← Nat.add_assoc,Interlock.sent (by omega)]
    rw [hw,join_left,hg.1 x i j he,hf.1 x z j rfl]
  have hw : W.symm (right s n i) = right s n i := by
    apply Fin.ext
    change Interlock.address (s+u) t r (s+i.val) = s+i.val
    unfold Interlock.address;split_ifs <;> omega
  rw [hw,join_right,hg.2 y x i (by omega)]

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Fields
section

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
    Writes a (fun x (i : Fin s) => f₀ x i.val) :=
  ⟨fun x i j he => (congrArg (f₀ x) he).trans (h.1 x j), fun x y i hi => h.2 x y i.val hi⟩

theorem located (r : ℕ) : Holds 0 (@spread r) := by
  refine ⟨fun x j => ?_, fun x y i hi => ?_⟩
  · simp only [Nat.zero_add,spread,dif_pos j.isLt]
  · rw [spread,spread,dif_neg (by omega),dif_neg (by omega)]

theorem Holds.prepend (h : Holds a f₀) (n : ℕ) (y₀ : ℕ → Bool) :
    Holds (n+a) (fun x => glue n y₀ (f₀ x)) := by
  refine ⟨fun x j => ?_, fun x y i hi => ?_⟩
  · dsimp only
    rw [glue,if_neg (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,h.1]
  · dsimp only
    rw [glue,glue]
    split
    · rfl
    exact h.2 x y _ (by omega)

theorem Holds.append (h : Holds a f₀) (hn : a+r ≤ n) (y₀ : ℕ → Bool) :
    Holds a (fun x => glue n (f₀ x) y₀) := by
  refine ⟨fun x j => ?_, fun x y i hi => ?_⟩
  · dsimp only
    rw [glue,if_pos (by omega),h.1]
  · dsimp only
    rw [glue,glue]
    split
    · exact h.2 x y _ hi
    rfl

theorem Holds.cut (h : Holds a f₀) (hn : a+r ≤ n) :
    Holds a (fun x => GroupFlat.get n (f₀ x)) := by
  refine ⟨fun x j => ?_, fun x y i hi => ?_⟩
  · dsimp only
    rw [GroupFlat.get,if_pos (by omega),h.1]
  · dsimp only
    rw [GroupFlat.get,GroupFlat.get]
    split
    · exact h.2 x y _ hi
    rfl

theorem spread_words (u : Fin m → Word w) :
    spread (r:=m*w) (fun i => words u i.val) = words u := by
  funext i
  by_cases h : i < m*w
  · rw [spread,dif_pos h]
  rw [spread,dif_neg h]
  rw [words,dif_neg h]

theorem spread_zeros (r : ℕ) : spread (zeros r) = (fun _ => false) := by
  funext i
  unfold spread;split <;> rfl

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Window
section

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
    Feed.finishState α = ket (scene α (first α) (samples (sheet α)) (slots (sheet α))) := by
  unfold scene samples slots first plain Feed.ports Unpack.raw
  rw [spread_words,spread_words,spread_words]
  rfl

theorem room (m k p b : ℕ) :
    Feed.ports k p ≤ Feed.room m k p b ∧ samplesAt m k p b + m*b ≤ Feed.room m k p b ∧
      slotsAt m k p b + m*(p+2) ≤ Feed.room m k p b := by
  unfold samplesAt slotsAt tableAt Feed.room GroupFlat.width flatWidth scratchSize half size
  omega

theorem writes_first (α : State p b m k) (y : Bits (m*b)) (z : Bits (m*(p+2))) :
    Writes 0 (fun x => scene α x y z) := by
  unfold scene GroupFlat.state
  refine Holds.writes ?_ _
  refine Holds.append ?_ (n:=Feed.ports k p + half m p b + 1) (by omega) _
  exact (located _).append (by omega) _

theorem writes_samples (α : State p b m k) (x : Bits (Feed.ports k p)) (z : Bits (m*(p+2))) :
    Writes (samplesAt m k p b) (fun y => scene α x y z) := by
  unfold scene GroupFlat.state samplesAt
  have h := ((located (m*b)).append (n:=m*b) (by omega) (fun _ => blocked (sheet α)))
  have h' := h.prepend (m*(p+1)) (words (PulseSparse.keys (opened (sheet α)).2.1))
  rw [Nat.add_zero] at h'
  have he := (h'.append (n:=size m p b) (by unfold size; omega) (spread z)).cut
    (n:=half m p b) (by unfold half size; omega)
  exact (he.prepend (tableAt m k p b) (GroupFlat.front (Feed.ports k p) (half m p b)
    (spread x) (fun _ => false))).writes _

theorem writes_slots (α : State p b m k) (x : Bits (Feed.ports k p)) (y : Bits (m*b)) :
    Writes (slotsAt m k p b) (fun z => scene α x y z) := by
  let f := words (PulseSparse.keys (opened (sheet α)).2.1)
  let t := glue (m*(p+1)) f (glue (m*b) (spread y) (fun _ => blocked (sheet α)))
  have h := (located (m*(p+2))).prepend (size m p b) t
  rw [Nat.add_zero] at h
  exact ((h.cut (n:=half m p b) le_rfl).prepend (tableAt m k p b)
    (GroupFlat.front (Feed.ports k p) (half m p b) (spread x) (fun _ => false))).writes _

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Letters
section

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
    Feed.ports k p ≤ bank k m p d n ∧ addressAt k p + m*(p+2) ≤ bank k m p d n := by
  have h := Unpack.fits k m (p+1) 0 d n
  rw [Unpack.totals] at h
  exact ⟨Unpack.lower_bound _ _ _ _ _ _,h⟩

theorem load_first (k m p d n : ℕ) (z : Bits (m*(p+2))) :
    Writes 0 (fun x => load k m p d n x z) :=
  ((located _).append (n:=addressAt k p) (by unfold addressAt;omega) (spread z)).writes _

theorem load_slots (k m p d n : ℕ) (x : Bits (Feed.ports k p)) :
    Writes (addressAt k p) (fun z => load k m p d n x z) := by
  have h := (located (m*(p+2))).prepend (addressAt k p) (spread x)
  rw [Nat.add_zero] at h
  exact h.writes _

theorem load_blank (k m p d n : ℕ) :
    load k m p d n (zeros _) (zeros _) = zeros _ := by
  funext i
  rw [load,spread_zeros,spread_zeros,glue]
  split <;> rfl

theorem load_state (d n : ℕ) (α : State p b m k) :
    load k m p d n (first α) (slots (sheet α)) =
      Unpack.state d n (ActiveKeys.list (PulseRoute.slots (sheet α))) (source α.data.1) := by
  funext i
  unfold load slots
  rw [spread_words]
  unfold first plain addressAt Feed.ports Unpack.raw
  rw [spread_words,Unpack.state,Unpack.tape]
  unfold Unpack.raw
  rw [glue]
  split_ifs <;> try rfl
  all_goals first | omega | (rw [words,dif_neg (by omega)])

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Encode
section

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
    code (x,y) = zeros _ := by
  rw [GridFlagAux.code_pair,hx,hy]
  change join (zeros (width A)) (zeros (width B)) = zeros _
  apply bits_ext
  · intro i
    rw [join_left]
    rfl
  intro i
  rw [join_right]
  rfl

theorem field_zero (κ : ℕ) :
    code (fun _ _ : Fin 1 => PulseSparsePlace.digit (0 : Word κ)) = zeros _ := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (loc (Fin 1) (width (Fin 1 → BitVec κ))).surjective i
  obtain ⟨⟨b,k⟩,rfl⟩ := (loc (Fin 1) (width (BitVec κ))).surjective j
  rw [code_loc,code_loc]
  change (0 : BitVec κ).getLsbD k.val = false
  simp

theorem planes_zero (κ : ℕ) : code (planes (κ:=κ) 0) = zeros _ := by
  have h : PulseSparse.unfuse (0 : Word (4*κ)) = 0 := by
    rw [← PulseSparse.fuse_zero,PulseSparse.unfuse_fuse]
  unfold planes
  rw [h]
  exact code_pair (code_pair (field_zero κ) (field_zero κ))
    (code_pair (field_zero κ) (field_zero κ))

theorem pack_bit (z : Word (4*κ)) (j : Fin (bytes 1 κ)) :
    (pack z).val.testBit j.val = code (planes z) j := by
  let i := Fin.cast (SortedJoin.width_word (bytes 1 κ)).symm j
  have h := PulseSparse.bitsWord_code (code (planes z)) i
  rw [SortedJoin.code_word] at h
  exact h

theorem pack_zero (κ : ℕ) : pack (κ:=κ) 0 = 0 := by
  apply Encoding.inj
  funext i
  change code (pack (κ:=κ) 0) i = code (0 : Word (bytes 1 κ)) i
  rw [SortedJoin.code_word,SortedJoin.code_word]
  have h := pack_bit (κ:=κ) 0 ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word _)⟩
  rw [planes_zero] at h
  exact h.trans (by simp [zeros])

theorem planes_inj : Function.Injective (planes (κ:=κ)) := by
  intro x y h
  let c := PulseSlot.header false (false,false,false,false) (0 : BitVec (0+2))
  have he : PulseSparsePlace.signal c x = PulseSparsePlace.signal c y := Prod.ext rfl h
  rw [← PulseSparsePlace.recover_signal c x,← PulseSparsePlace.recover_signal c y,he]

theorem pack_inj : Function.Injective (pack (κ:=κ)) := by
  intro x y h
  apply planes_inj
  apply Encoding.inj
  exact funext (fun j => (pack_bit x j).symm.trans (by rw [h,pack_bit]))

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Matched
section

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

theorem support_eq (x : Modes p (4*κ)) : support (adjusted x) = support x := by
  ext i
  rw [PulseSparse.mem_support,PulseSparse.mem_support,adjusted,← pack_zero κ,Ne,Ne,pack_inj.eq_iff]

def prepared (β : State p (4*κ) m k) : State p (bytes 1 κ) m k :=
  ⟨adjusted β.z,β.data,by rw [support_eq]; exact β.bound⟩

theorem blocked_eq (β : State p (4*κ) m k) :
    blocked (sheet (prepared β)) = blocked (sheet β) := by
  simp only [blocked,PulseSparse.domain,sheet,prepared,support_eq] <;> rfl

theorem visible_eq (β : State p (4*κ) m k) :
    visible (sheet (prepared β)) = visible (sheet β) := by
  rw [PulseSparse.visible,PulseSparse.visible,blocked_eq]
  simp only [PulseSparse.domain,sheet,prepared,support_eq] <;> rfl

theorem row_eq (x : Modes p (4*κ)) (D : Finset (Word p)) (i : Fin m) :
    PulseSparse.rows m (adjusted x) D i = ((PulseSparse.rows m x D i).1, pack (PulseSparse.rows m x D i).2) := by
  unfold PulseSparse.rows
  split
  · rfl
  simp only [PulseSparse.blank,pack_zero]

theorem opened_eq (β : State p (4*κ) m k) (i : Fin m) :
    let z := (opened (sheet β)).2.1 i
    (opened (sheet (prepared β))).2.1 i = (z.1,pack z.2) := by
  change PulseSparse.rows m (adjusted β.z) (visible (sheet (prepared β))) i = _
  rw [visible_eq]
  exact row_eq _ _ _

theorem selected_eq (β : State p (4*κ) m k) (i : Fin m) :
    PulseSparse.selected (sheet (prepared β)) i = PulseSparse.selected (sheet β) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [PulseSparse.selected_iff,blocked_eq,opened_eq]
  rfl

theorem slots_eq (β : State p (4*κ) m k) :
    PulseRoute.slots (sheet (prepared β)) = PulseRoute.slots (sheet β) := by
  funext i
  simp only [PulseRoute.slots,selected_eq,opened_eq]

theorem tag_eq (β : State p (4*κ) m k) :
    slots (sheet (prepared β)) = slots (sheet β) := by
  funext i
  unfold slots Select.tag
  rw [slots_eq]

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Ordered
section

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
    (pack z).val.testBit j.val = code (planes z) (DigitalPulse.Edge.Binary.Order.axes 1 κ j) := by
  let i := Fin.cast (SortedJoin.width_word (bytes 1 κ)).symm j
  have h := PulseSparse.bitsWord_code (code (planes z) ∘ DigitalPulse.Edge.Binary.Order.axes 1 κ) i
  rw [SortedJoin.code_word] at h
  exact h

theorem pack_zero (κ : ℕ) : pack (κ:=κ) 0 = 0 := by
  apply Encoding.inj
  funext i
  change code (pack (κ:=κ) 0) i = code (0 : Word (bytes 1 κ)) i
  rw [SortedJoin.code_word,SortedJoin.code_word]
  have h := pack_bit (κ:=κ) 0 ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word _)⟩
  rw [planes_zero] at h
  exact h.trans (by simp [zeros])

theorem pack_inj : Function.Injective (pack (κ:=κ)) := by
  intro x y h
  apply planes_inj
  apply Encoding.inj
  funext i
  obtain ⟨j,rfl⟩ := (DigitalPulse.Edge.Binary.Order.axes 1 κ).surjective i
  exact (pack_bit x j).symm.trans (by rw [h,pack_bit])

theorem logical (x : Word (4*κ)) (j : Fin (bytes 1 κ)) :
    (pack x).val.testBit j.val = (Connect.pack x).val.testBit (DigitalPulse.Edge.Binary.Order.axes 1 κ j).val :=
  (pack_bit x j).trans (Connect.pack_bit _ _).symm

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Retained
section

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

theorem support_eq (x : Modes p (4*κ)) : support (adjusted x) = support x := by
  ext i
  rw [PulseSparse.mem_support,PulseSparse.mem_support,adjusted,← pack_zero κ,Ne,Ne,pack_inj.eq_iff]

def prepared (β : State p (4*κ) m k) : State p (bytes 1 κ) m k :=
  ⟨adjusted β.z,β.data,by rw [support_eq]; exact β.bound⟩

theorem blocked_eq (β : State p (4*κ) m k) :
    blocked (sheet (prepared β)) = blocked (sheet β) := by
  simp only [blocked,PulseSparse.domain,sheet,prepared,support_eq]
  rfl

theorem visible_eq (β : State p (4*κ) m k) :
    visible (sheet (prepared β)) = visible (sheet β) := by
  rw [PulseSparse.visible,PulseSparse.visible,blocked_eq]
  simp only [PulseSparse.domain,sheet,prepared,support_eq]
  rfl

theorem row_eq (x : Modes p (4*κ)) (D : Finset (Word p)) (i : Fin m) :
    PulseSparse.rows m (adjusted x) D i = ((PulseSparse.rows m x D i).1, pack (PulseSparse.rows m x D i).2) := by
  unfold PulseSparse.rows
  split
  · rfl
  simp only [PulseSparse.blank,pack_zero]

theorem opened_eq (β : State p (4*κ) m k) (i : Fin m) :
    let z := (opened (sheet β)).2.1 i
    (opened (sheet (prepared β))).2.1 i = (z.1,pack z.2) := by
  change PulseSparse.rows m (adjusted β.z) (visible (sheet (prepared β))) i = _
  rw [visible_eq]
  exact row_eq _ _ _

theorem selected_eq (β : State p (4*κ) m k) (i : Fin m) :
    PulseSparse.selected (sheet (prepared β)) i = PulseSparse.selected (sheet β) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [PulseSparse.selected_iff,blocked_eq,opened_eq]
  rfl

theorem slots_eq (β : State p (4*κ) m k) :
    PulseRoute.slots (sheet (prepared β)) = PulseRoute.slots (sheet β) := by
  funext i
  simp only [PulseRoute.slots,selected_eq,opened_eq]

theorem tag_eq (β : State p (4*κ) m k) :
    slots (sheet (prepared β)) = slots (sheet β) := by
  funext i
  unfold slots Select.tag
  rw [slots_eq]

def matrix (β : State p (4*κ) m k) (i : Fin m) : Planes 1 κ :=
  planes ((opened (sheet β)).2.1 i).2

theorem ordered (β : State p (4*κ) m k) :
    samples (sheet (prepared β)) = ClockLift.bundle (ClockLift.arrays (matrix β)) := by
  funext i
  obtain ⟨⟨j,z⟩,rfl⟩ := (Hot.rows m (bytes 1 κ)).surjective i
  have he : (Hot.rows m (bytes 1 κ) ⟨j,z⟩).val = bytes 1 κ*j.val + z.val :=
    Nat.add_comm _ _
  rw [samples,he,GroupFlat.value _ j z.isLt,opened_eq]
  change (pack ((opened (sheet β)).2.1 j).2).val.testBit z.val =
    GridTensorCore.read (Hot.rows m (bytes 1 κ))
      (ClockLift.bundle (ClockLift.arrays (matrix β))) j z
  rw [ClockLift.bundle,Equiv.apply_symm_apply]
  exact pack_bit _ _

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Plate
section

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

theorem top_room (s n m c : ℕ) : start s n c + m*digits c ≤ top s n m c := by
  unfold top ClockLift.Active.offset ClockLift.carry ClockLift.pre Fan.body start digits
  omega

theorem clock_ket (v : Bits s) (z : Bits (n*span c)) (B : Fin m → Planes 1 (2*c)) :
    Coherent.withPort v z B = ket (clock v z (ClockLift.bundle (ClockLift.arrays B))) := by
  unfold Coherent.withPort ClockLift.Active.input ClockLift.inlet ClockLift.start Fan.start
  rw [slot_ket,slot_ket,NandCompiler.clean_ket,NandCompiler.clean_ket,NandCompiler.clean_ket]
  rfl

theorem programmed (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (x : Bits (Feed.ports k p)) (y : Bits (m*(p+2))) :
    Writes (start s n c) (fun t => plate d h v z x t y) := by
  let w := m*digits c
  have h₁ := (Writes.refl w).prepend (join v z)
  rw [Nat.add_zero] at h₁
  have h₂ := h₁.append (le_refl (s+n*span c+w)) (zeros (m*(span c+digits c)))
  have h₃ := h₂.append (Nat.le_add_right _ _) (zeros 1)
  have h₄ := h₃.append ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (zeros (m*ClockLift.Cell.head 1 c))
  exact h₄.append (top_room _ _ _ _) (load k m p d h x y)

theorem lettering (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (t : Bits (m*digits c)) (y : Bits (m*(p+2))) :
    Writes (top s n m c) (fun x : Bits (Feed.ports k p) => plate d h v z x t y) := by
  have he := (load_first k m p d h y).prepend (clock v z t)
  rw [Nat.add_zero] at he
  exact he

theorem addressing (d h : ℕ) (v : Bits s) (z : Bits (n*span c))
    (x : Bits (Feed.ports k p)) (t : Bits (m*digits c)) :
    Writes (top s n m c + addressAt k p)
      (fun y : Bits (m*(p+2)) => plate d h v z x t y) :=
  (load_slots k m p d h x).prepend (clock v z t)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Bridge
section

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
      ket (join (scene (prepared δ) x t y) (blank m k p d h v z)) := by
  have ha := exchange_word (writes_slots (prepared δ) (zeros _) (zeros _))
    (addressing d h v z x t) (room _ _ _ _).2.2
    ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left (load_room _ _ _ _ _).2 _))
    (zeros _) y
  have hb := exchange_word (writes_samples (prepared δ) (zeros _) y)
    (programmed d h v z x (zeros _)) (room _ _ _ _).2.1
    ((top_room _ _ _ _).trans (Nat.le_add_right _ _)) (zeros _) t
  have hc := exchange_word (writes_first (prepared δ) t y)
    (lettering (m:=m) d h v z (zeros _) (zeros _)) ((Nat.zero_add _).trans_le (room _ _ _ _).1)
    (Nat.add_le_add_left (load_room _ _ _ _ _).1 _) (zeros _) x
  exact (congrArg (fun a => transport (sendWord s n m k p c d h)
    (transport (sendPlane s n m k p c d h) a)) ha).trans
    ((congrArg (transport (sendWord s n m k p c d h)) hb).trans hc)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Sweep
section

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
      link s n m k p c d h (left δ) (placed d h v z δ) := by
  rw [setup,storedState,slot_run,Feed.action,scene_eq,slot_ket,tag_eq,ordered]
  have h₁ : first (prepared δ) = first δ := rfl
  rw [h₁]
  rw [link,placed,clock_ket,OriginalAlphabet.Select.attach_ket,slot_ket,← load_state d h δ]
  rw [RowMove.tagged_ket]
  exact (turn_ket d h v z δ (first δ) (ClockLift.bundle (ClockLift.arrays (matrix δ)))
    (slots (sheet δ))).symm

theorem process (U : Circuit (width s n m k p c d h)) (x : Bits (leftRoom m k p c))
    (y : Space (width s n m k p c d h)) :
    run (route s n m k p c d h U) (link s n m k p c d h x y) =
      link s n m k p c d h x (run U y) := by
  unfold route link turn
  simp only [LinearIsometryEquiv.trans_apply,run_relabel]
  rw [beside,tagged,slot_run]
  rfl

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Compare
section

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
    run E X = F (run V Y) ∧ run E (run C X) = F (run V (run U Y)) := by
  intro X Y C E F
  have hy : placed d h v z δ = restore s n m k p c d h Y :=
    (Unpack.positioned d h _ _ _).symm
  have ht : ∀ (P : Circuit (width s n m k p c d h)) (y : Space (width s n m k p c d h)),
      run (route s n m k p c d h (stage s n m k p c d h P)) (F y) = F (run P y) := by
    intro P y
    unfold F held
    rw [process]
    exact congrArg (link s n m k p c d h (left δ)) (run_relabel _ _ _)
  have hp : run (setup s n m k p c d h) X = F Y := by
    unfold X
    rw [paired,hy]
    rfl
  constructor
  · unfold E inspect
    rw [run_append,hp,ht]
  unfold E inspect C execute sweep
  dsimp only
  rw [run_append,run_append,run_append,hp,
    run_dagger,LinearIsometryEquiv.apply_symm_apply,ht,ht]

theorem distance_eq (U : Circuit (width s n m k p c d h))
    (v : ι → Bits s) (z : Bits (n*span c)) (x : ι → State p (4*(2*c)) m k) (f g : ι → ℂ) :
    distance (execute s n m k p c d h U) (fun i => storedState d h (v i) z (x i)) f g =
      distance (beside (leftRoom m k p c) U)
        (fun i => tagged (left (x i)) (sorted d h (v i) z (x i))) f g := by
  have ht : ∀ (y : Bits (leftRoom m k p c)) (u : Space (width s n m k p c d h)),
      run (beside (leftRoom m k p c) U) (tagged y u) = tagged y (run U u) :=
    fun y u => slot_run _ _ _ _
  rw [Coherent.expose _ (inspect s n m k p c d h []) _ _ _
    (fun i => held s n m k p c d h (left (x i)))
    (fun i => run U (sorted d h (v i) z (x i))) (fun i => sorted d h (v i) z (x i))
    (fun i => verified U [] (v i) z (x i))]
  unfold distance
  simp only [map_sum,map_smul,ht]
  let e := Window.along (top s n m c) (Unpack.wires (Unpack.fits k m (p+1) 0 d h))
  let H := (transport (RowMove.combine (Equiv.refl (Fin (leftRoom m k p c))) e.symm).symm).trans
    (turn s n m k p c d h)
  have hx : ∀ (y : Bits (leftRoom m k p c)) (u : Space (width s n m k p c d h)),
      H (tagged y u) = held s n m k p c d h y u := by
    intro y u
    exact congrArg (turn s n m k p c d h)
      (RowMove.tagged_order (Equiv.refl (Fin (leftRoom m k p c))) e.symm y u)
  conv_rhs => rw [← LinearIsometryEquiv.norm_map H (_-_)]
  simp only [map_sub,map_sum,map_smul,hx]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Offsets
section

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
    Fast (fun z => width (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z)) :=
  fadd (top_fast hs hn hm hc) (bank_fast hm hk hp hd hh)

theorem total_fast :
    Fast (fun z => total (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z)) :=
  fadd (left_fast hm hk hp hc) (width_fast hs hn hm hk hp hc hd hh)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Print
section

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
      (C z) (D₀ z) (H₀ z)) :=
  SmallEraseTM.uniform_flat (Feed.generated hm hk hp (digits_fast hc)).2.1 _
    (total_fast hs hn hm hk hp hc hd hh)

theorem stage_uniform (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => stage (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (D z)) :=
  Unpack.generate hk hm (fadd hp (fast_const 1)) (fast_const 0)
    (bank_fast hm hk hp hd hh) (top_fast hs hn hm hc)
    (fun z => Unpack.fits _ _ _ _ _ _) hD

theorem route_uniform (hD : Generation.Uniform parameters _ D) :
    Generation.Uniform parameters _ (fun z => route (S₀ z) (N₀ z) (M z) (K z) (P z)
      (C z) (D₀ z) (H₀ z) (D z)) := by
  have hL := left_fast hm hk hp hc
  have hT := top_fast hs hn hm hc
  have hN := total_fast hs hn hm hk hp hc hd hh
  have hW := Feed.ports_fast hk hp
  have h₀ := RowMove.beside_uniform hL (width_fast hs hn hm hk hp hc hd hh) hD
  have h₁ := Connect.uniform (fadd hL (fadd hT (fadd hW hk))) (slotsAt_fast hm hk hp hc)
    (fmul hm (fadd hp (fast_const 2))) hN
    (fun z => (room _ _ _ _).2.2.trans (Nat.le_add_right _ _))
    (fun z => (Nat.add_assoc _ _ _).trans_le
      (Nat.add_le_add_left ((Nat.add_assoc _ _ _).trans_le
        (Nat.add_le_add_left (load_room _ _ _ _ _).2 _)) _)) h₀
  have h₂ := Connect.uniform (fadd hL (start_fast hs hn hc)) (samplesAt_fast hm hk hp hc)
    (fmul hm (digits_fast hc)) hN
    (fun z => (room _ _ _ _).2.1.trans (Nat.le_add_right _ _))
    (fun z => (Nat.add_assoc _ _ _).trans_le
      (Nat.add_le_add_left ((top_room _ _ _ _).trans (Nat.le_add_right _ _)) _)) h₁
  exact Connect.uniform (fadd hL hT) (fast_const 0) hW hN
    (fun z => (Nat.zero_add _).trans_le ((room _ _ _ _).1.trans (Nat.le_add_right _ _)))
    (fun z => (Nat.add_assoc _ _ _).trans_le
      (Nat.add_le_add_left (Nat.add_le_add_left (load_room _ _ _ _ _).1 _) _)) h₂

theorem generated (hD : Generation.Uniform parameters _ D) :
    let A := fun z => total (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z)
    let U := fun z => execute (S₀ z) (N₀ z) (M z) (K z) (P z) (C z) (D₀ z) (H₀ z) (D z)
    Fast A ∧ Generation.Uniform parameters A U ∧
      Generation.Uniform parameters A (fun z => dagger (U z)) := by
  have hV := setup_uniform hs hn hm hk hp hc hd hh
  have hU := route_uniform hs hn hm hk hp hc hd hh (stage_uniform hs hn hm hk hp hc hd hh hD)
  have hC := TMAdjoint.uniform_append (TMAdjoint.uniform_append hV hU) (TMAdjoint.uniform_dagger hV)
  exact ⟨total_fast hs hn hm hk hp hc hd hh,hC,TMAdjoint.uniform_dagger hC⟩

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Prices
section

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
      U.length + 2*(Feed.circuit m k p (digits c)).length := by
  simp only [execute,sweep,List.length_append,dagger_cost,route,relabel_length,
    PulseCompact.beside_length,setup,place_length,stage,Unpack.print]
  omega

theorem inverted_gates (U : Circuit (width s n m k p c d h)) :
    (dagger (execute s n m k p c d h U)).length =
      (dagger U).length + 2*(Feed.circuit m k p (digits c)).length := by
  rw [dagger_cost,dagger_cost,gates]

theorem charged {R₁ L₁ : ℕ} (hn : 0 < L₁) (hm : m+k ≤ L₁) (hw : PulseRoute.widthN (m+k) ≤ R₁)
    (hp : p+1 ≤ R₁) (hb : digits c ≤ R₁) (U : Circuit (width s n m k p c d h)) :
    let V := execute s n m k p c d h U
    V.length ≤ U.length + 2*(L₁ * Feed.toll R₁) ∧
    (dagger V).length ≤ (dagger U).length + 2*(L₁ * Feed.toll R₁) := by
  intro V
  unfold V
  rw [gates,inverted_gates]
  have he := Feed.charge hn hm hw hp hb
  omega

open Guard (Trace)
theorem tracked {U : Circuit (width s n m k p c d h)} {F : Circuit N} (hU : Trace F U j) :
    Trace F (execute s n m k p c d h U) j :=
  Guard.both_sides _ (Trace.permute _ (Trace.permute _ (Trace.permute _
    (Trace.atWires _ (Unpack.tracked (Unpack.fits _ _ _ _ _ _) hU)))))

theorem backwards {U : Circuit (width s n m k p c d h)} {F : Circuit N} (hU : Trace F U j) :
    Trace (dagger F) (dagger (execute s n m k p c d h U)) j :=
  Guard.inverted (tracked hU)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pulse
section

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
    Trace (dagger F) (dagger (pulse s k p b q c hm i F)) (m*q) := by
  have hu := ClockLift.Cell.calls coeff (ClockLift.Active.offset s n m 1 c)
    m k (2^widthN (k+m)) (2^(0+1)) 1 b q c (fan s 1 c hm i) F
  have hs : Trace F (engine s k p b q c hm i F) (m*q) :=
    Window.trace (p+1) (GroupRows.enough k m k 0 b q c N) hu
  exact ⟨tracked hs,backwards hs⟩

theorem expense {R₁ L₁ : ℕ} (hn : 0 < L₁) (hl : m+k ≤ L₁) (hw : widthN (m+k) ≤ R₁)
    (hp : p+1 ≤ R₁) (hb : digits c ≤ R₁) (s b q : ℕ)
    (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1)) :
    let U := engine s k p b q c hm i F
    let V := pulse s k p b q c hm i F
    V.length ≤ U.length + 2*(L₁ * Feed.toll R₁) ∧
    (dagger V).length ≤ (dagger U).length + 2*(L₁ * Feed.toll R₁) :=
  charged hn hl hw hp hb _

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pulse TM
section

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
      engine (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (F₁ z)) := by
  have hw : Fast (fun _ : ℕ => (0:ℕ)) := fast_const 0
  have hr : Fast (fun _ : ℕ => (2:ℕ)^(0:ℕ)) := fast_const 1
  have ht := top_fast hs hn hm hc
  have hspan := ActiveKeys.span_fast hk hm hw hr hb hq hc hj hq₁ hf
  have hfan := ActiveKeys.printed_fan (W:=fun _ => 0) hs hn hm hr hc hm₁ hi
  have hu := ClockLift.Cell.generated (D:=fun z => 2^widthN (K z+M z)) (U:=fun _ => 2^(0+1:ℕ))
    coeff_fast (ActiveKeys.fan_fast (W:=fun _ => 0) hs hn hm hr hc) hm hm₁ hk
    (ActiveKeys.count_fast hk hm) (ActiveKeys.alphabet_fast hw) hr hb hc hj hq hq₁ hfan hf
  exact (Window.compiler hk hm (fadd hp (fast_const 1)) hw hb ht hspan
    (fun z => GroupRows.enough (K z) (M z) (K z) 0 (B₁ z) (Q₁ z) (C z) (J₁ z)) hu.2.1).2.1

theorem pulse_issued :
    let W₁ := fun z => extent (S₀ z) (N₀ z) (M z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (J₁ z)
    let U₁ := fun z => pulse (S₀ z) (K z) (P z) (B₁ z) (Q₁ z) (C z) (hm₁ z) (I₁ z) (F₁ z)
    Fast W₁ ∧ Generation.Uniform parameters W₁ U₁ ∧
      Generation.Uniform parameters W₁ (fun z => dagger (U₁ z)) := by
  have hw : Fast (fun _ : ℕ => (0:ℕ)) := fast_const 0
  have hr : Fast (fun _ : ℕ => (2:ℕ)^(0:ℕ)) := fast_const 1
  have hs' := ActiveKeys.span_fast hk hm hw hr hb hq hc hj hq₁ hf
  have hd : Fast (fun z => (B₁ z)^2) := by simp only [sq]; exact fmul hb hb
  exact generated hs hn hm hk hp hc hd (fmul hm hs')
    (engine_issued hs hn hm hk hp hb hq hc hj hm₁ hq₁ hi hf)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Action
section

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
    run E x = T t ∧ run E (run U x) = T (run (batch m k b q c F) t) := by
  exact Coherent.actual (w:=0) (p:=p+1) (g:=m) (k:=k) (K:=k) (c:=c)
    (s:=ClockLift.Active.offset s n m 1 c) (Nat.le_refl k) b q (fan s 1 c hm i) F (keys δ)
    (ActiveKeys.unique (PulseRoute.slots_unique (sheet δ))) (source δ.data.1)
    (Coherent.carried v z a (matrix δ)) (lift a) (matrix δ) (withPort v z (matrix δ))
    (Coherent.receipt hm i v z a hz (matrix δ))

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Acted
section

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
    run E x = T t ∧ run E (run U x) = T (run (batch m k b q c F) t) := by
  have he := measured b q hm i F v z a hz δ
  have ht := verified (engine s k p b q c hm i F) (inspectStage s k p b q c N hm i) v z δ
  let T := held s n m k p c (b^2) (trail m k b q c N) (left δ)
  exact ⟨ht.1.trans (congrArg T he.1),ht.2.trans (congrArg T he.2)⟩

theorem joint (b q : ℕ) (hm : 1 ≤ m) (i : Fin n) (F : Circuit (N+1))
    (v : ι → Bits s) (z : Bits (n*span c)) (a : Header c)
    (hz : GridTensorCore.read (Hot.rows n (span c)) z i = BitCircuit.code a)
    (x : ι → State p (4*(2*c)) m k) (f g : ι → ℂ) :
    let T := fun j => embed b q N (v j) z a (x j)
    let J := fun j => sample b q N a (x j)
    let B := batch m k b q c F
    distance (pulse s k p b q c hm i F) (fun j => startAt b q N (v j) z (x j)) f g =
      ‖(∑ j, f j • T j (run B (J j))) - ∑ j, g j • T j (J j)‖ :=
  Coherent.expose _ (reveal s k p b q c N hm i) _ _ _ _ _ _
    (fun j => acted b q hm i F (v j) z a hz (x j))

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Dynamic
section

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
    (h : fixed d a x = fixed d b y) : a = b := by
  have ht : PulseRoute.tape a x = PulseRoute.tape b y := by
    apply Dispatch.equal_words
    intro i hi
    have hi' : i < GroupFlat.header k m p := hi
    have hk : i < Window.beginAt k m p w d := by unfold Window.beginAt GroupFlat.bound; omega
    have hh := congrFun h ⟨i,hk.trans_le (Window.start_le k m p w d)⟩
    simp only [fixed,Window.keep,GroupFlat.get,if_pos hk,GroupFlat.front,if_pos hi'] at hh
    exact hh
  funext i
  apply PulseSparse.addr_inj
  exact (PulseRoute.tape_right a x i).symm.trans
    ((congrFun ht (Fin.natAdd k i)).trans (PulseRoute.tape_right b y i))

theorem same_fixed (B : ℕ) (a b : Requests p m) (x y : Source p w k) :
    fixed B a x = fixed B b y ↔ (PulseRoute.bank B a x).1 = (PulseRoute.bank B b y).1 := by
  constructor
  · intro h
    have ht := fixed_query h
    subst b
    exact (Dispatch.same_fixed _ _ _ _).mp h
  intro h
  have ht : a = b := funext fun i => PulseSparse.addr_inj (congrFun (congrArg Prod.fst h) i)
  subst b
  exact (Dispatch.same_fixed _ _ _ _).mpr h

theorem flags (K b q c N : ℕ) (a e : Requests p m) (x y : Source p w k) (u v : Bits s)
    (V W : Space (m * Dispatch.frame k m K w b q c N)) :
    ⟪Coherent.flag K b q c N a x u V,Coherent.flag K b q c N e y v W⟫_ℂ =
      if (PulseRoute.bank (b^2) a x).1 = (PulseRoute.bank (b^2) e y).1 then
        if u = v then ⟪V,W⟫_ℂ else 0 else 0 := by
  let E := Window.embed (p:=p) (Coherent.held s m w c) (GroupRows.enough k m K w b q c N)
  let L := fun f : Bits s => Dispatch.prefixMap f (Dispatch.cut k m K w b q c N) m
  change ⟪E a x (L u V),E e y (L v W)⟫_ℂ = _
  unfold E L
  rw [Window.embed_apply,Window.embed_apply,Dispatch.slot_product,
    LinearIsometryEquiv.inner_map_map,Dispatch.prepend]
  simp only [same_fixed]

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gram
section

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
      if x = y then ⟪V,W⟫_ℂ else 0 := by
  unfold held link tagged
  rw [LinearIsometryEquiv.inner_map_map,Dispatch.slot_product,LinearIsometryEquiv.inner_map_map]

theorem ite_chain (A B D : Prop) [Decidable A] [Decidable B] [Decidable D] [Decidable (A ∧ B ∧ D)]
    (x : ℂ) : (if A then if B then if D then x else 0 else 0 else 0) =
      if A ∧ B ∧ D then x else 0 := by
  split_ifs <;> tauto

theorem gram (b q N : ℕ) (v w : Bits s) (z : Bits (n*span c)) (a : Header c)
    (x y : State p (4*(2*c)) m k) (V W : Space (m*Dispatch.frame k m k 0 b q c N)) :
    ⟪embed b q N v z a x V,embed b q N w z a y W⟫_ℂ =
      if same b v w x y then ⟪V,W⟫_ℂ else 0 := by
  unfold embed same
  rw [inner_held,flags]
  simp only [Coherent.carried_eq]
  exact @ite_chain _ _ _ _ _ _ (Classical.propDecidable _) _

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
      if same b (v t) (v r) (x t) (x r) then ⟪J t,run B (J r)⟫_ℂ else 0 := by
  intro U E B J r t
  rw [← (run (reveal s k p b q c N hm i)).inner_map_map]
  have ht := (acted b q hm i F (v t) z a hz (x t)).1
  have hr := (acted b q hm i F (v r) z a hz (x r)).2
  exact (congrArg₂ (fun X Y => inner ℂ X Y) ht hr).trans (gram _ _ _ _ _ _ _ _ _ _ _)

end Clock

end Connect

end FourierSchur.DigitalPulse.Edge.Directory

end
end
