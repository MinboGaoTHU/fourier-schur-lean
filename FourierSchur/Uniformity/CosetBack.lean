import FourierSchur.Uniformity.CosetMiddleCircuit
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Uniformity.BranchSignTM
import FourierSchur.Uniformity.PositiveFixedValidity

-- Small Uniform Chronology Coset Back
section

/-! # Uniform packed coset decoder interfaces and their adjoints -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallValid (bits)
open Tableaux (SchurLabel Shape SYT Refines letters)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open BitCircuit (code width)
open LabelConversion (tableau raw cellInput symbols Packed Tableau)
open SchurControl (carry)
open SchurSlice (W)
variable {n d z N i j : ℕ} {v : ℕ → Bool} {A : DataBank}
variable {μ : Shape n} {m : SchurLabel n d} {T : SYT m.1}
variable {f g e l : ℕ → ℕ} {S : ℕ → DataBank}

theorem decodeFront_bound (hn : 2≤n) (hd : 2≤d) :
    (decodeFront n d).length ≤
      1270*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 ∧
    decodeFrontWidth n d ≤
      1270*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by
  obtain ⟨hl,hw⟩ := decodeFront_sharp hn hd
  rw [show 1270*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 =
      1270*packetInScale n d by unfold packetInScale; ring]
  omega

theorem decodeBack_bound (hn : 2≤n) (hd : 2≤d) :
    (decodeBack n d).length ≤
      39*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 ∧
    decodeBackWidth n d ≤
      39*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by
  obtain ⟨hl,hw⟩ := decodeBack_sharp hn hd
  rw [show 39*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 =
      39*packetInScale n d by unfold packetInScale; ring]
  omega

theorem decodeFront_reverse (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) (T : SYT m.1)
    (hT : Refines m.2.1 T) :
    run (dagger (decodeFront n d)) (basisPad (decodeFrontWidth n d) (decodeStage m T)) =
      basisPad (decodeFrontWidth n d) (decodeSrcBit m T) :=
  undo_action (decodeFront_run hn hd m T hT)

theorem decodeBack_reverse (hn : 2≤n) (hd : 2≤d) (m : SchurLabel n d) :
    run (dagger (decodeBack n d)) (basisPad (decodeBackWidth n d) (decodeEmpty m)) =
      basisPad (decodeBackWidth n d) (output m) :=
  undo_action (decodeBack_run hn hd m)

theorem decodeFront_reverse_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeFrontWidth (f q) (g q))
      (fun q => dagger (decodeFront (f q) (g q))) :=
  TMAdjoint.uniform_dagger (decodeFront_print hf hg hn hd)

theorem decodeBack_reverse_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Uniform parameters (fun q => decodeBackWidth (f q) (g q))
      (fun q => dagger (decodeBack (f q) (g q))) :=
  TMAdjoint.uniform_dagger (decodeBack_print hf hg hn hd)

theorem decodeFront_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (decodeFront n d)).length ≤
      1270*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by
  rw [dagger_cost]
  exact (decodeFront_bound hn hd).1

theorem decodeBack_reverse_bound (hn : 2≤n) (hd : 2≤d) :
    (dagger (decodeBack n d)).length ≤
      39*n*(SmallCycleControl.bits d+SmallCycleControl.bits n+1)*(SmallCycleControl.bits n+1)^2 := by
  rw [dagger_cost]
  exact (decodeBack_bound hn hd).1

end FourierSchur.SmallUniform

end
end

-- Main Payload Printer
section

/-! Binary random access to all the NAND rows and their output ports. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

theorem alphabet_fast (hg : Fast g) :
    Fast (fun q => (g q+1)*g q) := nprod (nplus hg (fast_const 1)) hg

theorem size_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => size (f q) (g q)) := digitLength_fast hf (alphabet_fast hg)

theorem prec_fast (hg : Fast g) : Fast (fun q => prec (g q)) :=
  index_fast.comp (nprod (fast_const 2) (nprod hg hg))

theorem span_fast (hg : Fast g) : Fast (fun q => span (g q)) :=
  nprod (nprod hg hg) (prec_fast hg)

theorem input_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => input (f q) (g q)) :=
  fun {_} hi => prepend_fast (size_fast hf hg)
    (highBank_fast (size_fast hf hg) (index_fast.comp (alphabet_fast hg))
      (wordAt_fast (fast_const 0) (index_fast.comp (alphabet_fast hg)))) hi

theorem stop_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => stop (f q) (g q)) :=
  nplus (nplus (size_fast hf hg) (fast_const 2))
    (ledgerJoinSize_fast (nplus hf (fast_const 1)) (nprod hg hg) (prec_fast hg) (prec_fast hg))

theorem last_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => lastBank (f q) (g q)) :=
  fun {_} hi => ledgerJoinBank_fast (nplus (size_fast hf hg) (fast_const 2))
    (nplus hf (fast_const 1)) (nprod hg hg) (prec_fast hg) (prec_fast hg)
    (input_fast hf hg) (constants_fast (size_fast hf hg)) (constants_fast (size_fast hf hg)) hi

theorem forward_print (hf : Fast f) (hg : Fast g) (ha : ∀ q, 2 ≤ g q) :
    BinaryPrinted (fun q => forward (f q) (ha q)) := by
  have hl := hf.comp TMPair.unpair.fst
  have hd := hg.comp TMPair.unpair.fst
  have hw := prec_fast hd
  have hz := size_fast hl hd
  have ht := nplus hl (fast_const 1)
  have hm := nprod hd hd
  refine ⟨nplus (fast_const 2) (nplus (ledgerJoinSize_fast (nplus hf (fast_const 1))
      (nprod hg hg) (prec_fast hg) (prec_fast hg))
      (nprod (diffFee_fast (prec_fast hg)) (nprod hg hg))),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (concat_fast (ledgerJoinSize_fast ht hm hw hw)
        (ledgerJoinRows_fast (nplus hz (fast_const 2)) ht hm hw hw
          (input_fast hl hd) (constants_fast hz) (constants_fast hz))
        (diff_fast (stop_fast hl hd) hz hw (last_fast hl hd))) hi
  · intro i hi
    exact interleave_fast hw (reorder_fast hd (delta_fast (stop_fast hl hd) hw)) hi

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Print Back
section

/-! The inverse and both directions of the clean circuit have one printer. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

theorem top_fast (hg : Fast g) : Fast (fun q => top (g q)) :=
  nplus (nplus (span_fast hg) (fast_const 2))
    (nprod (sumFee_fast (prec_fast hg)) (nprod hg hg))

theorem limits_fast (hg : Fast g) : BinaryBank (fun q => limits (g q)) :=
  fun {_} hi => prepend_fast (span_fast hg)
    (added_fast (nplus (span_fast hg) (fast_const 2)) (prec_fast hg)) hi

theorem restored_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => restored (f q) (g q)) :=
  fun {_} hi => ledgerJoinBank_fast (top_fast hg) (nplus (nprod hg hg) (fast_const 1))
    hf (prec_fast hg) (prec_fast hg) (limits_fast hg)
    (constants_fast (span_fast hg)) (constants_fast (span_fast hg)) hi

theorem recover_print (hf : Fast f) (hg : Fast g)
    (hl : ∀ q, 0 < f q) (ha : ∀ q, 2 ≤ g q) :
    BinaryPrinted (fun q => recover (hl q) (ha q)) := by
  have ht := hf.comp TMPair.unpair.fst
  have hd := hg.comp TMPair.unpair.fst
  have hw := prec_fast hd
  have hz := span_fast hd
  have hm := nprod hd hd
  refine ⟨nplus (fast_const 2) (nplus (nprod (sumFee_fast (prec_fast hg)) (nprod hg hg))
    (ledgerJoinSize_fast (nplus (nprod hg hg) (fast_const 1)) hf (prec_fast hg) (prec_fast hg))),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (concat_fast (nprod (sumFee_fast hw) hm)
        (scan_fast (nplus hz (fast_const 2)) hz hw
          (reorder_fast hd (wordAt_fast (fast_const 0) hw)))
        (ledgerJoinRows_fast (top_fast hd) (nplus hm (fast_const 1)) ht hw hw
          (limits_fast hd) (constants_fast hz) (constants_fast hz))) hi
  · intro i hi
    exact interleave_fast (index_fast.comp (alphabet_fast hd)) (restored_fast ht hd) hi

end FourierSchur.MainTensor.Payload

end
end

-- Main Payload Meter
section

/-! A common polylogarithmic scale for both predecessor joins, including the
complete suffix and the lengths at small alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainTensor.Payload
open Model SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open BitCircuit (code width)
open TensorRows (Stream cut freq num entries totals starts ends ask updates boundaries)
open RoutingRecord (Word)
open LabelConversion (Packed)
open scoped Classical
variable {n l m k w z a d : ℕ} {v : ℕ → Bool}
  {X Y : DataBank} {f g e r b : ℕ → ℕ} {S T : ℕ → DataBank}

open SmallValid (bits)
def scale (a : ℕ) := bits a + 1
def units (a : ℕ) := a*a*(scale a)^3

theorem scale_pos (a : ℕ) : 0 < scale a := by unfold scale; omega

theorem units_pos (ha : 2 ≤ a) : 0 < units a :=
  Nat.mul_pos (by positivity) (pow_pos (scale_pos a) _)

theorem units_cover (a : ℕ) : a*a*scale a ≤ units a :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem log_le (a : ℕ) {k : ℕ} (hk : k ≤ 4*(a*a)) : bits k ≤ 2*scale a := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [two_mul,pow_add,scale,pow_succ]
  have h : a ≤ 2^bits a := Nat.le_pow_clog (by decide) _
  exact hk.trans ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul h h)).trans_eq (by ring))

theorem prec_le (a : ℕ) : prec a ≤ 2*scale a := log_le _ (by omega)

theorem space_le (ha : 2 ≤ a) (hlt : l ≤ a^2) : size l a + span a ≤ 4*units a := by
  rw [sq] at hlt
  have hf := Nat.mul_le_mul hlt ((crop ha).trans (prec_le a))
  have hg := Nat.mul_le_mul_left (a*a) (prec_le a)
  refine (Nat.add_le_add hf hg).trans ?_
  exact (show _ = 4*(a*a*scale a) by ring).le.trans (Nat.mul_le_mul_left 4 (units_cover a))

theorem join_le (ha : 2 ≤ a) (hs : k ≤ 3*(a*a)) :
    126 * joinMass k (prec a) (prec a) ≤ 10584 * units a := by
  have hp : 0 < a*a := by positivity
  have ht := log_le a (show k+1 ≤ 4*(a*a) by omega)
  have hw : prec a + prec a + bits (k+1) + 1 ≤ 7*scale a := by
    have := prec_le a
    have := scale_pos a
    omega
  have hv := Nat.mul_le_mul (Nat.mul_le_mul hs hw) (Nat.pow_le_pow_left ht 2)
  exact (Nat.mul_le_mul_left 126 hv).trans_eq (by unfold units; ring)

theorem other (a : ℕ) :
    diffFee (prec a)*(a*a) + sumFee (prec a)*(a*a) ≤ 59 * units a := by
  rw [← Nat.add_mul]
  have h : diffFee (prec a)+sumFee (prec a) ≤ 59*scale a := by
    have := prec_le a
    have := scale_pos a
    unfold diffFee sumFee
    omega
  refine (Nat.mul_le_mul_right (a*a) h).trans ?_
  exact (show _ = 59*(a*a*scale a) by ring).le.trans (Nat.mul_le_mul_left 59 (units_cover a))

end FourierSchur.MainTensor.Payload

end
end

-- Main Count Init Fan
section

/-! # Copying the pivot bit into the high wires -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open Toffoli
namespace Window

def wire (hn : 2 ≤ n) (p : Fin n) (i : ℕ) : Fin n :=
  ⟨if p.val+1<n then min (p.val+1+i) (n-1) else 0, by split <;> omega⟩

theorem distinct (hn : 2 ≤ n) (p : Fin n) (i : ℕ) : p ≠ wire hn p i := by
  intro he
  have hv := congrArg Fin.val he
  simp only [wire] at hv
  split at hv <;> omega

def row (hn : 2 ≤ n) (p : Fin n) (i : ℕ) :=
  [controlNot p (wire hn p i) (distinct hn p i)]

def chunk (hn : 2 ≤ n) (p : Fin n) (k : ℕ) :=
  (List.range k).flatMap (row hn p)

def flipHigh (p : Fin n) (k : ℕ) (x : Bits n) : Bits n :=
  fun j => if p.val < j.val ∧ j.val ≤ p.val+k then x j ^^ x p else x j

theorem chunk_length (hn : 2 ≤ n) (p : Fin n) (k : ℕ) : (chunk hn p k).length = k := by
  induction k with
  | zero => simp [chunk]
  | succ k ih =>
    unfold chunk at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [row]

theorem chunk_run (hn : 2 ≤ n) (p : Fin n) (k : ℕ) (hk : p.val + k < n)
    (x : Bits n) : run (chunk hn p k) (ket x) = ket (flipHigh p k x) := by
  induction k with
  | zero =>
    have he : flipHigh p 0 x = x := by
      funext i
      rw [flipHigh,if_neg (by omega)]
    simp [chunk,run,he]
  | succ k ih =>
    unfold chunk at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,ih (by omega),
      row,controlledNot_run]
    apply congrArg ket
    have he : (wire hn p k).val = p.val+1+k := by
      simp only [wire,if_pos (by omega : p.val+1 < n)]
      omega
    funext i
    by_cases hi : i = wire hn p k
    · subst i
      rw [Function.update_self,flipHigh,flipHigh,flipHigh,if_neg (by omega),
        if_neg (by omega),if_pos (by omega)]
    · have : i.val ≠ p.val+1+k := fun e => hi (Fin.ext (e.trans he.symm))
      rw [Function.update_of_ne hi]
      unfold flipHigh
      split_ifs <;> first | rfl | omega

theorem flipHigh_involutive (p : Fin n) (k : ℕ) : Function.Involutive (flipHigh p k) := by
  intro x
  funext j
  simp [flipHigh]
  split <;> simp

end Window

end FourierSchur.MainCount

end
end

-- Main Count Types
section

/-! # Explicit packed labels, plane tensors and physical batch layouts -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

def array (m n : ℕ) : Wires (fun _ : Fin m => n) (m*n) :=
  (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv

theorem array_read (y : Fin m → Bits n) :
    read (array m n) (SchurCode.pack y) = y := by
  funext i j
  exact SchurCode.pack_bit y i j

def label (x : Labels m) : Bits (m*bits m) := SchurCode.pack (fun i => code (x i))

theorem label_inj : Function.Injective (label (m:=m)) := by
  intro x y h
  exact funext fun i => Encoding.inj (congrFun (SchurCode.pack_injective h) i)

abbrev planeWidth (κ : ℕ) := 2*κ+2*κ

def output (κ : ℕ) (x : Labels m) : Space (m*planeWidth κ) :=
  state (array m (planeWidth κ)) (target κ x)

theorem output_at (κ : ℕ) (x : Labels m) (y : Fin m → Bits (planeWidth κ)) :
    output κ x (SchurCode.pack y) = ∏ i, signedFamily κ (bits m) (code (x i)) (y i) := by
  rw [output,state_at,array_read]
  rfl

abbrev span (m n t b : ℕ) := m*n+m*t+m*b

def bank (m n t b : ℕ) : Wires (fun _ : Fin m => n+t+b) (span m n t b) :=
  GridTensor.merge (GridTensor.merge (array m n) (array m t)) (array m b)

namespace Batch

def room (L : Wires (fun _ : Fin m => w) N) (i : Fin m) := (slot L i).choose

def localSlot (L : Wires (fun _ : Fin m => w) N) (i : Fin m) :
    Model.Layout N w (room L i) := (slot L i).choose_spec.choose

theorem active (L : Wires (fun _ : Fin m => w) N) (i : Fin m) (j : Fin w) :
    localSlot L i (.inl j) = L ⟨i,j⟩ := (slot L i).choose_spec.choose_spec j

def site (hm : 0<m) (k : ℕ) : Fin m := ⟨min k (m-1), by omega⟩

def through (hm : 0<m) (L : Wires (fun _ : Fin m => w) N)
    (C : Fin m → Circuit w) (k : ℕ) : Circuit N :=
  (List.range k).flatMap fun j => place (localSlot L (site hm j)) (C (site hm j))

def device (hm : 0<m) (L : Wires (fun _ : Fin m => w) N)
    (C : Fin m → Circuit w) := through hm L C m

theorem through_succ (hm : 0<m) (L : Wires (fun _ : Fin m => w) N)
    (C : Fin m → Circuit w) (i : Fin m) :
    through hm L C (i.val+1) = through hm L C i.val ++ place (localSlot L i) (C i) := by
  have h : site hm i.val = i := Fin.ext (min_eq_left (by omega))
  unfold through
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
  exact congrArg (fun j => _ ++ place (localSlot L j) (C j)) h

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init Support
section

/-! # Signed binary interval test for the prepared state -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Window
open BinaryQFT GridCenters Toffoli

theorem below (x : Bits n) (p : ℕ) :
    number x < 2^p ↔ ∀ j : Fin n, p ≤ j.val → x j = false := by
  induction n with
  | zero =>
    simp [number]
  | succ n ih =>
    by_cases h : n < p
    · exact iff_of_true ((number_lt x).trans_le (Nat.pow_le_pow_right (by decide) h))
        (fun j hj => False.elim (by omega))
    have ha := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt h)
    rw [number_snoc]
    constructor
    · intro hx
      have hl : x (Fin.last n) = false := by
        cases he : x (Fin.last n) <;> simp [he] at * <;> omega
      rw [hl,Bool.toNat_false,mul_zero,add_zero] at hx
      intro j
      refine Fin.lastCases ?_ ?_ j
      · exact fun _ => hl
      exact fun i => (ih _).mp hx i
    · intro hx
      rw [hx (Fin.last n) (by simp; omega), Bool.toNat_false,mul_zero,add_zero]
      exact (ih _).mpr (fun j hj => hx j.castSucc hj)

theorem complement (x : Bits n) : number (fun j => !x j) + number x + 1 = 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    specialize ih (fun j => x j.castSucc)
    rw [number_snoc,number_snoc x,pow_succ]
    cases x (Fin.last n) <;> simp <;> omega

def top (hn : 2 ≤ n) : Fin n := ⟨n-1, by omega⟩

theorem kept_iff (hn : 2 ≤ n) (x : Bits n) (p : Fin n) :
    kept (2^p.val) (2^n/2) (number x) ↔
      ∀ j : Fin n, p.val ≤ j.val → j.val < n-1 → x j = !(x (top hn)) := by
  cases n with
  | zero => omega
  | succ n =>
    have ht : top hn = Fin.last n := Fin.ext rfl
    have hc := complement (fun i : Fin n => x i.castSucc)
    have hu := number_lt (fun i : Fin n => x i.castSucc)
    unfold kept
    rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2), number_snoc,ht]
    have he (b : Bool) : (∀ j : Fin (n+1), p.val ≤ j.val → j.val < n+1-1 → x j = b) ↔
        ∀ i : Fin n, p.val ≤ i.val → x i.castSucc = b := by
      constructor
      · exact fun h i hi => h i.castSucc hi i.isLt
      intro h j
      refine Fin.lastCases ?_ ?_ j
      · simp
      exact fun i hi _ => h i hi
    rw [he]
    cases hx : x (Fin.last n) with
    | false =>
      rw [show (!false) = true by decide]
      have hh := below (fun i : Fin n => !x i.castSucc) p.val
      simp only [Bool.not_eq_false'] at hh
      rw [← hh,Bool.toNat_false]
      omega
    | true =>
      rw [show (!true) = false by decide,← below (fun i : Fin n => x i.castSucc),Bool.toNat_true]
      omega

def undo (hn : 2 ≤ n) (p : Fin n) (x : Bits n) : Bits n :=
  flipHigh p (n-(p.val+1)) (flipAt (top hn) x)

theorem supported (hn : 2 ≤ n) (x : Bits n) (p : Fin n) :
    (∀ j : Fin n, p.val+1 ≤ j.val → undo hn p x j = false) ↔
      kept (2^p.val) (2^n/2) (number x) := by
  rw [kept_iff hn]
  let z := flipAt (top hn) x
  have ht : (top hn).val = n-1 := rfl
  have he : z (top hn) = !(x (top hn)) := flip_same _ _
  have hz (i : Fin n) (hi : i.val < n-1) : z i = x i :=
    flip_other (by intro h; subst i; omega) x
  have hc (j : Fin n) (hj : p.val+1 ≤ j.val) :
      undo hn p x j = false ↔ z j = z p := by
    unfold undo flipHigh
    rw [if_pos (by omega)]
    change (z j ^^ z p) = false ↔ z j = z p
    cases z j <;> cases z p <;> decide
  constructor
  · intro h j hj hj'
    rw [← hz j hj',← he]
    have hu := (hc (top hn) (by omega)).mp (h _ (by omega))
    by_cases h' : j = p
    · subst j
      exact hu.symm
    exact ((hc j (by omega)).mp (h _ (by omega))).trans hu.symm
  intro h j hj
  rw [hc j hj,hz p (by omega),h p le_rfl (by omega)]
  by_cases h' : j = top hn
  · exact h' ▸ he
  rw [hz j (by omega),h j (by omega) (by omega)]

end Window

end FourierSchur.MainCount

end
end

-- Main Count Address
section

/-! # Active wires of the two count-register layouts -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open scoped LinearOccupationSort

namespace Dock
variable {a d e : ℕ}

theorem promote_left (x : Model.Layout N n a) (s : Model.Layout a d e) (i : Fin n) :
    promote x s (.inl (flat n d (.inl i))) = x (.inl i) := by simp [promote,flat]

theorem promote_right (x : Model.Layout N n a) (s : Model.Layout a d e) (i : Fin d) :
    promote x s (.inl (flat n d (.inr i))) = x (.inr (s (.inl i))) := by simp [promote,flat]

theorem promote_idle (x : Model.Layout N n a) (s : Model.Layout a d e) (i : Fin e) :
    promote x s (.inr i) = x (.inr (s (.inr i))) := rfl

theorem nest_left (x : Model.Layout N n a) (s : Model.Layout n d e) (i : Fin d) :
    nest x s (.inl i) = x (.inl (s (.inl i))) := rfl

theorem nest_right (x : Model.Layout N n a) (s : Model.Layout n d e) (i : Fin a) :
    nest x s (.inr (flat e a (.inr i))) = x (.inr i) := by simp [nest,flat]

theorem nest_extra (x : Model.Layout N n a) (s : Model.Layout n d e) (i : Fin e) :
    nest x s (.inr (flat e a (.inl i))) = x (.inl (s (.inr i))) := by simp [nest,flat]

theorem turn_side (e : Model.Layout N n a) (i : Fin n) :
    turn e (.inr i) = e (.inl i) := rfl

def first (n b t r j : ℕ) :=
  if j < n then j else if j < n+b then j+(t+r) else j-b

theorem first_active (j : Fin (n+b+t+r)) :
    (LinearOccupationTransport.layout n b t r (.inl j)).val = first n b t r j.val := by
  unfold LinearOccupationTransport.layout
  obtain ⟨i,rfl⟩ := (flat (n+b+t) r).surjective j
  cases i with
  | inl i =>
    rw [promote_left]

    obtain ⟨j,rfl⟩ := (flat (n+b) t).surjective i
    cases j with
    | inl j =>
      rw [promote_left]
      obtain ⟨i,rfl⟩ := (flat n b).surjective j
      cases i with
      | inl i =>
        rw [promote_left,nest_left]
        change i.val = first n b t r i.val
        unfold first; split_ifs <;> omega
      | inr i =>
        rw [promote_right,show turn (flat (t+r) b) (.inl i) = flat (t+r) b (.inr i) from rfl,
          nest_right]
        change n+(t+r)+i.val = first n b t r (n+i.val)
        unfold first; split_ifs <;> omega
    | inr j =>
      rw [promote_right,promote_idle]
      rw [turn_side,nest_extra]
      change n+j.val = first n b t r (n+b+j.val)
      unfold first; split_ifs <;> omega
  | inr i =>
    rw [promote_right,promote_idle,promote_idle]
    rw [turn_side,nest_extra]
    change n+(t+i.val) = first n b t r (n+b+t+i.val)
    unfold first; split_ifs <;> omega

def second (n t r a j : ℕ) :=
  if j < n then j else if j < n+t then j+a else j+r

theorem second_active (s : Model.Layout d t r)
    (he : ∀ i, (s (.inl i)).val = i.val + a) (h : d=t+r)
    (j : Fin (n+t+b)) :
    (CountAssembly.layout n b s (.inl j)).val = second n t r a j.val := by
  unfold CountAssembly.layout
  obtain ⟨i,rfl⟩ := (flat (n+t) b).surjective j
  cases i with
  | inl i =>
    rw [promote_left,nest_left]
    obtain ⟨j,rfl⟩ := (flat n t).surjective i
    cases j with

    | inl j =>
      rw [promote_left]
      change j.val = second n t r a j.val
      unfold second; split_ifs <;> omega
    | inr j =>
      rw [promote_right]
      change n + (s (.inl j)).val = second n t r a (n+j.val)
      rw [he]
      unfold second; split_ifs <;> omega
  | inr i =>
    rw [promote_right]
    change ((nest (flat (n+d) b) (promote (flat n d) s)) (.inr (flat r b (.inr i)))).val =
      second n t r a (n+t+i.val)
    rw [nest_right]
    change n+d+i.val = second n t r a (n+t+i.val)
    unfold second; split_ifs <;> omega

end Dock

end FourierSchur.MainCount

end
end

-- Main Count Batch
section

/-! # One explicit ordered sweep through the occupied modes -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Batch
open Finset

def segment (m k : ℕ) := univ.filter (fun i : Fin m => i.val < k)

@[simp] theorem empty : segment m 0 = ∅ := by ext; simp [segment]
@[simp] theorem full : segment m m = univ := by ext; simp [segment]

theorem next (i : Fin m) : segment m (i.val+1) = insert i (segment m i.val) := by
  ext j
  simp [segment,Fin.ext_iff]
  omega

theorem missing (i : Fin m) : i ∉ segment m i.val := by simp [segment]

variable (hm : 0<m) (L : Wires (fun _ : Fin m => w) N) (C : Fin m → Circuit w)
  (u v : Fin m → Space w) (δ : Fin m → ℝ)

theorem through_length (k : ℕ) (hk : k ≤ m) :
    (through hm L C k).length = ∑ i ∈ segment m k, (C i).length := by
  induction k with
  | zero => simp [through]
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    rw [through_succ hm L C i, List.length_append, place_length, ih (by omega),
      next i, sum_insert (missing i), add_comm]

theorem length : (device hm L C).length = ∑ i, (C i).length := by
  rw [device,through_length _ _ _ _ le_rfl,full]

theorem through_run (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (he : ∀ i, ‖run (C i) (u i) - v i‖ ≤ δ i)
    (k : ℕ) (hk : k ≤ m) :
    ‖run (through hm L C k) (state L u) - state L (stage (segment m k) u v)‖ ≤
      ∑ i ∈ segment m k, δ i := by
  induction k with
  | zero =>
    rw [empty, show stage ∅ u v = u by funext i; simp [stage]]
    simp [through,run]
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    rw [through_succ hm L C i,next i]
    let s := segment m i.val
    let d := place (localSlot L i) (C i)
    have hi : i ∉ s := missing i
    let f := stage s u (v)
    have hf : f i = u i := by simp [f,stage,hi]
    have hf' (j : Fin m) : ‖f j‖ ≤ 1 := by
      unfold f stage
      split_ifs
      · exact hv j
      · exact hu j
    have hupdate : stage (insert i s) (u) (v) = @Function.update (Fin m) (fun _ => Space w) (fun a b => Classical.propDecidable (a=b)) f i (v i) := by
      funext j
      by_cases hji : j = i
      · subst j; simp [stage]
      · simp [f,stage,hji]
    rw [run_append,hupdate,Finset.sum_insert hi,add_comm (δ i)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run d (state L f)) _).trans
      (add_le_add ?_ ?_)
    · rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact ih (by omega)
    · rw [show run d (state L f) = _ from placed L f i (localSlot L i) (active L i) (C i),hf]
      exact (update_bound L f hf' i (run (C i) (u i)) (v i)).trans (he i)

theorem parallel (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (he : ∀ i, ‖run (C i) (u i) - v i‖ ≤ δ i) :
    ‖run (device hm L C) (state L u) - state L v‖ ≤ ∑ i, δ i := by
  have hs : stage univ u v = v := by funext i; simp [stage]
  simpa only [full,hs,device] using through_run hm L C u v δ hu hv he m le_rfl

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init Axis
section

/-! # Exact amplitude on one dyadic coordinate -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Window
open BinaryQFT GridCenters Toffoli

def center (hn : 2 ≤ n) (p : Fin n) :=
  chunk hn p (n-(p.val+1)) ++ [bitNot (top hn)]

def axis (hn : 2 ≤ n) (p : Fin n) :=
  widen (show p.val+1 ≤ n from p.isLt) (transform (p.val+1)) ++ center hn p

theorem center_undo (hn : 2 ≤ n) (p : Fin n) (x : Bits n) :
    run (center hn p) (ket (undo hn p x)) = ket x := by
  rw [center,run_append,undo,chunk_run _ _ _ (by omega),flipHigh_involutive _ _,not_run]
  apply congrArg ket
  funext j
  by_cases h : j = top hn
  · subst j
    simp [flip_same]
  · rw [flip_other h,flip_other h]

theorem center_at (hn : 2 ≤ n) (p : Fin n) (x : Bits n) (v : Space n) :
    run (center hn p) v x = v (undo hn p x) := by
  have h := (run (center hn p)).inner_map_map (ket (undo hn p x)) v
  rw [center_undo] at h
  exact (ExactThree.ket_inner _ _).symm.trans (h.trans (ExactThree.ket_inner _ _))

theorem zero_reach (h : m ≤ n) : ReachPad h (ket (zeroBits m)) = ket (zeroBits n) := by
  rw [ReachPad_ket]
  apply congrArg ket
  funext i
  split <;> rfl

theorem initial_axis (h : m ≤ n) (x : Bits n) :
    run (widen h (transform m)) (ket (zeroBits n)) x =
      if ∀ j : Fin n, m ≤ j.val → x j = false then drawScale m else 0 := by
  rw [← zero_reach h,widen_run]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y,z,rfl⟩ := pack_surj (flat m a) x
  rw [ReachPad_add,LinearOccupationRetained.clean_at]
  have hh : (∀ j : Fin (m+a), m ≤ j.val → pack (flat m a) y z j = false) ↔
      y = NandCompiler.zeros a := by
    constructor
    · intro hs
      funext i
      rw [← pack_right (flat m a) y z i]
      exact hs _ (Nat.le_add_right _ _)
    intro hs j
    obtain ⟨i,rfl⟩ := (flat m a).surjective j
    cases i with
    | inl i => exact fun h => False.elim (Nat.not_le_of_lt i.isLt h)
    | inr i => intro _; rw [pack_right,hs]; rfl
  simp only [hh]
  split
  · have ht := transform_entry (NandCompiler.zeros m) z
    rw [SmallErase.number_empty, Errors.kernel, Errors.phase] at ht
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,Complex.exp_zero,one_div] at ht
    exact ht
  · rfl

theorem axis_at (hn : 2 ≤ n) (p : Fin n) (x : Bits n) :
    run (axis hn p) (ket (zeroBits n)) x =
      if kept (2^p.val) (2^n/2) (number x) then drawScale (p.val+1) else 0 := by
  rw [axis,run_append,center_at,initial_axis]
  simp only [supported]

end Window

end FourierSchur.MainCount

end
end

-- Main Count Place
section

/-! # Effective active addresses for each mode -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Batch

def atWire (m n t b i j : ℕ) :=
  if j < n+t then if j < n then n*i+j else m*n + (t*i+(j-n))
  else m*n+m*t+(b*i+(j-(n+t)))

theorem local_active (i : Fin m) (j : Fin (n+t+b)) :
    (localSlot (bank m n t b) i (.inl j)).val = atWire m n t b i.val j.val := by
  rw [active,bank]
  obtain ⟨k,rfl⟩ := (flat (n+t) b).surjective j
  cases k with
  | inl k =>
    rw [GridTensor.merge_left]
    obtain ⟨j,rfl⟩ := (flat n t).surjective k
    cases j with
    | inl j =>
      rw [GridTensor.merge_left]
      change j.val+n*i.val = atWire m n t b i.val j.val
      unfold atWire
      split_ifs <;> omega
    | inr j =>
      rw [GridTensor.merge_right]
      change m*n+(j.val+t*i.val) = atWire m n t b i.val (n+j.val)
      unfold atWire
      split_ifs <;> omega
  | inr k =>
    rw [GridTensor.merge_right]
    change m*n+m*t+(k.val+b*i.val) = atWire m n t b i.val (n+t+k.val)
    unfold atWire
    split_ifs <;> omega

def flatWire (s : ℕ × ℕ × ℕ × ℕ × ℕ) (j : ℕ) :=
  atWire s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 j

theorem flatWire_fast : Fast (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => flatWire z.1 z.2) := by
  have hz := fast_id (α:=(ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)
  have hm := hz.fst.fst
  have hn := hz.fst.snd.fst
  have ht := hz.fst.snd.snd.fst
  have hb := hz.fst.snd.snd.snd.fst
  have hi := hz.fst.snd.snd.snd.snd
  have hj := hz.snd
  have ha := nplus hn ht
  have hl := nprod hm hn
  exact A2TM.choose (nat_lt.comp (hj.pair ha))
    (A2TM.choose (nat_lt.comp (hj.pair hn)) (nplus (nprod hn hi) hj)
      (nplus hl (nplus (nprod ht hi) (nat_sub.comp (hj.pair hn)))))
    (nplus (nplus hl (nprod hm ht)) (nplus (nprod hb hi) (nat_sub.comp (hj.pair ha))))

variable {u : ℕ → ℕ} {i : ∀ z, Fin (f z)} {C : ∀ z, Circuit (g z+h z+k z)}

theorem place_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hk : Fast k)
    (hi : Fast (fun z => (i z).val))
    (hC : Uniform parameters (fun z => g z+h z+k z) C) :
    Uniform parameters (fun z => span (f z) (g z) (h z) (k z))
      (fun z => place (localSlot (bank (f z) (g z) (h z) (k z)) (i z)) (C z)) := by
  have hb := binary_k C
  have hs := nplus (nplus (nprod hf hg) (nprod hf hh)) (nprod hf hk)
  have hu := (TMPlaceCore.fast_unsigned.comp hs).apply (u:=Prod.fst) hb
  have hp := (hf.pair (hg.pair (hh.pair (hk.pair hi)))).apply (u:=Prod.fst) hb
  exact uniform_place (u:=fun z => span (f z) (g z) (h z) (k z))
    (a:=fun z => room (bank (f z) (g z) (h z) (k z)) (i z)) hC
    (fun z => localSlot (bank (f z) (g z) (h z) (k z)) (i z))
    (fun z => (f z,g z,h z,k z,(i z).val)) flatWire flatWire_fast
    (fun z j => local_active _ _) hu hp

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Synthesis
section

/-! # Coherent erasure by the same deterministic sweep -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Batch
open Finset CountParallel
variable {X : Type} {δ : ℝ}

theorem synthesis (hm : 0<m) (L : Wires (fun _ : Fin m => n+b) N)
    (v : Bits b → Space n) (c : Circuit (n+b))
    (S : Finset X) (f : X → Fin m → Bits b)
    (hv : ∀ j, 1/2 ≤ ‖v j‖) (hδ : 0 ≤ δ)
    (h : ∀ j, ‖run c (low v j) - erased v j‖ ≤ δ)
    (hsmall : 2*Fintype.card (Fin m)*factor b δ ≤ 1)
    (α : X → ℂ) (k : ℕ) (hk : k ≤ m) :
    ‖run (through hm L (fun _ => c) k) (partialState L v S f α ∅) -
      partialState L v S f α (segment m k)‖ ≤
        2*((segment m k).card:ℝ)*factor b δ * ‖partialState L v S f α ∅‖ := by
  have hn : 0 ≤ factor b δ := by unfold factor; positivity
  induction k with
  | zero => simp [through,run]
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    let s := segment m i.val
    letI : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
    have hs : segment m (i.val+1) = insert i s := by
      ext j
      simp [s,segment,Fin.ext_iff]
      omega
    rw [through_succ hm L (fun _ => c) i,hs]
    let d := through hm L (fun _ => c) i.val
    have hi : i ∉ s := missing i
    have hr := ih (by omega)
    let x := partialState L v S f α ∅
    let y := partialState L v S f α s
    have ht : 2*(s.card:ℝ)*factor b δ ≤ 1 := by
      refine le_trans ?_ hsmall
      gcongr
      exact card_le_univ s
    have hy : ‖y‖ ≤ 2*‖x‖ := by
      have eq := norm_le_norm_sub_add y (run d x)
      rw [norm_sub_rev,LinearIsometryEquiv.norm_map] at eq
      have hs : ‖run d x - y‖ ≤ ‖x‖ :=
        hr.trans (mul_le_of_le_one_left (norm_nonneg _) ht)
      linarith
    let e := localSlot L i
    have he := active L i
    rw [run_append,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run (place e c) y) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    refine (add_le_add hr ((step L v c S f α s i hi e he hv hδ h).trans
      (mul_le_mul_of_nonneg_left hy hn))).trans ?_
    unfold x
    exact le_of_eq (by ring)

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init TM
section

/-! # Printing the dyadic window and counting its gates -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open Toffoli TMAdjoint
namespace Window

variable {P : ∀ z, Fin (f z)}

theorem chunk_print (hf : Fast f) (hp : Fast (fun q => (P q).val))
    (hn : ∀ q, 2 ≤ f q) (hg : Fast g) :
    Uniform parameters f (fun q => chunk (hn q) (P q) (g q)) := by
  have hu := TMPair.unpair.fst
  have ht := hf.comp hu
  have ha := hp.comp hu
  have hs := nplus ha (fast_const 1)
  have hi : Fast (fun z : ℕ => (wire (hn z.unpair.1) (P z.unpair.1) z.unpair.2).val) := by
    simp only [wire]
    have hm := min_fast.comp ((nplus hs TMPair.unpair.snd).pair (nat_sub.comp (ht.pair (fast_const 1))))
    have hlt := nat_lt.comp (hs.pair ht)
    exact A2TM.choose (p:=fun z : ℕ => (P z.unpair.1).val+1 < f z.unpair.1)
      hlt hm (fast_const 0)
  have hu' := uniform_two (i:=fun z : ℕ => P z.unpair.1)
    (j:=fun z : ℕ => wire (hn z.unpair.1) (P z.unpair.1) z.unpair.2)
    (perm cx) (print_perm cx) ht ha hi
    (fun z => distinct (hn z.unpair.1) (P z.unpair.1) z.unpair.2)
  refine uniform_range (fun q => row (hn q) (P q)) hf hg ?_ hu'
  exact fun q => (chunk_length (hn q) (P q) (g q)).symm.le

theorem axis_print (hf : Fast f) (hp : Fast (fun q => (P q).val)) (hn : ∀ q, 2 ≤ f q) :
    Uniform parameters f (fun q => axis (hn q) (P q)) :=
  uniform_append (widen_uniform (uniform_reindex uniform_binary (nplus hp (fast_const 1)))
      hf (fun q => (P q).isLt))
    (uniform_append (chunk_print hf hp hn (nat_sub.comp (hf.pair (nplus hp (fast_const 1)))))
      (uniform_not (i:=fun q => top (hn q)) hf (nat_sub.comp (hf.pair (fast_const 1)))))

def square (hn : 2 ≤ n) (p : Fin n) :=
  widen (Nat.le_add_right n n) (axis hn p) ++ SchurControl.carry n (axis hn p)

theorem square_print (hf : Fast f) (hp : Fast (fun q => (P q).val)) (hn : ∀ q, 2 ≤ f q) :
    Uniform parameters (fun q => f q + f q) (fun q => square (hn q) (P q)) :=
  uniform_append (widen_uniform (axis_print hf hp hn) (nplus hf hf) (fun _ => Nat.le_add_right _ _))
    (carry_uniform (axis_print hf hp hn) hf)

theorem square_length (hn : 2 ≤ n) (p : Fin n) :
    (square hn p).length ≤ 2*(n^2+n+n+1) := by
  rw [square,List.length_append,widen_length,SchurControl.carry,place_length,two_mul]
  apply Nat.add_le_add <;> rw [axis,List.length_append,widen_length,center,
    List.length_append,chunk_length,List.length_singleton]
  all_goals
    have hq := (BinaryQFT.transform_cost (p.val+1)).trans
      (Nat.add_le_add (Nat.pow_le_pow_left p.isLt 2) p.isLt)
    omega

end Window

end FourierSchur.MainCount

end
end

-- Main Count Device
section

/-! # Printing one physical sweep by a single machine -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Batch

variable {D : ∀ z, Fin (f z) → Circuit (g z+h z+k z)}

theorem print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hk : Fast k)
    (hm : ∀ z, 0<f z) (hp : ∀ z i, 0 < (D z i).length)
    (hD : Uniform parameters (fun z : ℕ => g z.unpair.1+h z.unpair.1+k z.unpair.1)
      (fun z => D z.unpair.1 (site (hm z.unpair.1) z.unpair.2))) :
    Uniform parameters (fun z => span (f z) (g z) (h z) (k z)) (fun z =>
      device (hm z) (bank (f z) (g z) (h z) (k z)) (D z)) := by
  let W := fun z => bank (f z) (g z) (h z) (k z)
  let d := fun z j => place (localSlot (W z) (site (hm z) j)) (D z (site (hm z) j))
  have hs := nplus (nplus (nprod hf hg) (nprod hf hh)) (nprod hf hk)
  have hl (z : ℕ) : f z ≤ (rows d f z).length := by
    change f z ≤ (device (hm z) (W z) (D z)).length
    rw [length]
    have hu : (∑ _ : Fin (f z), (1:ℕ)) ≤ ∑ i, (D z i).length :=
      Finset.sum_le_sum (fun i _ => hp z i)
    simpa using hu

  have hu := TMPair.unpair.fst
  have hi := min_fast.comp (TMPair.unpair.snd.pair (nat_sub.comp ((hf.comp hu).pair (fast_const 1))))
  have hr := place_print (i:=fun z : ℕ => site (hm z.unpair.1) z.unpair.2)
    (hf.comp hu) (hg.comp hu) (hh.comp hu) (hk.comp hu) hi hD
  exact uniform_range d hs hf hl hr

end Batch

end FourierSchur.MainCount

end
end

-- Main Count Init
section

/-! # Uniform initialization of the occupation oracle -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

namespace Window
open BinaryQFT GridCenters LinearOccupationUniform

theorem scale_sq (p : ℕ) :
    drawScale (p+1) * drawScale (p+1) = (2*((2^p:ℕ):ℂ))⁻¹ := by
  have h : star (drawScale (p+1)) = drawScale (p+1) := by
    simp [drawScale]
  simpa only [h,Nat.cast_pow,Nat.cast_ofNat,pow_succ',mul_comm] using drawScale_sq (p+1)

theorem square_run (hn : 2 ≤ n) (p : Fin n) :
    run (square hn p) (ket (zeroBits (n+n))) = uniform n (2^p.val) (2^n/2) := by
  have hz := zero_reach (Nat.le_add_right n n)
  rw [square,run_append,← hz,widen_run,ReachPad_add]
  change run (CountErase.high n _) _ = _
  rw [CountVacuum.supply]
  apply PiLp.ext
  intro j
  obtain ⟨y,x,rfl⟩ := pack_surj (flat n n) j
  rw [CountVacuum.at_pack,show ExactThree.ket (zeroBits n) = ket (zeroBits n) from rfl,
    axis_at,axis_at,uniform,MPSCoordinates.plane_at,mask]
  by_cases hx : kept (2^p.val) (2^n/2) (number x) <;>
    by_cases hy : kept (2^p.val) (2^n/2) (number y) <;>
      simp only [hx,hy,if_true, if_false,true_and,false_and,mul_one,zero_mul,mul_zero,scale_sq]

end Window

def mgPivot (hκ : 2 ≤ κ) (b : ℕ) : Fin (2*κ) :=
  ⟨MainConstant.winPow κ b, by unfold MainConstant.winPow; omega⟩

def mgInit (κ b : ℕ) : Circuit (2*κ+2*κ) :=
  if hκ : 2 ≤ κ then Window.square (by omega) (mgPivot hκ b) else []

theorem mgInit_run (hκ : 2 ≤ κ) (_fit : Fits κ (2^b)) :
    run (mgInit κ b) (ket (zeroBits _)) = MainConstant.initial κ b := by
  rw [mgInit,dif_pos hκ]
  exact Window.square_run _ _

theorem mgInit_print (hκ : Small k) (hb : Small f) (hu : ∀ i, 2 ≤ k i) :
    Uniform parameters (fun q => 2*k q+2*k q) (fun q => mgInit (k q) (f q)) := by
  simp only [mgInit,dif_pos (hu _)]
  exact Window.square_print (P:=fun q => mgPivot (hu q) (f q))
    (nprod (fast_const 2) hκ.binary) (MainConstant.winPow_small hκ hb).binary
    (fun q => by have := hu q; omega)

open ElementarySize (IsPolynomial index const)

theorem mgInit_bound :
    ∃ P, IsPolynomial P ∧ ∀ κ b, 2 ≤ κ → b ≤ κ+1 → (mgInit κ b).length ≤ P κ := by
  have h := (const 2).mul index
  refine ⟨_,(const 2).mul ((((h.pow 2).add h).add h).add (const 1)),?_⟩
  intro κ b hκ _
  rw [mgInit,dif_pos hκ]
  exact Window.square_length _ _

end FourierSchur.MainCount

end
end

-- Main Count Driver
section

/-! # Interface of the two single-mode programs -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainCount
open SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)

open Control GridFlagAux GridTensorCore
open ExactThree (zeroBits ket_norm)
open LinearOccupationSort (localBits bits)
open LinearOccupationParallel (Labels valid target sorted)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily)
variable {n m N κ b t q v r w : ℕ} {f g h k l : ℕ → ℕ}

open ElementarySize (IsPolynomial)
open OccupationPreparation (step positive_step)
open CountBudget (budget)

def phaseErr (κ l : ℕ) :=
  LinearOccupationOracle.accuracy κ 0 + CountQuant.bound κ l + LinearOccupationOracle.accuracy κ 0

def eraseErr (κ b : ℕ) := (b:ℝ) * phaseErr κ (2^b)
def totalErr (m κ : ℕ) := 2*(m:ℝ)*CountParallel.factor (bits m) (eraseErr κ (bits m))

structure Driver where
  aux : ℕ → ℕ
  prepare (κ b : ℕ) : Circuit (planeWidth κ + aux κ + b)
  prep_run {κ b : ℕ} (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖run (prepare κ b) (branch i (ket (zeroBits (planeWidth κ + aux κ)))) -
      branch i (clean (planeWidth κ) (aux κ) (signedFamily κ b i))‖ ≤
        LinearOccupationOracle.accuracy κ b
  aux_fast {K : ℕ → ℕ} (hK : Small K) : Fast (fun q => aux (K q))
  prep_print {K B : ℕ → ℕ} (hK : Small K) (hB : Small B)
      (hu : ∀ q, 2≤K q) (hv : ∀ q, B q ≤ K q + 1) :
    Uniform parameters (fun q => planeWidth (K q) + aux (K q) + B q)
      (fun q => prepare (K q) (B q))
  spare : ℕ → ℕ
  erase (κ b : ℕ) : Circuit (planeWidth κ + spare κ + b)

  erase_run {κ b : ℕ} (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖run (erase κ b) (branch i (clean (planeWidth κ) (spare κ) (signedFamily κ b i))) -
      branch (zeroBits b) (clean (planeWidth κ) (spare κ) (signedFamily κ b i))‖ ≤ eraseErr κ b
  spare_fast {K : ℕ → ℕ} (hK : Small K) : Fast (fun q => spare (K q))
  erase_print {K B : ℕ → ℕ} (hK : Small K) (hB : Small B)
      (hu : ∀ q, 2≤K q) (hv : ∀ q, B q ≤ K q + 1) (hb : ∀ q, 0 < B q) :
    Uniform parameters (fun q => planeWidth (K q) + spare (K q) + B q)
      (fun q => erase (K q) (B q))
  fee : ℕ → ℕ
  poly : IsPolynomial fee
  bound (κ b : ℕ) (hκ : 2≤κ) (hb : b ≤ κ+1) :
    aux κ ≤ fee κ ∧ spare κ ≤ fee κ ∧
    (prepare κ b).length ≤ 2^b*fee κ ∧ (erase κ b).length ≤ fee κ

end FourierSchur.MainCount

end
end
